import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,4,6,8,13,23,26]
private noncomputable def box1 : List (Fin 29) := [1,4,6,9,15,18,28]
private noncomputable def box2 : List (Fin 29) := [2,5,8,12,15,18,25]
private noncomputable def box3 : List (Fin 29) := [1,5,7,15,18,20,23]
private noncomputable def box4 : List (Fin 29) := [0,7,9,14,18,22,27]
private noncomputable def box5 : List (Fin 29) := [1,4,11,15,16,19,22]
private noncomputable def box6 : List (Fin 29) := [4,6,8,9,12,17,20]
private noncomputable def box7 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box8 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box9 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box10 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box11 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box12 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box13 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box14 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box15 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15]
private noncomputable def box16 : List (Fin 29) := [0,9,12,18,19,20,25]
private noncomputable def box17 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [0,7,9,14,18,22,27] [1,5,7,15,18,20,23] [2,5,8,12,15,18,25] [1,4,6,9,15,18,28] [2,4,6,8,13,23,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box18 : List (Fin 29) := [0,5,9,11,19,24,28]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [1,3,6,13,15,23,27]
private noncomputable def pos1 := box19 :: seedPos
private noncomputable def neg1 := box19 :: neg0
private noncomputable def mask1 := fullMask 1 box19 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [4,8,10,12,20,22,26]
private noncomputable def box21 : List (Fin 29) := [5,7,10,17,20,22,24]
private noncomputable def box22 : List (Fin 29) := [2,7,11,18,21,22,26]
private noncomputable def box23 : List (Fin 29) := [5,8,10,14,16,22,26]
private noncomputable def box24 : List (Fin 29) := [5,9,10,16,17,21,25]
private noncomputable def box25 : List (Fin 29) := [4,8,11,15,18,21,25]
private noncomputable def box26 : List (Fin 29) := [4,8,11,14,17,21,26]
private noncomputable def box27 : List (Fin 29) := [2,7,12,17,20,22,26]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(145,box16),(319,box19),(29,box20),(29,box21),(87,box18),(29,box22),(58,box23),(29,box24),(29,box25),(58,box26),(58,box27)] [(29,box7)] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box28 : List (Fin 29) := [2,4,7,12,15,22,26]
private noncomputable def pos3 := box28 :: pos1
private noncomputable def neg3 := box28 :: neg0
private noncomputable def mask3 := fullMask 1 box28 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box28 ||| a) eq1
private noncomputable def box29 : List (Fin 29) := [6,8,14,16,17,20,24]
private noncomputable def box30 : List (Fin 29) := [1,8,14,16,17,24,28]
private noncomputable def box31 : List (Fin 29) := [1,6,11,17,21,23,28]
private noncomputable def box32 : List (Fin 29) := [5,6,10,14,17,21,27]
private noncomputable def box33 : List (Fin 29) := [5,6,13,15,17,23,25]
private noncomputable def box34 : List (Fin 29) := [1,8,12,17,18,23,28]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(116,box17),(174,box16),(319,box28),(29,box29),(29,box30),(116,box18),(29,box31),(58,box32),(29,box33),(29,box34)] [(87,box7)] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box35 : List (Fin 29) := [4,6,8,13,15,17,23]
private noncomputable def pos5 := box35 :: pos3
private noncomputable def neg5 := box35 :: neg0
private noncomputable def mask5 := fullMask 1 box35 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box35 ||| a) eq3
private noncomputable def box36 : List (Fin 29) := [2,7,13,15,19,20,28]
private noncomputable def box37 : List (Fin 29) := [2,6,15,16,21,22,26]
private noncomputable def box38 : List (Fin 29) := [2,7,11,18,20,22,26]
private noncomputable def box39 : List (Fin 29) := [2,10,12,15,18,22,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box17),(232,box35),(29,box36),(29,box16),(174,box18),(29,box37),(116,box38),(29,box39)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box40 : List (Fin 29) := [2,6,12,13,16,18,22]
private noncomputable def pos7 := box40 :: pos5
private noncomputable def neg7 := box40 :: neg0
private noncomputable def mask7 := fullMask 1 box40 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box40 ||| a) eq5
private noncomputable def box41 : List (Fin 29) := [1,6,14,17,23,24,26]
private noncomputable def box42 : List (Fin 29) := [4,7,8,15,20,23,26]
private noncomputable def box43 : List (Fin 29) := [4,5,8,16,22,25,26]
private noncomputable def box44 : List (Fin 29) := [5,7,8,17,21,24,25]
private noncomputable def box45 : List (Fin 29) := [4,6,8,16,19,25,26]
private noncomputable def box46 : List (Fin 29) := [6,7,8,10,24,26,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(29,box41),(580,box17),(870,box40),(609,box18),(290,box42),(29,box43),(29,box44),(58,box45),(29,box46)] [] 609
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box47 : List (Fin 29) := [1,4,8,15,17,20,26]
private noncomputable def pos9 := box47 :: pos7
private noncomputable def neg9 := box47 :: neg0
private noncomputable def mask9 := fullMask 1 box47 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box47 ||| a) eq7
private noncomputable def box48 : List (Fin 29) := [2,7,10,12,19,23,28]
private noncomputable def box49 : List (Fin 29) := [6,7,13,14,16,22,25]
private noncomputable def box50 : List (Fin 29) := [5,6,11,13,20,23,25]
private noncomputable def box51 : List (Fin 29) := [3,7,11,13,22,23,25]
private noncomputable def box52 : List (Fin 29) := [6,10,12,14,18,22,23]
private noncomputable def box53 : List (Fin 29) := [2,7,11,13,18,22,28]
private noncomputable def box54 : List (Fin 29) := [5,7,10,13,19,22,25]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(29,box48),(145,box17),(58,box49),(348,box47),(29,box50),(145,box18),(58,box51),(58,box52),(29,box53),(29,box54)] [(29,box12),(58,box7)] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box55 : List (Fin 29) := [1,8,9,13,15,19,22]
private noncomputable def pos11 := box55 :: pos9
private noncomputable def neg11 := box55 :: neg0
private noncomputable def mask11 := fullMask 1 box55 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box55 ||| a) eq9
private noncomputable def box56 : List (Fin 29) := [4,5,11,16,18,23,26]
private noncomputable def box57 : List (Fin 29) := [4,6,7,12,18,25,28]
private noncomputable def box58 : List (Fin 29) := [2,6,12,15,20,23,26]
private noncomputable def box59 : List (Fin 29) := [5,6,11,16,17,23,25]
private noncomputable def box60 : List (Fin 29) := [2,5,14,17,20,23,26]
private noncomputable def box61 : List (Fin 29) := [2,5,12,17,20,24,26]
private noncomputable def box62 : List (Fin 29) := [2,5,7,16,19,26,28]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(203,box17),(261,box55),(58,box56),(145,box57),(29,box58),(29,box59),(29,box60),(29,box61),(58,box62)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box63 : List (Fin 29) := [0,3,5,14,23,25,27]
private noncomputable def pos13 := box63 :: pos11
private noncomputable def neg13 := box63 :: neg0
private noncomputable def mask13 := fullMask 1 box63 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box63 ||| a) eq11
private noncomputable def box64 : List (Fin 29) := [2,5,8,11,13,16,28]
private noncomputable def pos14 := box64 :: pos11
private noncomputable def neg14 := box64 :: neg13
private noncomputable def mask14 := fullMask 1 box64 ||| mask11
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box64 ||| a) eq11
private noncomputable def box65 : List (Fin 29) := [6,7,9,18,20,22,24]
private noncomputable def box66 : List (Fin 29) := [4,7,13,16,18,21,24]
private noncomputable def box67 : List (Fin 29) := [4,7,10,16,19,23,24]
private noncomputable def box68 : List (Fin 29) := [4,7,10,14,17,22,26]
private noncomputable def box69 : List (Fin 29) := [1,7,13,17,22,23,26]
private noncomputable def box70 : List (Fin 29) := [4,6,9,15,19,22,26]
private noncomputable def box71 : List (Fin 29) := [4,6,12,16,20,22,24]
private noncomputable def box72 : List (Fin 29) := [4,7,14,17,20,22,23]
private noncomputable def box73 : List (Fin 29) := [4,6,10,15,19,21,26]
private noncomputable def box74 : List (Fin 29) := [5,7,12,15,18,21,24]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(203,box63),(406,box64),(29,box65),(319,box16),(203,box17),(29,box66),(58,box67),(116,box68),(87,box69),(58,box70),(58,box71),(58,box72),(29,box73),(29,box74)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask11 pos11 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos11 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq11 checked15
private noncomputable def box75 : List (Fin 29) := [1,2,12,15,18,22,24]
private noncomputable def pos16 := box75 :: pos14
private noncomputable def neg16 := box75 :: neg13
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,13,15,23,27] [2,4,7,12,15,22,26] [4,6,8,13,15,17,23] [2,6,12,13,16,18,22] [1,4,8,15,17,20,26] [1,8,9,13,15,19,22] [2,5,8,11,13,16,28] [1,2,12,15,18,22,24]
private theorem cached16 : fullMask 1 box75 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box75 ||| a) eq14).trans cached16
private noncomputable def box76 : List (Fin 29) := [5,7,9,12,16,21,28]
private noncomputable def box77 : List (Fin 29) := [5,9,10,12,17,21,26]
private noncomputable def box78 : List (Fin 29) := [4,6,9,11,18,23,28]
private noncomputable def box79 : List (Fin 29) := [4,7,10,11,16,23,28]
private noncomputable def box80 : List (Fin 29) := [4,6,11,16,17,20,27]
private noncomputable def box81 : List (Fin 29) := [5,7,10,11,17,23,27]
private noncomputable def box82 : List (Fin 29) := [4,7,10,13,19,21,26]
private noncomputable def box83 : List (Fin 29) := [4,8,10,16,17,20,26]
private noncomputable def box84 : List (Fin 29) := [5,8,11,13,17,20,26]
private noncomputable def box85 : List (Fin 29) := [6,7,9,13,16,20,28]
private noncomputable def box86 : List (Fin 29) := [6,8,11,15,19,21,23]
private noncomputable def box87 : List (Fin 29) := [3,8,11,14,17,20,27]
private noncomputable def box88 : List (Fin 29) := [3,8,9,13,17,21,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(609,box63),(87,box76),(29,box77),(812,box75),(29,box78),(29,box79),(58,box80),(29,box81),(435,box82),(290,box83),(290,box18),(145,box84),(232,box85),(116,box86),(116,box87),(145,box88)] [(87,box7)] 812
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box89 : List (Fin 29) := [4,7,10,13,16,18,21]
private noncomputable def pos18 := box89 :: pos16
private noncomputable def neg18 := box89 :: neg13
private noncomputable def mask18 := fullMask 1 box89 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box89 ||| a) eq16
private noncomputable def box90 : List (Fin 29) := [2,7,9,12,17,25,28]
private noncomputable def box91 : List (Fin 29) := [2,10,12,17,20,22,24]
private noncomputable def box92 : List (Fin 29) := [2,8,11,14,20,22,26]
private noncomputable def box93 : List (Fin 29) := [1,7,12,15,17,24,28]
private noncomputable def box94 : List (Fin 29) := [2,9,14,16,17,20,27]
private noncomputable def box95 : List (Fin 29) := [2,7,13,15,17,24,26]
private noncomputable def box96 : List (Fin 29) := [2,6,12,16,20,22,26]
private noncomputable def box97 : List (Fin 29) := [1,9,14,17,20,22,26]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(29,box90),(406,box63),(464,box89),(290,box18),(29,box91),(174,box92),(58,box93),(29,box94),(29,box95),(29,box16),(116,box96),(29,box97)] [] 406
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box98 : List (Fin 29) := [4,6,7,11,16,20,23]
private noncomputable def pos20 := box98 :: pos18
private noncomputable def neg20 := box98 :: neg13
private noncomputable def mask20 := fullMask 1 box98 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box98 ||| a) eq18
private noncomputable def box99 : List (Fin 29) := [1,6,9,16,18,25,28]
private noncomputable def box100 : List (Fin 29) := [3,5,10,15,17,21,28]
private noncomputable def box101 : List (Fin 29) := [4,8,12,15,17,19,26]
private noncomputable def box102 : List (Fin 29) := [2,8,12,14,18,22,26]
private noncomputable def box103 : List (Fin 29) := [1,8,14,15,17,22,28]
private noncomputable def box104 : List (Fin 29) := [1,7,13,15,18,22,28]
private noncomputable def box105 : List (Fin 29) := [2,7,10,15,18,22,27]
private noncomputable def box106 : List (Fin 29) := [2,9,13,16,17,21,26]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(29,box99),(290,box63),(29,box100),(174,box16),(145,box101),(986,box98),(609,box102),(87,box103),(174,box104),(29,box105),(696,box17),(696,box18),(377,box106)] [(116,box7)] 1015
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box107 : List (Fin 29) := [2,4,8,13,17,21,24]
private noncomputable def pos22 := box107 :: pos20
private noncomputable def neg22 := box107 :: neg13
private noncomputable def mask22 := fullMask 1 box107 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box107 ||| a) eq20
private noncomputable def box108 : List (Fin 29) := [3,6,9,12,18,22,28]
private noncomputable def box109 : List (Fin 29) := [1,9,11,14,18,22,28]
private noncomputable def box110 : List (Fin 29) := [1,9,11,16,17,22,28]
private noncomputable def box111 : List (Fin 29) := [6,7,11,14,15,20,27]
private noncomputable def box112 : List (Fin 29) := [3,7,11,14,16,20,28]
private noncomputable def box113 : List (Fin 29) := [6,7,10,12,16,23,26]
private noncomputable def box114 : List (Fin 29) := [5,9,10,12,16,22,26]
private noncomputable def box115 : List (Fin 29) := [6,7,10,14,16,21,26]
private noncomputable def box116 : List (Fin 29) := [1,6,10,16,19,23,28]
private noncomputable def box117 : List (Fin 29) := [1,7,11,15,19,22,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(29,box108),(29,box18),(145,box63),(29,box109),(29,box110),(203,box107),(116,box16),(58,box111),(29,box112),(29,box113),(29,box114),(58,box115),(29,box116),(29,box117)] [] 203
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box118 : List (Fin 29) := [1,6,9,11,16,21,26]
private noncomputable def pos24 := box118 :: pos22
private noncomputable def neg24 := box118 :: neg13
private noncomputable def mask24 := fullMask 1 box118 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box118 ||| a) eq22
private noncomputable def box119 : List (Fin 29) := [2,6,8,15,18,23,28]
private noncomputable def box120 : List (Fin 29) := [3,4,9,14,18,24,28]
private noncomputable def box121 : List (Fin 29) := [3,4,9,13,20,23,28]
private noncomputable def box122 : List (Fin 29) := [4,8,13,14,17,22,24]
private noncomputable def box123 : List (Fin 29) := [2,4,10,15,18,24,28]
private noncomputable def box124 : List (Fin 29) := [2,5,10,15,18,22,28]
private noncomputable def box125 : List (Fin 29) := [2,4,8,17,19,24,28]
private noncomputable def box126 : List (Fin 29) := [5,7,12,17,18,20,24]
private noncomputable def box127 : List (Fin 29) := [4,7,11,15,19,20,25]
private noncomputable def box128 : List (Fin 29) := [4,7,8,15,18,20,28]
private noncomputable def box129 : List (Fin 29) := [3,5,7,13,19,24,28]
private noncomputable def box130 : List (Fin 29) := [3,5,8,13,17,24,28]
private noncomputable def box131 : List (Fin 29) := [2,8,13,15,17,19,28]
private noncomputable def box132 : List (Fin 29) := [4,10,13,14,18,20,24]
private noncomputable def box133 : List (Fin 29) := [4,8,13,15,19,22,23]
private noncomputable def box134 : List (Fin 29) := [2,4,13,15,19,22,28]
private noncomputable def box135 : List (Fin 29) := [3,7,12,15,20,22,24]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(1363,box119),(10933,box118),(5307,box63),(58,box120),(174,box121),(2755,box16),(986,box122),(87,box123),(406,box124),(1131,box125),(754,box126),(58,box127),(928,box128),(522,box129),(1073,box130),(1363,box131),(58,box18),(1769,box132),(1276,box133),(957,box134),(1682,box135)] [] 8120
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box136 : List (Fin 29) := [1,2,5,11,14,26,28]
private noncomputable def pos26 := box136 :: pos24
private noncomputable def neg26 := box136 :: neg13
private noncomputable def mask26 := fullMask 1 box136 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box136 ||| a) eq24
private noncomputable def box137 : List (Fin 29) := [7,8,13,16,17,20,23]
private noncomputable def box138 : List (Fin 29) := [3,8,12,13,18,22,25]
private noncomputable def box139 : List (Fin 29) := [3,6,10,17,19,22,25]
private noncomputable def box140 : List (Fin 29) := [4,6,10,14,19,22,25]
private noncomputable def box141 : List (Fin 29) := [5,9,10,15,17,21,24]
private noncomputable def box142 : List (Fin 29) := [6,7,9,15,20,22,24]
private noncomputable def box143 : List (Fin 29) := [4,7,9,12,17,22,27]
private noncomputable def box144 : List (Fin 29) := [4,7,12,16,17,22,24]
private noncomputable def box145 : List (Fin 29) := [6,8,11,16,19,20,23]
private noncomputable def box146 : List (Fin 29) := [3,8,13,15,18,21,24]
private noncomputable def box147 : List (Fin 29) := [4,8,13,16,18,21,23]
private noncomputable def box148 : List (Fin 29) := [6,8,10,16,18,20,24]
private noncomputable def box149 : List (Fin 29) := [6,8,13,15,17,19,24]
private noncomputable def box150 : List (Fin 29) := [5,7,10,13,16,22,26]
private noncomputable def box151 : List (Fin 29) := [4,9,13,16,19,20,23]
private noncomputable def box152 : List (Fin 29) := [5,7,10,13,19,21,25]
private noncomputable def box153 : List (Fin 29) := [6,8,10,13,18,20,25]
private noncomputable def box154 : List (Fin 29) := [3,7,10,13,20,23,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(1479,box63),(1189,box137),(87,box138),(8526,box136),(3683,box16),(1653,box139),(522,box140),(145,box141),(3828,box17),(1392,box142),(3219,box143),(1189,box144),(812,box145),(493,box146),(3973,box147),(812,box148),(1131,box149),(464,box150),(87,box151),(87,box152),(29,box153),(986,box154)] [(464,box7)] 8526
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box155 : List (Fin 29) := [1,8,13,15,16,20,22]
private noncomputable def pos28 := box155 :: pos26
private noncomputable def neg28 := box155 :: neg13
private noncomputable def mask28 := fullMask 1 box155 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box155 ||| a) eq26
private noncomputable def box156 : List (Fin 29) := [6,7,10,12,17,21,26]
private noncomputable def box157 : List (Fin 29) := [4,7,12,15,17,19,26]
private noncomputable def box158 : List (Fin 29) := [4,7,11,15,18,19,26]
private noncomputable def box159 : List (Fin 29) := [3,7,10,12,18,23,26]
private noncomputable def box160 : List (Fin 29) := [2,4,9,12,21,24,28]
private noncomputable def box161 : List (Fin 29) := [2,4,10,18,21,24,26]
private noncomputable def box162 : List (Fin 29) := [4,6,10,14,18,21,26]
private noncomputable def box163 : List (Fin 29) := [4,7,9,14,18,21,26]
private noncomputable def box164 : List (Fin 29) := [2,6,11,16,18,21,27]
private noncomputable def box165 : List (Fin 29) := [2,6,10,12,18,25,27]
private noncomputable def box166 : List (Fin 29) := [4,7,11,14,17,21,25]
private noncomputable def box167 : List (Fin 29) := [4,7,10,16,19,20,25]
private noncomputable def box168 : List (Fin 29) := [2,7,10,11,17,24,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(290,box63),(406,box155),(58,box156),(87,box157),(29,box158),(261,box18),(116,box159),(116,box160),(29,box161),(87,box162),(29,box163),(58,box164),(58,box165),(29,box166),(29,box167),(29,box168)] [(29,box7)] 406
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box169 : List (Fin 29) := [2,6,8,15,18,20,23]
private noncomputable def pos30 := box169 :: pos28
private noncomputable def neg30 := box169 :: neg13
private noncomputable def mask30 := fullMask 1 box169 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box169 ||| a) eq28
private noncomputable def box170 : List (Fin 29) := [4,9,11,13,17,19,26]
private noncomputable def box171 : List (Fin 29) := [3,7,12,14,17,22,25]
private noncomputable def box172 : List (Fin 29) := [3,7,11,12,16,22,27]
private noncomputable def box173 : List (Fin 29) := [3,7,10,11,16,22,28]
private noncomputable def box174 : List (Fin 29) := [1,10,11,16,17,21,28]
private noncomputable def box175 : List (Fin 29) := [1,7,13,16,21,22,26]
private noncomputable def box176 : List (Fin 29) := [4,7,9,13,17,22,26]
private noncomputable def box177 : List (Fin 29) := [4,7,12,13,16,21,26]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(87,box63),(203,box169),(87,box170),(29,box171),(29,box172),(29,box173),(58,box174),(87,box17),(58,box175),(116,box18),(29,box176),(29,box177)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box178 : List (Fin 29) := [4,6,8,10,15,18,26]
private noncomputable def pos32 := box178 :: pos30
private noncomputable def neg32 := box178 :: neg13
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [4,7,10,13,16,18,21] [4,6,7,11,16,20,23] [2,4,8,13,17,21,24] [1,6,9,11,16,21,26] [1,2,5,11,14,26,28] [1,8,13,15,16,20,22] [2,6,8,15,18,20,23] [4,6,8,10,15,18,26]
private theorem cached32 : fullMask 1 box178 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box178 ||| a) eq30).trans cached32
private noncomputable def box179 : List (Fin 29) := [2,9,14,17,20,22,23]
private noncomputable def box180 : List (Fin 29) := [2,7,12,16,20,21,25]
private noncomputable def box181 : List (Fin 29) := [2,7,12,13,17,22,27]
private noncomputable def box182 : List (Fin 29) := [1,7,13,17,20,23,25]
private noncomputable def box183 : List (Fin 29) := [1,3,13,16,21,23,28]
private noncomputable def box184 : List (Fin 29) := [1,5,12,15,19,22,28]
private noncomputable def box185 : List (Fin 29) := [2,9,11,16,20,22,24]
private noncomputable def box186 : List (Fin 29) := [2,5,10,14,17,22,28]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(464,box178),(145,box18),(87,box63),(58,box16),(232,box17),(58,box179),(87,box180),(87,box181),(174,box182),(87,box183),(87,box184),(87,box185),(87,box186)] [(58,box7)] 406
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box187 : List (Fin 29) := [2,6,7,12,15,19,28]
private noncomputable def pos34 := box187 :: pos32
private noncomputable def neg34 := box187 :: neg13
private noncomputable def mask34 := fullMask 1 box187 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box187 ||| a) eq32
private noncomputable def box188 : List (Fin 29) := [1,5,12,18,20,23,26]
private noncomputable def box189 : List (Fin 29) := [1,9,11,16,19,22,26]
private noncomputable def box190 : List (Fin 29) := [1,9,10,17,20,22,26]
private noncomputable def box191 : List (Fin 29) := [4,8,11,13,17,22,24]
private noncomputable def box192 : List (Fin 29) := [4,8,11,16,17,20,24]
private noncomputable def box193 : List (Fin 29) := [4,8,10,13,17,21,25]
private noncomputable def box194 : List (Fin 29) := [1,9,15,16,18,21,26]
private noncomputable def box195 : List (Fin 29) := [5,9,11,13,18,21,23]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(58,box17),(203,box187),(29,box188),(145,box63),(29,box189),(87,box190),(87,box191),(58,box192),(58,box193),(58,box194),(29,box195)] [] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box196 : List (Fin 29) := [4,8,10,13,16,21,22]
private noncomputable def pos36 := box196 :: pos34
private noncomputable def neg36 := box196 :: neg13
private noncomputable def mask36 := fullMask 1 box196 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box196 ||| a) eq34
private noncomputable def box197 : List (Fin 29) := [1,4,9,16,18,24,28]
private noncomputable def box198 : List (Fin 29) := [2,6,12,15,18,20,27]
private noncomputable def box199 : List (Fin 29) := [1,6,9,17,20,24,26]
private noncomputable def box200 : List (Fin 29) := [2,7,11,14,17,22,26]
private noncomputable def box201 : List (Fin 29) := [2,6,7,14,18,23,28]
private noncomputable def box202 : List (Fin 29) := [2,7,12,16,18,20,26]
private noncomputable def box203 : List (Fin 29) := [2,7,14,17,18,20,25]
private noncomputable def box204 : List (Fin 29) := [2,7,10,14,19,21,26]
private noncomputable def box205 : List (Fin 29) := [3,7,12,15,17,19,26]
private noncomputable def box206 : List (Fin 29) := [1,6,10,12,18,24,28]
private noncomputable def box207 : List (Fin 29) := [1,4,12,15,17,24,28]
private noncomputable def box208 : List (Fin 29) := [1,4,8,15,20,24,28]
private noncomputable def box209 : List (Fin 29) := [1,7,8,15,17,24,28]
private noncomputable def box210 : List (Fin 29) := [1,7,13,15,18,20,28]
private noncomputable def box211 : List (Fin 29) := [1,6,12,15,18,21,28]
private noncomputable def box212 : List (Fin 29) := [3,7,11,14,18,20,25]
private noncomputable def box213 : List (Fin 29) := [2,9,11,15,17,20,26]
private noncomputable def box214 : List (Fin 29) := [1,6,13,15,18,24,26]
private noncomputable def box215 : List (Fin 29) := [2,7,11,15,17,23,25]
private noncomputable def box216 : List (Fin 29) := [1,7,11,15,19,23,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(783,box16),(261,box197),(1827,box198),(6989,box196),(5887,box63),(986,box199),(4698,box18),(725,box200),(667,box201),(2349,box202),(29,box203),(261,box204),(1682,box205),(464,box206),(145,box207),(319,box208),(406,box209),(290,box210),(464,box211),(145,box212),(986,box213),(435,box214),(870,box215),(290,box216)] [] 7714
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box217 : List (Fin 29) := [1,9,12,16,18,20,26]
private noncomputable def box218 : List (Fin 29) := [1,9,12,15,18,22,25]
private noncomputable def box219 : List (Fin 29) := [4,7,11,16,17,22,23]
private noncomputable def box220 : List (Fin 29) := [1,4,8,14,20,23,28]
private noncomputable def box221 : List (Fin 29) := [1,4,8,13,19,24,28]
private noncomputable def box222 : List (Fin 29) := [2,7,10,13,16,22,27]
private noncomputable def box223 : List (Fin 29) := [2,7,10,13,19,21,26]
private noncomputable def box224 : List (Fin 29) := [2,7,11,13,17,22,26]
private noncomputable def box225 : List (Fin 29) := [6,7,10,15,17,21,23]
private noncomputable def box226 : List (Fin 29) := [4,8,10,12,17,21,25]
private noncomputable def box227 : List (Fin 29) := [5,7,10,14,17,20,24]
private noncomputable def box228 : List (Fin 29) := [2,6,10,16,18,22,25]
private noncomputable def box229 : List (Fin 29) := [3,6,10,16,17,21,25]
private noncomputable def box230 : List (Fin 29) := [1,4,10,16,18,22,28]
private noncomputable def box231 : List (Fin 29) := [3,6,12,15,16,20,26]
private noncomputable def box232 : List (Fin 29) := [4,6,11,15,17,21,24]
private noncomputable def box233 : List (Fin 29) := [2,7,10,16,18,20,26]
private noncomputable def box234 : List (Fin 29) := [6,8,10,12,15,19,26]
private noncomputable def box235 : List (Fin 29) := [3,6,9,13,17,22,26]
private noncomputable def box236 : List (Fin 29) := [2,8,12,15,18,21,24]
private noncomputable def box237 : List (Fin 29) := [5,7,9,12,16,19,27]
private noncomputable def box238 : List (Fin 29) := [1,6,11,13,19,22,27]
private noncomputable def box239 : List (Fin 29) := [1,7,11,15,17,20,28]
private noncomputable def box240 : List (Fin 29) := [4,7,11,13,16,21,25]
private noncomputable def box241 : List (Fin 29) := [1,7,10,16,19,22,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(2262,box217),(609,box218),(435,box219),(11455,box63),(8062,box220),(754,box221),(4089,box222),(2813,box223),(2059,box224),(5597,box18),(3045,box16),(145,box225),(725,box226),(783,box227),(812,box228),(1682,box229),(3045,box230),(638,box231),(5307,box232),(2668,box233),(2900,box234),(6322,box235),(7656,box236),(2262,box237),(2291,box238),(2639,box239),(1769,box240),(435,box241)] [] 20097
private theorem checked38 : leaf38.checkCount tally 6 376740 mask36 pos36 neg13 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq36 checked38
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg13 := SignCertificate.splitExcludes box196 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg13 := SignCertificate.splitExcludes box187 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg13 := SignCertificate.splitExcludes box178 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg13 := SignCertificate.splitExcludes box169 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg13 := SignCertificate.splitExcludes box155 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg13 := SignCertificate.splitExcludes box136 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg13 := SignCertificate.splitExcludes box118 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg13 := SignCertificate.splitExcludes box107 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg13 := SignCertificate.splitExcludes box98 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg13 := SignCertificate.splitExcludes box89 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg13 := SignCertificate.splitExcludes box75 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.splitExcludes box64 (by decide) ok16 ok15
private noncomputable def box242 : List (Fin 29) := [2,5,8,12,17,19,25]
private noncomputable def pos39 := box242 :: pos13
private noncomputable def neg39 := box242 :: neg0
private noncomputable def mask39 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,13,15,23,27] [2,4,7,12,15,22,26] [4,6,8,13,15,17,23] [2,6,12,13,16,18,22] [1,4,8,15,17,20,26] [1,8,9,13,15,19,22] [0,3,5,14,23,25,27] [2,5,8,12,17,19,25]
private theorem cached39 : fullMask 1 box242 ||| mask13 = mask39 := by decide +kernel
private theorem eq39 : fullUnion 1 pos39 = mask39 := (congrArg (fun a => fullMask 1 box242 ||| a) eq13).trans cached39
private noncomputable def box243 : List (Fin 29) := [6,7,11,16,20,22,23]
private noncomputable def box244 : List (Fin 29) := [1,7,9,16,21,23,28]
private noncomputable def box245 : List (Fin 29) := [4,7,11,14,16,22,26]
private noncomputable def box246 : List (Fin 29) := [1,7,13,16,17,23,28]
private noncomputable def box247 : List (Fin 29) := [1,8,11,15,18,23,28]
private noncomputable def box248 : List (Fin 29) := [1,6,14,15,18,23,28]
private noncomputable def box249 : List (Fin 29) := [1,6,13,15,20,22,28]
private noncomputable def box250 : List (Fin 29) := [1,8,11,13,20,23,28]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(203,box17),(319,box242),(29,box243),(58,box244),(87,box245),(29,box246),(29,box247),(29,box248),(29,box249),(29,box250)] [] 203
private theorem checked40 : leaf40.checkCount tally 6 376740 mask13 pos13 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos13 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq13 checked40
private noncomputable def box251 : List (Fin 29) := [4,6,7,12,15,20,23]
private noncomputable def pos41 := box251 :: pos39
private noncomputable def neg41 := box251 :: neg0
private noncomputable def mask41 := fullMask 1 box251 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box251 ||| a) eq39
private noncomputable def box252 : List (Fin 29) := [1,5,13,15,17,26,28]
private noncomputable def box253 : List (Fin 29) := [1,5,13,16,18,24,28]
private noncomputable def box254 : List (Fin 29) := [2,9,11,15,18,22,26]
private noncomputable def box255 : List (Fin 29) := [2,8,13,16,17,22,26]
private noncomputable def box256 : List (Fin 29) := [2,8,13,17,18,22,25]
private noncomputable def box257 : List (Fin 29) := [4,8,11,15,18,19,26]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(29,box252),(29,box253),(203,box17),(203,box251),(29,box254),(145,box18),(29,box16),(87,box255),(87,box256),(29,box257)] [(29,box7)] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box258 : List (Fin 29) := [4,6,8,9,13,17,26]
private noncomputable def pos43 := box258 :: pos41
private noncomputable def neg43 := box258 :: neg0
private noncomputable def mask43 := fullMask 1 box258 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box258 ||| a) eq41
private noncomputable def box259 : List (Fin 29) := [4,7,14,16,19,22,23]
private noncomputable def box260 : List (Fin 29) := [1,5,11,17,19,23,28]
private noncomputable def box261 : List (Fin 29) := [1,5,14,15,19,23,28]
private noncomputable def box262 : List (Fin 29) := [2,5,11,14,18,22,28]
private noncomputable def box263 : List (Fin 29) := [2,7,12,16,20,22,25]
private noncomputable def box264 : List (Fin 29) := [2,7,14,16,18,23,25]
private noncomputable def box265 : List (Fin 29) := [2,10,12,16,19,23,24]
private noncomputable def box266 : List (Fin 29) := [1,7,12,16,18,22,28]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(406,box17),(435,box258),(87,box16),(29,box259),(174,box260),(145,box261),(58,box262),(290,box263),(29,box264),(29,box265),(29,box266)] [(29,box7)] 406
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box267 : List (Fin 29) := [1,3,8,14,18,23,25]
private noncomputable def pos45 := box267 :: pos43
private noncomputable def neg45 := box267 :: neg0
private noncomputable def mask45 := fullMask 1 box267 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box267 ||| a) eq43
private noncomputable def box268 : List (Fin 29) := [2,7,10,13,20,22,27]
private noncomputable def box269 : List (Fin 29) := [5,7,12,13,17,20,26]
private noncomputable def box270 : List (Fin 29) := [2,6,12,15,16,22,28]
private noncomputable def box271 : List (Fin 29) := [5,6,9,13,17,22,27]
private noncomputable def box272 : List (Fin 29) := [5,6,10,13,17,21,27]
private noncomputable def box273 : List (Fin 29) := [4,7,11,15,16,21,26]
private noncomputable def box274 : List (Fin 29) := [4,6,11,16,17,21,26]
private noncomputable def box275 : List (Fin 29) := [4,7,10,14,17,20,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(174,box17),(464,box267),(232,box18),(174,box268),(145,box269),(174,box270),(58,box271),(29,box272),(58,box273),(145,box274),(29,box275),(58,box16)] [(58,box63)] 406
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box276 : List (Fin 29) := [1,2,4,11,16,26,28]
private noncomputable def pos47 := box276 :: pos45
private noncomputable def neg47 := box276 :: neg0
private noncomputable def mask47 := fullMask 1 box276 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box276 ||| a) eq45
private noncomputable def box277 : List (Fin 29) := [3,6,9,17,20,23,25]
private noncomputable def box278 : List (Fin 29) := [6,7,10,13,17,22,25]
private noncomputable def box279 : List (Fin 29) := [6,8,12,17,20,21,22]
private noncomputable def box280 : List (Fin 29) := [5,7,13,15,18,22,23]
private noncomputable def box281 : List (Fin 29) := [6,7,12,15,18,22,23]
private noncomputable def box282 : List (Fin 29) := [6,7,13,15,18,21,23]
private noncomputable def box283 : List (Fin 29) := [5,8,13,15,18,20,23]
private noncomputable def box284 : List (Fin 29) := [3,7,9,13,19,21,27]
private noncomputable def box285 : List (Fin 29) := [3,8,11,14,17,22,25]
private noncomputable def box286 : List (Fin 29) := [6,8,9,14,19,22,24]
private noncomputable def box287 : List (Fin 29) := [5,8,11,15,17,20,24]
private noncomputable def box288 : List (Fin 29) := [3,8,9,12,17,23,27]
private noncomputable def box289 : List (Fin 29) := [5,9,11,16,17,21,23]
private noncomputable def box290 : List (Fin 29) := [5,7,9,14,17,20,27]
private noncomputable def box291 : List (Fin 29) := [5,6,8,14,17,23,27]
private noncomputable def box292 : List (Fin 29) := [5,8,12,16,17,21,23]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(1798,box277),(11455,box17),(19082,box276),(4785,box278),(2581,box152),(377,box279),(3016,box280),(4147,box281),(406,box282),(7627,box16),(5133,box283),(3161,box284),(2291,box285),(4466,box286),(3161,box287),(377,box288),(928,box289),(986,box290),(3103,box291),(174,box292)] [] 19082
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box293 : List (Fin 29) := [5,7,9,11,13,17,20]
private noncomputable def pos49 := box293 :: pos47
private noncomputable def neg49 := box293 :: neg0
private noncomputable def mask49 := fullMask 1 box293 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box293 ||| a) eq47
private noncomputable def box294 : List (Fin 29) := [1,6,14,16,19,25,26]
private noncomputable def box295 : List (Fin 29) := [2,4,12,15,19,22,28]
private noncomputable def box296 : List (Fin 29) := [1,6,8,18,22,23,28]
private noncomputable def box297 : List (Fin 29) := [1,4,8,17,21,26,28]
private noncomputable def box298 : List (Fin 29) := [2,6,13,16,19,23,25]
private noncomputable def box299 : List (Fin 29) := [1,8,13,16,21,23,25]
private noncomputable def box300 : List (Fin 29) := [2,8,12,16,19,21,25]
private noncomputable def box301 : List (Fin 29) := [2,6,11,16,18,23,26]
private noncomputable def box302 : List (Fin 29) := [2,4,8,14,19,26,28]
private noncomputable def box303 : List (Fin 29) := [1,4,13,16,18,25,28]
private noncomputable def box304 : List (Fin 29) := [2,6,12,17,19,23,25]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(464,box17),(464,box293),(87,box294),(87,box295),(58,box296),(203,box297),(87,box298),(29,box299),(87,box300),(87,box301),(29,box302),(29,box303),(29,box304)] [(58,box4)] 406
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box305 : List (Fin 29) := [1,6,9,12,15,22,25]
private noncomputable def pos51 := box305 :: pos49
private noncomputable def neg51 := box305 :: neg0
private noncomputable def mask51 := fullMask 1 box305 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box305 ||| a) eq49
private noncomputable def box306 : List (Fin 29) := [2,5,11,15,18,21,28]
private noncomputable def box307 : List (Fin 29) := [2,4,7,18,20,24,28]
private noncomputable def box308 : List (Fin 29) := [3,5,7,18,20,23,27]
private noncomputable def box309 : List (Fin 29) := [3,5,8,15,19,23,27]
private noncomputable def box310 : List (Fin 29) := [4,8,13,16,19,20,23]
private noncomputable def box311 : List (Fin 29) := [4,5,8,13,18,22,28]
private noncomputable def box312 : List (Fin 29) := [4,5,8,15,18,23,27]
private noncomputable def box313 : List (Fin 29) := [4,7,8,15,17,20,28]
private noncomputable def box314 : List (Fin 29) := [4,8,11,14,17,19,26]
private noncomputable def box315 : List (Fin 29) := [3,5,13,16,18,21,26]
private noncomputable def box316 : List (Fin 29) := [2,8,12,17,18,20,26]
private noncomputable def box317 : List (Fin 29) := [2,5,11,18,19,21,27]
private noncomputable def box318 : List (Fin 29) := [2,5,11,17,19,20,28]
private noncomputable def box319 : List (Fin 29) := [3,5,7,14,19,23,28]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(174,box306),(696,box17),(174,box307),(1421,box305),(174,box16),(29,box308),(116,box309),(145,box310),(29,box311),(145,box312),(145,box18),(261,box313),(174,box314),(116,box315),(145,box316),(29,box317),(87,box318),(145,box319)] [] 1015
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box320 : List (Fin 29) := [1,3,6,9,16,24,28]
private noncomputable def pos53 := box320 :: pos51
private noncomputable def neg53 := box320 :: neg0
private noncomputable def mask53 := fullMask 1 box320 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box320 ||| a) eq51
private noncomputable def box321 : List (Fin 29) := [5,7,12,14,19,22,23]
private noncomputable def box322 : List (Fin 29) := [4,7,12,13,17,20,26]
private noncomputable def box323 : List (Fin 29) := [5,7,8,12,18,22,27]
private noncomputable def box324 : List (Fin 29) := [4,7,8,14,20,22,26]
private noncomputable def box325 : List (Fin 29) := [2,7,11,15,19,20,27]
private noncomputable def box326 : List (Fin 29) := [2,7,11,13,19,21,27]
private noncomputable def box327 : List (Fin 29) := [2,5,11,17,19,21,27]
private noncomputable def box328 : List (Fin 29) := [5,8,11,15,17,22,23]
private noncomputable def box329 : List (Fin 29) := [2,5,11,14,20,22,27]
private noncomputable def box330 : List (Fin 29) := [2,7,13,15,17,22,26]
private noncomputable def box331 : List (Fin 29) := [2,8,11,14,18,22,26]
private noncomputable def box332 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box333 : List (Fin 29) := [2,8,12,14,18,21,26]
private noncomputable def box334 : List (Fin 29) := [5,7,11,13,17,20,26]
private noncomputable def box335 : List (Fin 29) := [4,7,13,17,18,21,23]
private noncomputable def box336 : List (Fin 29) := [5,8,13,15,17,20,23]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(2697,box17),(1508,box321),(4060,box320),(1363,box16),(986,box322),(87,box323),(116,box324),(203,box325),(290,box326),(696,box327),(377,box328),(87,box329),(435,box330),(1450,box331),(783,box332),(116,box333),(174,box334),(261,box335),(1131,box336)] [] 4060
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box337 : List (Fin 29) := [4,5,9,13,17,19,20]
private noncomputable def pos55 := box337 :: pos53
private noncomputable def neg55 := box337 :: neg0
private noncomputable def mask55 : Nat := unionDigits% 29 1 1 mask39 [4,6,7,12,15,20,23] [4,6,8,9,13,17,26] [1,3,8,14,18,23,25] [1,2,4,11,16,26,28] [5,7,9,11,13,17,20] [1,6,9,12,15,22,25] [1,3,6,9,16,24,28] [4,5,9,13,17,19,20]
private theorem cached55 : fullMask 1 box337 ||| mask53 = mask55 := by decide +kernel
private theorem eq55 : fullUnion 1 pos55 = mask55 := (congrArg (fun a => fullMask 1 box337 ||| a) eq53).trans cached55
private noncomputable def box338 : List (Fin 29) := [1,6,7,15,22,25,28]
private noncomputable def box339 : List (Fin 29) := [2,8,12,15,18,22,25]
private noncomputable def box340 : List (Fin 29) := [2,7,11,16,18,23,25]
private noncomputable def box341 : List (Fin 29) := [1,6,11,12,18,26,28]
private noncomputable def box342 : List (Fin 29) := [1,8,12,15,18,25,26]
private noncomputable def box343 : List (Fin 29) := [2,6,8,13,16,26,28]
private noncomputable def box344 : List (Fin 29) := [2,7,10,12,16,23,28]
private noncomputable def box345 : List (Fin 29) := [1,6,12,16,22,23,26]
private noncomputable def box346 : List (Fin 29) := [1,7,8,11,23,26,28]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(87,box338),(406,box17),(464,box337),(116,box339),(116,box340),(29,box341),(87,box342),(87,box343),(87,box344),(87,box345),(116,box346)] [] 406
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box347 : List (Fin 29) := [2,4,7,15,19,21,23]
private noncomputable def pos57 := box347 :: pos55
private noncomputable def neg57 := box347 :: neg0
private noncomputable def mask57 := fullMask 1 box347 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box347 ||| a) eq55
private noncomputable def box348 : List (Fin 29) := [6,9,11,13,17,18,26]
private noncomputable def box349 : List (Fin 29) := [5,9,12,14,16,18,26]
private noncomputable def box350 : List (Fin 29) := [1,6,11,13,17,25,28]
private noncomputable def box351 : List (Fin 29) := [3,7,12,14,17,20,26]
private noncomputable def box352 : List (Fin 29) := [3,8,10,13,17,20,27]
private noncomputable def box353 : List (Fin 29) := [1,8,12,15,18,22,27]
private noncomputable def box354 : List (Fin 29) := [3,6,10,13,17,24,26]
private noncomputable def box355 : List (Fin 29) := [6,8,10,14,16,20,25]
private noncomputable def box356 : List (Fin 29) := [1,8,13,15,18,24,26]
private noncomputable def box357 : List (Fin 29) := [1,6,9,13,18,26,28]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(174,box17),(261,box18),(435,box347),(29,box348),(116,box349),(145,box350),(58,box351),(29,box352),(203,box353),(145,box354),(58,box355),(29,box356),(29,box357)] [(29,box9)] 406
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box358 : List (Fin 29) := [2,5,8,11,15,17,28]
private noncomputable def pos59 := box358 :: pos57
private noncomputable def neg59 := box358 :: neg0
private noncomputable def mask59 := fullMask 1 box358 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box358 ||| a) eq57
private noncomputable def box359 : List (Fin 29) := [1,6,13,18,20,22,26]
private noncomputable def box360 : List (Fin 29) := [5,7,9,16,19,21,24]
private noncomputable def box361 : List (Fin 29) := [4,6,13,15,16,22,25]
private noncomputable def box362 : List (Fin 29) := [4,7,13,15,16,20,25]
private noncomputable def box363 : List (Fin 29) := [4,7,9,13,18,23,25]
private noncomputable def box364 : List (Fin 29) := [4,9,12,13,16,22,24]
private noncomputable def box365 : List (Fin 29) := [4,8,10,18,19,21,23]
private noncomputable def box366 : List (Fin 29) := [3,6,7,18,21,23,26]
private noncomputable def box367 : List (Fin 29) := [4,6,11,12,18,22,26]
private noncomputable def box368 : List (Fin 29) := [3,6,10,12,19,23,26]
private noncomputable def box369 : List (Fin 29) := [4,6,9,12,19,23,26]
private noncomputable def box370 : List (Fin 29) := [1,6,12,16,21,23,26]
private noncomputable def box371 : List (Fin 29) := [4,6,7,16,19,22,27]
private noncomputable def box372 : List (Fin 29) := [4,7,11,16,20,21,23]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(580,box359),(1305,box17),(1421,box358),(87,box360),(29,box361),(319,box362),(580,box363),(29,box364),(58,box365),(493,box16),(58,box366),(87,box367),(58,box368),(174,box369),(464,box370),(116,box371),(29,box372)] [] 1421
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box373 : List (Fin 29) := [1,6,10,13,16,21,26]
private noncomputable def pos61 := box373 :: pos59
private noncomputable def neg61 := box373 :: neg0
private noncomputable def mask61 := fullMask 1 box373 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box373 ||| a) eq59
private noncomputable def box374 : List (Fin 29) := [2,4,8,17,18,24,28]
private noncomputable def box375 : List (Fin 29) := [3,4,12,16,20,23,25]
private noncomputable def box376 : List (Fin 29) := [2,7,8,13,17,23,28]
private noncomputable def box377 : List (Fin 29) := [3,7,12,15,19,22,23]
private noncomputable def box378 : List (Fin 29) := [3,5,8,14,18,23,27]
private noncomputable def box379 : List (Fin 29) := [4,7,12,15,17,19,25]
private noncomputable def box380 : List (Fin 29) := [4,7,12,17,18,20,23]
private noncomputable def box381 : List (Fin 29) := [2,4,12,15,20,22,27]
private noncomputable def box382 : List (Fin 29) := [2,5,12,17,20,22,25]
private noncomputable def box383 : List (Fin 29) := [2,4,12,14,18,22,28]
private noncomputable def box384 : List (Fin 29) := [3,7,11,15,18,20,25]
private noncomputable def box385 : List (Fin 29) := [2,4,7,15,19,25,28]
private noncomputable def box386 : List (Fin 29) := [4,8,9,15,18,20,25]
private noncomputable def box387 : List (Fin 29) := [2,7,8,16,18,23,27]
private noncomputable def box388 : List (Fin 29) := [3,7,9,16,17,23,25]
private noncomputable def box389 : List (Fin 29) := [2,8,12,16,17,21,25]
private noncomputable def box390 : List (Fin 29) := [2,7,9,16,20,23,25]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(116,box374),(58,box375),(116,box16),(1189,box17),(1740,box18),(667,box376),(3045,box373),(406,box377),(1044,box378),(406,box379),(406,box380),(725,box381),(261,box382),(145,box383),(319,box384),(377,box385),(812,box386),(87,box387),(29,box388),(319,box389),(348,box390)] [] 3045
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box391 : List (Fin 29) := [1,4,8,13,20,22,27]
private noncomputable def pos63 := box391 :: pos61
private noncomputable def neg63 := box391 :: neg0
private noncomputable def mask63 := fullMask 1 box391 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box391 ||| a) eq61
private noncomputable def box392 : List (Fin 29) := [7,9,12,15,16,18,23]
private noncomputable def box393 : List (Fin 29) := [3,6,11,15,17,22,25]
private noncomputable def box394 : List (Fin 29) := [3,6,12,15,17,23,24]
private noncomputable def box395 : List (Fin 29) := [2,7,11,14,18,23,25]
private noncomputable def box396 : List (Fin 29) := [2,6,11,16,18,23,25]
private noncomputable def box397 : List (Fin 29) := [2,7,10,15,17,23,26]
private noncomputable def box398 : List (Fin 29) := [3,5,12,16,18,21,25]
private noncomputable def box399 : List (Fin 29) := [2,5,14,15,16,21,28]
private noncomputable def box400 : List (Fin 29) := [4,6,12,14,16,18,28]
private noncomputable def box401 : List (Fin 29) := [2,6,13,15,17,19,28]
private noncomputable def box402 : List (Fin 29) := [3,9,10,14,16,21,25]
private noncomputable def box403 : List (Fin 29) := [6,8,10,14,17,18,25]
private noncomputable def box404 : List (Fin 29) := [6,9,10,14,15,18,26]
private noncomputable def box405 : List (Fin 29) := [2,6,12,16,17,22,26]
private noncomputable def box406 : List (Fin 29) := [2,7,12,15,17,21,26]
private noncomputable def box407 : List (Fin 29) := [4,7,12,15,17,21,23]
private noncomputable def box408 : List (Fin 29) := [3,6,10,14,18,21,26]
private noncomputable def box409 : List (Fin 29) := [1,6,15,17,18,23,26]
private noncomputable def box410 : List (Fin 29) := [4,7,12,14,15,21,25]
private noncomputable def box411 : List (Fin 29) := [3,7,10,14,16,23,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(145,box392),(348,box16),(2958,box18),(348,box17),(29,box393),(348,box394),(29,box395),(812,box396),(3306,box391),(522,box397),(522,box398),(174,box399),(174,box400),(348,box401),(87,box402),(261,box403),(116,box404),(319,box405),(1450,box406),(29,box407),(899,box408),(348,box409),(145,box410),(1421,box411)] [] 3654
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box412 : List (Fin 29) := [1,6,8,13,18,22,28]
private noncomputable def pos65 := box412 :: pos63
private noncomputable def neg65 := box412 :: neg0
private noncomputable def mask65 := fullMask 1 box412 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box412 ||| a) eq63
private noncomputable def box413 : List (Fin 29) := [2,4,11,16,19,23,26]
private noncomputable def box414 : List (Fin 29) := [4,5,9,16,17,23,25]
private noncomputable def box415 : List (Fin 29) := [4,7,11,15,17,20,23]
private noncomputable def box416 : List (Fin 29) := [5,8,10,12,16,19,25]
private noncomputable def box417 : List (Fin 29) := [2,5,9,15,20,23,26]
private noncomputable def box418 : List (Fin 29) := [2,7,12,15,17,21,25]
private noncomputable def box419 : List (Fin 29) := [2,9,12,16,17,19,25]
private noncomputable def box420 : List (Fin 29) := [1,5,12,15,20,25,26]
private noncomputable def box421 : List (Fin 29) := [3,7,11,15,17,19,25]
private noncomputable def box422 : List (Fin 29) := [2,7,12,14,16,20,27]
private noncomputable def box423 : List (Fin 29) := [4,7,9,12,17,22,25]
private noncomputable def box424 : List (Fin 29) := [4,6,9,12,18,21,26]
private noncomputable def box425 : List (Fin 29) := [2,6,12,16,18,20,26]
private noncomputable def box426 : List (Fin 29) := [5,7,11,12,17,19,25]
private noncomputable def box427 : List (Fin 29) := [4,7,11,13,16,19,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(58,box18),(348,box412),(348,box17),(87,box413),(58,box414),(116,box415),(58,box416),(145,box417),(29,box418),(58,box419),(58,box420),(58,box421),(58,box422),(58,box423),(29,box424),(29,box425),(29,box426),(58,box427)] [] 406
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box428 : List (Fin 29) := [1,7,15,16,19,22,23]
private noncomputable def box429 : List (Fin 29) := [2,3,6,12,20,27,28]
private noncomputable def box430 : List (Fin 29) := [2,7,8,17,18,20,27]
private noncomputable def box431 : List (Fin 29) := [4,8,12,13,14,18,25]
private noncomputable def box432 : List (Fin 29) := [3,6,13,15,17,18,25]
private noncomputable def box433 : List (Fin 29) := [2,3,9,16,20,25,26]
private noncomputable def box434 : List (Fin 29) := [2,4,8,17,20,23,26]
private noncomputable def box435 : List (Fin 29) := [2,3,9,18,21,23,26]
private noncomputable def box436 : List (Fin 29) := [5,7,10,12,13,22,25]
private noncomputable def box437 : List (Fin 29) := [5,7,9,12,13,22,26]
private noncomputable def box438 : List (Fin 29) := [6,8,10,12,16,20,22]
private noncomputable def box439 : List (Fin 29) := [2,8,12,15,16,18,26]
private noncomputable def box440 : List (Fin 29) := [2,6,10,14,16,21,27]
private noncomputable def box441 : List (Fin 29) := [2,6,11,15,17,20,26]
private noncomputable def box442 : List (Fin 29) := [1,4,7,11,21,27,28]
private noncomputable def box443 : List (Fin 29) := [1,4,7,13,21,25,28]
private noncomputable def box444 : List (Fin 29) := [1,4,10,12,17,26,28]
private noncomputable def box445 : List (Fin 29) := [3,6,7,12,16,22,28]
private noncomputable def box446 : List (Fin 29) := [1,4,6,12,21,27,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(41905,box428),(145,box429),(6728,box430),(25984,box431),(29841,box432),(56086,box18),(870,box433),(31291,box434),(8816,box435),(41296,box17),(9686,box436),(16240,box437),(10933,box438),(3364,box439),(14732,box440),(16066,box441),(9860,box442),(261,box443),(5365,box444),(1044,box445),(9251,box446)] [] 82012
private theorem checked67 : leaf67.checkCount tally 6 376740 mask65 pos65 neg0 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq65 checked67
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box412 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box391 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box373 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box358 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box347 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box337 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box320 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box305 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box293 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box276 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box267 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box258 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box251 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box242 (by decide) ok41 ok40
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box63 (by decide) ok39 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box55 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box47 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box40 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box35 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box28 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box19 (by decide) ok3 ok2
private noncomputable def box447 : List (Fin 29) := [0,3,6,15,19,26,28]
private noncomputable def pos68 := box447 :: pos0
private noncomputable def neg68 := box447 :: seedNeg
private noncomputable def mask68 := fullMask 1 box447 ||| mask0
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box447 ||| a) eq0
private noncomputable def box448 : List (Fin 29) := [4,7,8,10,13,16,24]
private noncomputable def pos69 := box448 :: pos0
private noncomputable def neg69 := box448 :: neg68
private noncomputable def mask69 := fullMask 1 box448 ||| mask0
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box448 ||| a) eq0
private noncomputable def box449 : List (Fin 29) := [2,5,11,15,21,23,27]
private noncomputable def box450 : List (Fin 29) := [2,6,13,14,20,22,27]
private noncomputable def box451 : List (Fin 29) := [1,6,11,16,22,23,28]
private noncomputable def box452 : List (Fin 29) := [2,5,14,16,22,23,26]
private noncomputable def box453 : List (Fin 29) := [2,5,12,17,18,22,28]
private noncomputable def box454 : List (Fin 29) := [1,5,13,17,21,23,28]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(145,box447),(232,box448),(116,box449),(174,box16),(29,box450),(58,box17),(29,box451),(29,box452),(29,box453),(29,box454)] [(29,box18)] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask0 pos0 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos0 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq0 checked70
private noncomputable def box455 : List (Fin 29) := [1,3,7,13,15,22,27]
private noncomputable def pos71 := box455 :: pos69
private noncomputable def neg71 := box455 :: neg68
private noncomputable def mask71 := fullMask 1 box455 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box455 ||| a) eq69
private noncomputable def box456 : List (Fin 29) := [4,9,10,17,20,21,24]
private noncomputable def box457 : List (Fin 29) := [5,6,11,12,18,24,26]
private noncomputable def box458 : List (Fin 29) := [6,9,10,12,17,21,26]
private noncomputable def box459 : List (Fin 29) := [6,7,11,14,17,21,25]
private noncomputable def box460 : List (Fin 29) := [5,8,10,11,18,24,26]
private noncomputable def box461 : List (Fin 29) := [2,6,11,17,19,23,26]
private noncomputable def box462 : List (Fin 29) := [5,6,11,15,17,23,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(29,box447),(58,box456),(348,box455),(145,box16),(29,box457),(29,box458),(29,box459),(58,box460),(58,box461),(29,box462),(58,box17)] [(29,box4)] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box463 : List (Fin 29) := [5,7,9,12,13,17,23]
private noncomputable def pos73 := box463 :: pos71
private noncomputable def neg73 := box463 :: neg68
private noncomputable def mask73 := fullMask 1 box463 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box463 ||| a) eq71
private noncomputable def box464 : List (Fin 29) := [2,8,11,18,20,22,25]
private noncomputable def box465 : List (Fin 29) := [2,8,13,15,20,22,25]
private noncomputable def box466 : List (Fin 29) := [2,10,11,15,16,21,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(203,box447),(232,box463),(29,box16),(203,box17),(145,box464),(29,box465),(29,box466)] [(29,box18)] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box467 : List (Fin 29) := [1,8,11,13,16,19,22]
private noncomputable def pos75 := box467 :: pos73
private noncomputable def neg75 := box467 :: neg68
private noncomputable def mask75 := fullMask 1 box467 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box467 ||| a) eq73
private noncomputable def box468 : List (Fin 29) := [4,5,10,14,18,24,26]
private noncomputable def box469 : List (Fin 29) := [5,7,11,12,18,24,25]
private noncomputable def box470 : List (Fin 29) := [4,6,8,12,18,25,27]
private noncomputable def box471 : List (Fin 29) := [4,7,9,12,17,23,27]
private noncomputable def box472 : List (Fin 29) := [2,5,7,15,21,25,28]
private noncomputable def box473 : List (Fin 29) := [4,6,10,15,18,23,25]
private noncomputable def box474 : List (Fin 29) := [2,6,9,17,20,24,26]
private noncomputable def box475 : List (Fin 29) := [4,5,7,18,23,25,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box447),(116,box468),(551,box467),(29,box469),(58,box470),(145,box471),(203,box17),(203,box472),(87,box473),(58,box474),(29,box475)] [] 406
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box476 : List (Fin 29) := [2,8,9,12,16,19,23]
private noncomputable def pos77 := box476 :: pos75
private noncomputable def neg77 := box476 :: neg68
private noncomputable def mask77 := fullMask 1 box476 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box476 ||| a) eq75
private noncomputable def box477 : List (Fin 29) := [1,6,13,17,20,23,27]
private noncomputable def box478 : List (Fin 29) := [1,6,15,17,21,22,27]
private noncomputable def box479 : List (Fin 29) := [4,5,15,16,18,22,25]
private noncomputable def box480 : List (Fin 29) := [4,7,11,14,18,21,25]
private noncomputable def box481 : List (Fin 29) := [4,7,11,13,18,22,25]
private noncomputable def box482 : List (Fin 29) := [1,7,12,16,17,24,28]
private noncomputable def box483 : List (Fin 29) := [1,7,14,16,18,22,28]
private noncomputable def box484 : List (Fin 29) := [1,7,11,15,17,25,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(29,box477),(29,box478),(986,box447),(1276,box476),(203,box479),(29,box480),(667,box481),(957,box17),(29,box482),(116,box483),(145,box484)] [(261,box9)] 1015
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box485 : List (Fin 29) := [1,5,8,11,17,22,26]
private noncomputable def pos79 := box485 :: pos77
private noncomputable def neg79 := box485 :: neg68
private noncomputable def mask79 := fullMask 1 box485 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box485 ||| a) eq77
private noncomputable def box486 : List (Fin 29) := [4,6,13,15,16,20,27]
private noncomputable def box487 : List (Fin 29) := [2,7,13,15,19,23,25]
private noncomputable def box488 : List (Fin 29) := [4,7,12,15,18,20,25]
private noncomputable def box489 : List (Fin 29) := [4,7,13,14,19,20,25]
private noncomputable def box490 : List (Fin 29) := [4,7,9,15,16,20,28]
private noncomputable def box491 : List (Fin 29) := [3,7,9,15,16,21,28]
private noncomputable def box492 : List (Fin 29) := [2,4,10,16,19,23,28]
private noncomputable def box493 : List (Fin 29) := [4,6,13,16,18,22,24]
private noncomputable def box494 : List (Fin 29) := [4,6,12,16,18,23,24]
private noncomputable def box495 : List (Fin 29) := [3,7,10,13,16,21,28]
private noncomputable def box496 : List (Fin 29) := [2,6,13,16,19,24,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(319,box17),(609,box485),(116,box486),(116,box487),(58,box488),(87,box489),(116,box16),(58,box490),(58,box491),(58,box492),(29,box493),(29,box494),(29,box495),(29,box496)] [(29,box12)] 406
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box497 : List (Fin 29) := [1,5,8,12,15,19,28]
private noncomputable def pos81 := box497 :: pos79
private noncomputable def neg81 := box497 :: neg68
private noncomputable def mask81 : Nat := unionDigits% 29 1 1 seedMask [0,5,9,11,19,24,28] [4,7,8,10,13,16,24] [1,3,7,13,15,22,27] [5,7,9,12,13,17,23] [1,8,11,13,16,19,22] [2,8,9,12,16,19,23] [1,5,8,11,17,22,26] [1,5,8,12,15,19,28]
private theorem cached81 : fullMask 1 box497 ||| mask79 = mask81 := by decide +kernel
private theorem eq81 : fullUnion 1 pos81 = mask81 := (congrArg (fun a => fullMask 1 box497 ||| a) eq79).trans cached81
private noncomputable def box498 : List (Fin 29) := [2,6,10,14,20,22,27]
private noncomputable def box499 : List (Fin 29) := [3,5,11,17,21,22,25]
private noncomputable def box500 : List (Fin 29) := [4,7,9,16,20,23,24]
private noncomputable def box501 : List (Fin 29) := [2,9,13,16,18,20,26]
private noncomputable def box502 : List (Fin 29) := [2,9,12,13,18,23,26]
private noncomputable def box503 : List (Fin 29) := [4,7,11,13,17,23,25]
private noncomputable def box504 : List (Fin 29) := [2,6,13,16,18,22,26]
private noncomputable def box505 : List (Fin 29) := [2,6,11,17,18,23,26]
private noncomputable def box506 : List (Fin 29) := [2,7,11,15,18,23,26]
private noncomputable def box507 : List (Fin 29) := [2,7,11,17,18,22,26]
private noncomputable def box508 : List (Fin 29) := [6,7,9,13,16,23,26]
private noncomputable def box509 : List (Fin 29) := [4,6,11,13,17,22,26]
private noncomputable def box510 : List (Fin 29) := [4,6,9,16,19,22,25]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(29,box498),(29,box499),(667,box497),(580,box17),(87,box500),(29,box501),(58,box502),(87,box16),(203,box503),(29,box504),(145,box505),(58,box506),(203,box507),(58,box508),(29,box509),(290,box510)] [(58,box18)] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box511 : List (Fin 29) := [4,5,8,11,15,20,23]
private noncomputable def pos83 := box511 :: pos81
private noncomputable def neg83 := box511 :: neg68
private noncomputable def mask83 := fullMask 1 box511 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box511 ||| a) eq81
private noncomputable def box512 : List (Fin 29) := [2,10,14,15,17,22,25]
private noncomputable def box513 : List (Fin 29) := [2,7,9,14,18,22,28]
private noncomputable def box514 : List (Fin 29) := [2,7,10,13,19,25,26]
private noncomputable def box515 : List (Fin 29) := [1,7,12,13,18,25,28]
private noncomputable def box516 : List (Fin 29) := [2,9,12,16,17,21,26]
private noncomputable def box517 : List (Fin 29) := [2,7,8,13,17,25,28]
private noncomputable def box518 : List (Fin 29) := [1,7,13,17,19,22,27]
private noncomputable def box519 : List (Fin 29) := [2,6,12,16,17,24,26]
private noncomputable def box520 : List (Fin 29) := [2,6,10,16,18,24,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(145,box447),(464,box511),(116,box16),(290,box17),(29,box512),(87,box513),(29,box514),(145,box515),(116,box516),(29,box517),(116,box518),(58,box519),(58,box520)] [] 406
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box521 : List (Fin 29) := [1,8,11,12,16,18,25]
private noncomputable def pos85 := box521 :: pos83
private noncomputable def neg85 := box521 :: neg68
private noncomputable def mask85 := fullMask 1 box521 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box521 ||| a) eq83
private noncomputable def box522 : List (Fin 29) := [2,5,12,17,19,20,28]
private noncomputable def box523 : List (Fin 29) := [2,7,10,13,17,22,28]
private noncomputable def box524 : List (Fin 29) := [3,6,9,14,17,22,27]
private noncomputable def box525 : List (Fin 29) := [2,7,9,14,20,22,27]
private noncomputable def box526 : List (Fin 29) := [4,7,9,16,21,22,24]
private noncomputable def box527 : List (Fin 29) := [4,7,10,14,20,22,24]
private noncomputable def box528 : List (Fin 29) := [5,6,13,17,19,22,23]
private noncomputable def box529 : List (Fin 29) := [4,5,7,13,19,23,28]
private noncomputable def box530 : List (Fin 29) := [2,5,9,15,20,23,27]
private noncomputable def box531 : List (Fin 29) := [2,4,9,14,21,23,28]
private noncomputable def box532 : List (Fin 29) := [2,5,7,17,22,24,27]
private noncomputable def box533 : List (Fin 29) := [4,7,10,13,17,21,26]
private noncomputable def box534 : List (Fin 29) := [4,6,7,13,20,23,27]
private noncomputable def box535 : List (Fin 29) := [2,6,10,13,20,21,28]
private noncomputable def box536 : List (Fin 29) := [2,5,9,17,22,23,26]
private noncomputable def box537 : List (Fin 29) := [5,7,13,14,17,21,24]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(174,box522),(8671,box447),(348,box523),(16037,box521),(783,box524),(435,box525),(377,box284),(1914,box526),(4698,box527),(3393,box528),(5539,box17),(1769,box529),(5539,box530),(2059,box531),(1363,box532),(2436,box533),(174,box534),(1189,box535),(1276,box536),(696,box537)] [] 14210
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box538 : List (Fin 29) := [1,2,6,9,16,26,28]
private noncomputable def pos87 := box538 :: pos85
private noncomputable def neg87 := box538 :: neg68
private noncomputable def mask87 := fullMask 1 box538 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box538 ||| a) eq85
private noncomputable def box539 : List (Fin 29) := [3,7,8,13,19,22,27]
private noncomputable def box540 : List (Fin 29) := [5,7,14,15,18,21,23]
private noncomputable def box541 : List (Fin 29) := [4,7,12,15,20,22,23]
private noncomputable def box542 : List (Fin 29) := [5,7,13,14,15,23,25]
private noncomputable def box543 : List (Fin 29) := [3,5,11,13,18,22,27]
private noncomputable def box544 : List (Fin 29) := [4,8,11,13,17,21,25]
private noncomputable def box545 : List (Fin 29) := [4,7,11,13,17,22,25]
private noncomputable def box546 : List (Fin 29) := [4,8,11,17,18,22,23]
private noncomputable def box547 : List (Fin 29) := [3,7,11,13,18,23,25]
private noncomputable def box548 : List (Fin 29) := [4,9,12,15,17,22,23]
private noncomputable def box549 : List (Fin 29) := [4,8,11,15,19,20,24]
private noncomputable def box550 : List (Fin 29) := [4,8,12,13,18,20,25]
private noncomputable def box551 : List (Fin 29) := [5,8,12,14,17,20,24]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(609,box538),(87,box539),(377,box17),(232,box16),(203,box540),(58,box541),(58,box542),(145,box543),(29,box544),(174,box545),(174,box546),(29,box547),(29,box548),(29,box549),(87,box550),(203,box551)] [] 609
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box552 : List (Fin 29) := [2,7,10,14,16,17,23]
private noncomputable def pos89 := box552 :: pos87
private noncomputable def neg89 := box552 :: neg68
private noncomputable def mask89 := fullMask 1 box552 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box552 ||| a) eq87
private noncomputable def box553 : List (Fin 29) := [1,6,9,13,20,25,28]
private noncomputable def box554 : List (Fin 29) := [4,8,13,14,15,22,25]
private noncomputable def box555 : List (Fin 29) := [2,5,12,13,20,22,27]
private noncomputable def box556 : List (Fin 29) := [1,10,13,16,20,22,25]
private noncomputable def box557 : List (Fin 29) := [1,5,13,18,21,22,27]
private noncomputable def box558 : List (Fin 29) := [4,7,8,11,21,22,27]
private noncomputable def box559 : List (Fin 29) := [5,7,8,13,18,22,26]
private noncomputable def box560 : List (Fin 29) := [4,6,9,12,20,22,26]
private noncomputable def box561 : List (Fin 29) := [3,5,12,13,22,23,25]
private noncomputable def box562 : List (Fin 29) := [1,4,11,13,22,25,28]
private noncomputable def box563 : List (Fin 29) := [1,5,11,13,22,24,28]
private noncomputable def box564 : List (Fin 29) := [4,6,8,12,18,21,28]
private noncomputable def box565 : List (Fin 29) := [4,5,9,13,18,22,27]
private noncomputable def box566 : List (Fin 29) := [4,5,8,17,20,24,25]
private noncomputable def box567 : List (Fin 29) := [4,5,8,12,18,25,27]
private noncomputable def box568 : List (Fin 29) := [5,6,10,12,21,22,25]
private noncomputable def box569 : List (Fin 29) := [4,6,8,13,19,21,27]
private noncomputable def box570 : List (Fin 29) := [4,5,8,13,21,24,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(5626,box553),(18763,box447),(174,box554),(36366,box552),(174,box555),(20329,box16),(174,box556),(232,box557),(5597,box558),(3103,box559),(5365,box560),(174,box561),(1044,box562),(9309,box563),(17603,box17),(1798,box564),(5220,box565),(319,box566),(5713,box567),(2987,box568),(2001,box569),(9309,box570)] [] 36540
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box571 : List (Fin 29) := [1,6,9,15,17,20,25]
private noncomputable def pos91 := box571 :: pos89
private noncomputable def neg91 := box571 :: neg68
private noncomputable def mask91 := fullMask 1 box571 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box571 ||| a) eq89
private noncomputable def box572 : List (Fin 29) := [2,5,8,14,22,23,27]
private noncomputable def box573 : List (Fin 29) := [2,5,8,14,18,24,28]
private noncomputable def box574 : List (Fin 29) := [2,4,11,13,21,22,28]
private noncomputable def box575 : List (Fin 29) := [3,4,10,14,18,23,27]
private noncomputable def box576 : List (Fin 29) := [5,8,10,11,18,21,26]
private noncomputable def box577 : List (Fin 29) := [3,5,11,13,18,23,26]
private noncomputable def box578 : List (Fin 29) := [2,5,12,13,18,23,27]
private noncomputable def box579 : List (Fin 29) := [4,7,12,16,18,22,23]
private noncomputable def box580 : List (Fin 29) := [4,8,11,12,19,23,24]
private noncomputable def box581 : List (Fin 29) := [4,7,10,12,16,21,27]
private noncomputable def box582 : List (Fin 29) := [4,8,12,14,16,22,24]
private noncomputable def box583 : List (Fin 29) := [2,5,10,12,19,23,28]
private noncomputable def box584 : List (Fin 29) := [2,5,12,14,19,23,26]
private noncomputable def box585 : List (Fin 29) := [2,8,11,13,16,21,28]
private noncomputable def box586 : List (Fin 29) := [2,7,8,12,18,24,28]
private noncomputable def box587 : List (Fin 29) := [4,8,11,13,18,22,24]
private noncomputable def box588 : List (Fin 29) := [2,7,8,13,19,22,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(638,box572),(319,box573),(12383,box571),(4640,box447),(464,box574),(116,box575),(7743,box17),(2349,box576),(3045,box577),(1653,box578),(2262,box579),(290,box580),(2088,box172),(145,box581),(1392,box582),(2030,box583),(2349,box584),(1682,box585),(174,box586),(2465,box587),(3074,box588)] [] 12383
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box589 : List (Fin 29) := [4,5,7,10,13,17,28]
private noncomputable def pos93 := box589 :: pos91
private noncomputable def neg93 := box589 :: neg68
private noncomputable def mask93 := fullMask 1 box589 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box589 ||| a) eq91
private noncomputable def box590 : List (Fin 29) := [2,8,12,15,20,22,24]
private noncomputable def box591 : List (Fin 29) := [1,9,14,16,18,22,26]
private noncomputable def box592 : List (Fin 29) := [2,8,9,15,18,23,26]
private noncomputable def box593 : List (Fin 29) := [2,6,8,15,22,23,26]
private noncomputable def box594 : List (Fin 29) := [2,6,13,16,20,21,25]
private noncomputable def box595 : List (Fin 29) := [3,8,12,15,16,21,25]
private noncomputable def box596 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def box597 : List (Fin 29) := [1,8,12,16,20,24,25]
private noncomputable def box598 : List (Fin 29) := [2,5,9,15,21,23,26]
private noncomputable def box599 : List (Fin 29) := [1,9,11,16,19,23,26]
private noncomputable def box600 : List (Fin 29) := [2,8,13,16,18,22,24]
private noncomputable def box601 : List (Fin 29) := [3,8,9,16,20,22,24]
private noncomputable def box602 : List (Fin 29) := [2,6,12,15,20,22,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(609,box589),(58,box447),(29,box590),(464,box17),(87,box591),(406,box16),(29,box592),(319,box593),(29,box594),(58,box595),(145,box596),(58,box597),(58,box598),(58,box599),(87,box600),(29,box601),(58,box602)] [(58,box18)] 609
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box603 : List (Fin 29) := [1,5,8,11,19,23,26]
private noncomputable def pos95 := box603 :: pos93
private noncomputable def neg95 := box603 :: neg68
private noncomputable def mask95 := fullMask 1 box603 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box603 ||| a) eq93
private noncomputable def box604 : List (Fin 29) := [2,6,13,14,16,22,27]
private noncomputable def box605 : List (Fin 29) := [3,6,9,16,18,22,25]
private noncomputable def box606 : List (Fin 29) := [2,4,11,16,17,22,28]
private noncomputable def box607 : List (Fin 29) := [4,7,10,16,17,20,25]
private noncomputable def box608 : List (Fin 29) := [6,7,11,13,15,22,25]
private noncomputable def box609 : List (Fin 29) := [4,7,12,13,16,18,28]
private noncomputable def box610 : List (Fin 29) := [2,9,13,15,18,20,25]
private noncomputable def box611 : List (Fin 29) := [2,7,9,15,17,21,28]
private noncomputable def box612 : List (Fin 29) := [2,6,9,13,18,22,28]
private noncomputable def box613 : List (Fin 29) := [4,6,12,14,17,22,24]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box16),(145,box17),(29,box447),(203,box603),(29,box604),(29,box605),(29,box606),(58,box607),(29,box608),(58,box609),(58,box610),(58,box611),(29,box612),(58,box613)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box614 : List (Fin 29) := [2,4,9,13,18,22,25]
private noncomputable def pos97 := box614 :: pos95
private noncomputable def neg97 := box614 :: neg68
private noncomputable def mask97 : Nat := unionDigits% 29 1 1 mask81 [4,5,8,11,15,20,23] [1,8,11,12,16,18,25] [1,2,6,9,16,26,28] [2,7,10,14,16,17,23] [1,6,9,15,17,20,25] [4,5,7,10,13,17,28] [1,5,8,11,19,23,26] [2,4,9,13,18,22,25]
private theorem cached97 : fullMask 1 box614 ||| mask95 = mask97 := by decide +kernel
private theorem eq97 : fullUnion 1 pos97 = mask97 := (congrArg (fun a => fullMask 1 box614 ||| a) eq95).trans cached97
private noncomputable def box615 : List (Fin 29) := [4,6,8,12,16,23,27]
private noncomputable def box616 : List (Fin 29) := [7,8,11,12,16,21,24]
private noncomputable def box617 : List (Fin 29) := [5,7,12,14,17,21,23]
private noncomputable def box618 : List (Fin 29) := [5,7,12,15,17,20,23]
private noncomputable def box619 : List (Fin 29) := [1,8,10,12,20,23,28]
private noncomputable def box620 : List (Fin 29) := [1,8,11,15,16,23,28]
private noncomputable def box621 : List (Fin 29) := [1,7,10,16,17,23,28]
private noncomputable def box622 : List (Fin 29) := [1,8,12,17,20,21,26]
private noncomputable def box623 : List (Fin 29) := [1,7,11,16,19,22,27]
private noncomputable def box624 : List (Fin 29) := [6,7,10,11,16,20,27]
private noncomputable def box625 : List (Fin 29) := [5,7,11,14,17,20,24]
private noncomputable def box626 : List (Fin 29) := [6,7,10,14,17,20,24]
private noncomputable def box627 : List (Fin 29) := [5,8,10,14,17,20,24]
private noncomputable def box628 : List (Fin 29) := [5,8,11,14,17,19,24]
private noncomputable def box629 : List (Fin 29) := [1,6,12,16,20,23,26]
private noncomputable def box630 : List (Fin 29) := [5,6,10,12,16,20,27]
private noncomputable def box631 : List (Fin 29) := [5,7,11,12,16,20,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(493,box447),(812,box614),(87,box615),(58,box616),(406,box17),(145,box617),(58,box618),(87,box619),(174,box620),(58,box621),(203,box622),(174,box623),(87,box624),(87,box625),(58,box626),(58,box627),(145,box628),(29,box629),(58,box630),(87,box631)] [] 812
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box632 : List (Fin 29) := [1,8,12,16,18,20,24]
private noncomputable def pos99 := box632 :: pos97
private noncomputable def neg99 := box632 :: neg68
private noncomputable def mask99 := fullMask 1 box632 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box632 ||| a) eq97
private noncomputable def box633 : List (Fin 29) := [2,4,7,16,21,23,27]
private noncomputable def box634 : List (Fin 29) := [2,8,9,11,16,23,28]
private noncomputable def box635 : List (Fin 29) := [4,7,11,13,17,19,25]
private noncomputable def box636 : List (Fin 29) := [2,7,11,15,19,21,25]
private noncomputable def box637 : List (Fin 29) := [2,5,11,13,17,23,27]
private noncomputable def box638 : List (Fin 29) := [2,6,10,13,19,23,26]
private noncomputable def box639 : List (Fin 29) := [2,6,10,12,17,23,27]
private noncomputable def box640 : List (Fin 29) := [2,5,9,13,18,22,28]
private noncomputable def box641 : List (Fin 29) := [4,7,10,14,18,22,23]
private noncomputable def box642 : List (Fin 29) := [1,5,9,13,22,23,28]
private noncomputable def box643 : List (Fin 29) := [5,8,9,11,17,22,25]
private noncomputable def box644 : List (Fin 29) := [4,6,9,12,17,21,26]
private noncomputable def box645 : List (Fin 29) := [4,6,8,11,17,22,27]
private noncomputable def box646 : List (Fin 29) := [2,7,9,14,16,23,27]
private noncomputable def box647 : List (Fin 29) := [2,5,9,14,20,22,27]
private noncomputable def box648 : List (Fin 29) := [4,7,9,12,14,22,27]
private noncomputable def box649 : List (Fin 29) := [2,7,8,14,17,23,27]
private noncomputable def box650 : List (Fin 29) := [4,7,10,13,15,22,25]
private noncomputable def box651 : List (Fin 29) := [4,7,9,13,15,21,26]
private noncomputable def box652 : List (Fin 29) := [1,5,11,17,20,23,26]
private noncomputable def box653 : List (Fin 29) := [4,5,10,14,17,23,25]
private noncomputable def box654 : List (Fin 29) := [5,7,11,14,16,21,23]
private noncomputable def box655 : List (Fin 29) := [2,5,9,14,16,23,28]
private noncomputable def box656 : List (Fin 29) := [5,7,9,11,17,23,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(15283,box17),(493,box633),(16182,box447),(1943,box634),(5887,box635),(22794,box632),(6235,box636),(3190,box637),(3161,box638),(783,box639),(6264,box640),(2407,box641),(3915,box642),(928,box643),(6873,box644),(4466,box645),(986,box646),(3915,box647),(1015,box648),(1334,box649),(8555,box650),(493,box651),(4756,box652),(1276,box653),(2088,box654),(3161,box655),(1972,box656)] [] 31465
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box657 : List (Fin 29) := [1,7,11,13,21,22,26]
private noncomputable def box658 : List (Fin 29) := [1,7,11,12,20,24,26]
private noncomputable def box659 : List (Fin 29) := [1,7,10,14,19,21,27]
private noncomputable def box660 : List (Fin 29) := [1,4,8,15,22,25,26]
private noncomputable def box661 : List (Fin 29) := [2,6,12,16,17,23,24]
private noncomputable def box662 : List (Fin 29) := [2,4,5,18,19,23,28]
private noncomputable def box663 : List (Fin 29) := [2,4,5,11,19,27,28]
private noncomputable def box664 : List (Fin 29) := [4,8,9,13,16,17,27]
private noncomputable def box665 : List (Fin 29) := [3,5,9,14,17,18,28]
private noncomputable def box666 : List (Fin 29) := [4,6,8,9,17,22,27]
private noncomputable def box667 : List (Fin 29) := [5,7,8,9,15,21,28]
private noncomputable def box668 : List (Fin 29) := [4,7,10,11,15,22,25]
private noncomputable def box669 : List (Fin 29) := [2,10,11,14,15,22,25]
private noncomputable def box670 : List (Fin 29) := [4,8,11,13,14,19,25]
private noncomputable def box671 : List (Fin 29) := [4,10,11,13,14,18,25]
private noncomputable def box672 : List (Fin 29) := [2,9,11,13,19,20,25]
private noncomputable def box673 : List (Fin 29) := [1,2,8,16,22,24,28]
private noncomputable def box674 : List (Fin 29) := [1,5,12,13,16,25,27]
private noncomputable def box675 : List (Fin 29) := [1,5,9,16,20,22,27]
private noncomputable def box676 : List (Fin 29) := [1,5,9,13,18,25,27]
private noncomputable def box677 : List (Fin 29) := [1,5,13,17,20,22,25]
private noncomputable def box678 : List (Fin 29) := [5,7,8,12,15,20,26]
private noncomputable def box679 : List (Fin 29) := [5,8,11,13,16,18,23]
private noncomputable def box680 : List (Fin 29) := [4,8,10,13,16,20,23]
private noncomputable def box681 : List (Fin 29) := [4,8,12,13,15,20,23]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(12122,box657),(1566,box658),(10933,box659),(6931,box660),(19836,box661),(8961,box662),(435,box663),(3422,box664),(10440,box665),(6119,box666),(2233,box667),(8613,box668),(1566,box669),(870,box670),(1479,box671),(6119,box672),(14848,box447),(3886,box673),(15515,box17),(2349,box674),(10440,box16),(580,box675),(1450,box676),(986,box677),(5336,box678),(8033,box679),(2697,box680),(1276,box681)] [] 40803
private theorem checked101 : leaf101.checkCount tally 6 376740 mask99 pos99 neg68 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq99 checked101
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg68 := SignCertificate.splitExcludes box632 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg68 := SignCertificate.splitExcludes box614 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg68 := SignCertificate.splitExcludes box603 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg68 := SignCertificate.splitExcludes box589 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg68 := SignCertificate.splitExcludes box571 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg68 := SignCertificate.splitExcludes box552 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg68 := SignCertificate.splitExcludes box538 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg68 := SignCertificate.splitExcludes box521 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg68 := SignCertificate.splitExcludes box511 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg68 := SignCertificate.splitExcludes box497 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg68 := SignCertificate.splitExcludes box485 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg68 := SignCertificate.splitExcludes box476 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg68 := SignCertificate.splitExcludes box467 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg68 := SignCertificate.splitExcludes box463 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg68 := SignCertificate.splitExcludes box455 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos0 neg68 := SignCertificate.splitExcludes box448 (by decide) ok71 ok70
private noncomputable def box682 : List (Fin 29) := [1,3,5,11,17,21,28]
private noncomputable def pos102 := box682 :: pos68
private noncomputable def neg102 := box682 :: seedNeg
private noncomputable def mask102 := fullMask 1 box682 ||| mask68
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box682 ||| a) eq68
private noncomputable def box683 : List (Fin 29) := [6,7,8,13,19,23,26]
private noncomputable def box684 : List (Fin 29) := [2,7,10,15,20,23,26]
private noncomputable def box685 : List (Fin 29) := [4,8,9,14,15,23,27]
private noncomputable def box686 : List (Fin 29) := [4,6,9,16,19,24,25]
private noncomputable def box687 : List (Fin 29) := [2,8,9,16,19,25,26]
private noncomputable def box688 : List (Fin 29) := [6,7,10,14,16,24,25]
private noncomputable def box689 : List (Fin 29) := [5,7,9,13,16,24,26]
private noncomputable def box690 : List (Fin 29) := [2,7,12,15,18,23,26]
private noncomputable def box691 : List (Fin 29) := [6,8,11,14,15,23,25]
private noncomputable def box692 : List (Fin 29) := [2,8,11,13,19,24,26]
private noncomputable def box693 : List (Fin 29) := [2,8,12,14,16,24,27]
private noncomputable def box694 : List (Fin 29) := [2,8,12,15,16,23,27]
private noncomputable def box695 : List (Fin 29) := [6,8,12,14,16,22,24]
private noncomputable def box696 : List (Fin 29) := [2,8,10,14,19,22,27]
private noncomputable def box697 : List (Fin 29) := [5,8,10,15,16,20,26]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(4176,box682),(1827,box17),(638,box683),(493,box684),(2349,box16),(464,box685),(174,box686),(58,box687),(406,box688),(986,box689),(725,box690),(261,box691),(87,box692),(174,box693),(667,box694),(377,box695),(116,box696),(406,box697)] [(783,box18),(145,box447)] 3248
private theorem checked103 : leaf103.checkCount tally 6 376740 mask68 pos68 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos68 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq68 checked103
private noncomputable def box698 : List (Fin 29) := [1,5,8,12,17,22,25]
private noncomputable def pos104 := box698 :: pos102
private noncomputable def neg104 := box698 :: seedNeg
private noncomputable def mask104 := fullMask 1 box698 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box698 ||| a) eq102
private noncomputable def box699 : List (Fin 29) := [2,7,11,15,17,21,28]
private noncomputable def box700 : List (Fin 29) := [2,4,12,16,19,23,28]
private noncomputable def box701 : List (Fin 29) := [3,4,9,17,19,23,28]
private noncomputable def box702 : List (Fin 29) := [4,7,13,15,16,20,26]
private noncomputable def box703 : List (Fin 29) := [5,7,11,15,16,19,27]
private noncomputable def box704 : List (Fin 29) := [5,6,11,13,16,20,28]
private noncomputable def box705 : List (Fin 29) := [2,7,13,18,19,20,27]
private noncomputable def box706 : List (Fin 29) := [2,10,11,15,17,20,28]
private noncomputable def box707 : List (Fin 29) := [4,11,13,16,19,20,23]
private noncomputable def box708 : List (Fin 29) := [2,4,11,16,20,23,28]
private noncomputable def box709 : List (Fin 29) := [4,6,11,15,20,23,24]
private noncomputable def box710 : List (Fin 29) := [3,7,11,16,19,23,24]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(1073,box699),(5017,box17),(10237,box698),(261,box700),(1160,box701),(870,box702),(986,box703),(406,box704),(87,box705),(348,box706),(1073,box16),(319,box707),(174,box708),(2668,box490),(145,box709),(406,box710)] [] 6090
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box711 : List (Fin 29) := [0,2,9,15,23,26,27]
private noncomputable def pos106 := box711 :: pos104
private noncomputable def neg106 := box711 :: seedNeg
private noncomputable def mask106 := fullMask 1 box711 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box711 ||| a) eq104
private noncomputable def box712 : List (Fin 29) := [5,7,8,11,13,17,22]
private noncomputable def pos107 := box712 :: pos104
private noncomputable def neg107 := box712 :: neg106
private noncomputable def mask107 := fullMask 1 box712 ||| mask104
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box712 ||| a) eq104
private noncomputable def box713 : List (Fin 29) := [3,4,6,19,23,26,28]
private noncomputable def box714 : List (Fin 29) := [4,6,12,16,19,22,24]
private noncomputable def box715 : List (Fin 29) := [2,4,11,16,18,25,28]
private noncomputable def box716 : List (Fin 29) := [2,6,12,17,19,20,28]
private noncomputable def box717 : List (Fin 29) := [4,6,14,17,18,20,25]
private noncomputable def box718 : List (Fin 29) := [3,6,13,16,19,20,26]
private noncomputable def box719 : List (Fin 29) := [4,6,12,15,16,19,28]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box713),(812,box711),(174,box714),(1015,box17),(1131,box712),(319,box16),(145,box715),(58,box716),(377,box717),(174,box718),(87,box719)] [(116,box4)] 1015
private theorem checked108 : leaf108.checkCount tally 6 376740 mask104 pos104 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos104 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq104 checked108
private noncomputable def box720 : List (Fin 29) := [4,5,7,12,14,20,24]
private noncomputable def pos109 := box720 :: pos107
private noncomputable def neg109 := box720 :: neg106
private noncomputable def mask109 := fullMask 1 box720 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box720 ||| a) eq107
private noncomputable def box721 : List (Fin 29) := [1,8,13,15,18,22,28]
private noncomputable def box722 : List (Fin 29) := [1,10,11,16,18,22,28]
private noncomputable def box723 : List (Fin 29) := [3,8,14,16,17,19,26]
private noncomputable def box724 : List (Fin 29) := [3,8,10,13,18,19,28]
private noncomputable def box725 : List (Fin 29) := [3,6,11,15,17,22,26]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(406,box711),(638,box720),(116,box721),(87,box722),(261,box16),(29,box723),(29,box724),(174,box725),(174,box17)] [(232,box7)] 406
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box726 : List (Fin 29) := [1,3,7,12,18,19,28]
private noncomputable def pos111 := box726 :: pos109
private noncomputable def neg111 := box726 :: neg106
private noncomputable def mask111 := fullMask 1 box726 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box726 ||| a) eq109
private noncomputable def box727 : List (Fin 29) := [2,6,12,15,20,24,25]
private noncomputable def box728 : List (Fin 29) := [2,6,12,14,21,22,26]
private noncomputable def box729 : List (Fin 29) := [5,9,10,14,17,22,24]
private noncomputable def box730 : List (Fin 29) := [5,8,10,14,17,23,24]
private noncomputable def box731 : List (Fin 29) := [6,9,12,14,16,20,24]
private noncomputable def box732 : List (Fin 29) := [5,8,11,13,16,21,25]
private noncomputable def box733 : List (Fin 29) := [5,8,11,15,16,20,25]
private noncomputable def box734 : List (Fin 29) := [4,6,9,13,20,22,26]
private noncomputable def box735 : List (Fin 29) := [5,6,10,15,16,22,26]
private noncomputable def box736 : List (Fin 29) := [4,6,11,16,17,22,25]
private noncomputable def box737 : List (Fin 29) := [2,8,12,13,17,24,26]
private noncomputable def box738 : List (Fin 29) := [2,8,13,17,19,22,24]
private noncomputable def box739 : List (Fin 29) := [2,6,10,14,21,23,26]
private noncomputable def box740 : List (Fin 29) := [6,9,11,15,17,21,23]
private noncomputable def box741 : List (Fin 29) := [6,8,10,15,17,21,24]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(145,box727),(377,box728),(1450,box711),(116,box729),(841,box730),(2987,box726),(29,box731),(1189,box17),(638,box732),(493,box733),(348,box16),(435,box734),(551,box735),(1015,box736),(87,box737),(145,box738),(87,box739),(261,box740),(87,box741)] [(348,box447)] 2639
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box742 : List (Fin 29) := [1,2,4,16,18,23,28]
private noncomputable def pos113 := box742 :: pos111
private noncomputable def neg113 := box742 :: neg106
private noncomputable def mask113 : Nat := unionDigits% 29 1 1 seedMask [0,5,9,11,19,24,28] [0,3,6,15,19,26,28] [1,3,5,11,17,21,28] [1,5,8,12,17,22,25] [5,7,8,11,13,17,22] [4,5,7,12,14,20,24] [1,3,7,12,18,19,28] [1,2,4,16,18,23,28]
private theorem cached113 : fullMask 1 box742 ||| mask111 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box742 ||| a) eq111).trans cached113
private noncomputable def box743 : List (Fin 29) := [5,7,9,12,18,22,26]
private noncomputable def box744 : List (Fin 29) := [6,7,10,13,17,20,26]
private noncomputable def box745 : List (Fin 29) := [3,8,9,15,17,22,26]
private noncomputable def box746 : List (Fin 29) := [5,8,11,12,17,20,26]
private noncomputable def box747 : List (Fin 29) := [5,8,12,14,17,19,25]
private noncomputable def box748 : List (Fin 29) := [5,8,11,14,15,22,25]
private noncomputable def box749 : List (Fin 29) := [6,8,12,13,15,22,25]
private noncomputable def box750 : List (Fin 29) := [6,7,11,13,15,20,27]
private noncomputable def box751 : List (Fin 29) := [5,9,11,12,15,22,26]
private noncomputable def box752 : List (Fin 29) := [6,7,9,13,17,21,26]
private noncomputable def box753 : List (Fin 29) := [5,7,9,13,19,22,25]
private noncomputable def box754 : List (Fin 29) := [5,7,11,14,17,20,25]
private noncomputable def box755 : List (Fin 29) := [6,8,11,13,19,20,24]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(203,box742),(29,box16),(29,box743),(174,box17),(29,box744),(29,box745),(58,box746),(29,box747),(29,box748),(29,box749),(29,box750),(29,box751),(29,box752),(58,box753),(29,box754),(29,box755)] [] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box756 : List (Fin 29) := [1,7,11,12,15,18,25]
private noncomputable def pos115 := box756 :: pos113
private noncomputable def neg115 := box756 :: neg106
private noncomputable def mask115 := fullMask 1 box756 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box756 ||| a) eq113
private noncomputable def box757 : List (Fin 29) := [2,6,9,12,20,23,28]
private noncomputable def box758 : List (Fin 29) := [2,6,8,17,20,23,27]
private noncomputable def box759 : List (Fin 29) := [2,6,8,16,20,22,28]
private noncomputable def box760 : List (Fin 29) := [4,5,9,13,17,22,28]
private noncomputable def box761 : List (Fin 29) := [3,6,14,17,19,20,25]
private noncomputable def box762 : List (Fin 29) := [5,6,9,18,19,20,26]
private noncomputable def box763 : List (Fin 29) := [4,9,10,18,20,21,23]
private noncomputable def box764 : List (Fin 29) := [4,7,9,17,19,23,24]
private noncomputable def box765 : List (Fin 29) := [3,6,9,15,19,22,26]
private noncomputable def box766 : List (Fin 29) := [3,5,9,16,19,23,26]
private noncomputable def box767 : List (Fin 29) := [4,5,8,13,20,22,28]
private noncomputable def box768 : List (Fin 29) := [2,5,12,17,20,22,26]
private noncomputable def box769 : List (Fin 29) := [5,6,12,17,20,22,23]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(58,box757),(377,box758),(551,box759),(1769,box756),(29,box711),(319,box760),(1392,box17),(29,box761),(29,box762),(29,box763),(29,box764),(203,box765),(725,box766),(116,box767),(58,box768),(174,box769)] [] 1421
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box770 : List (Fin 29) := [1,5,8,13,16,19,28]
private noncomputable def pos117 := box770 :: pos115
private noncomputable def neg117 := box770 :: neg106
private noncomputable def mask117 := fullMask 1 box770 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box770 ||| a) eq115
private noncomputable def box771 : List (Fin 29) := [4,7,10,12,19,23,25]
private noncomputable def box772 : List (Fin 29) := [4,7,11,15,18,21,24]
private noncomputable def box773 : List (Fin 29) := [4,7,10,12,17,22,26]
private noncomputable def box774 : List (Fin 29) := [2,9,11,14,17,22,26]
private noncomputable def box775 : List (Fin 29) := [2,6,12,17,20,22,25]
private noncomputable def box776 : List (Fin 29) := [3,6,9,14,18,23,26]
private noncomputable def box777 : List (Fin 29) := [3,6,10,12,20,23,26]
private noncomputable def box778 : List (Fin 29) := [4,6,9,12,17,23,27]
private noncomputable def box779 : List (Fin 29) := [3,6,11,15,18,22,25]
private noncomputable def box780 : List (Fin 29) := [4,6,9,15,19,22,25]
private noncomputable def box781 : List (Fin 29) := [3,6,11,16,17,23,25]
private noncomputable def box782 : List (Fin 29) := [2,7,11,15,19,23,25]
private noncomputable def box783 : List (Fin 29) := [2,6,11,18,19,23,25]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(203,box711),(377,box17),(667,box770),(29,box771),(232,box772),(261,box773),(29,box774),(87,box16),(174,box775),(145,box776),(29,box777),(29,box778),(87,box779),(58,box780),(29,box781),(87,box782),(58,box783)] [(58,box447)] 609
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box784 : List (Fin 29) := [3,4,6,10,17,22,24]
private noncomputable def pos119 := box784 :: pos117
private noncomputable def neg119 := box784 :: neg106
private noncomputable def mask119 := fullMask 1 box784 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box784 ||| a) eq117
private noncomputable def box785 : List (Fin 29) := [1,6,11,15,20,24,27]
private noncomputable def box786 : List (Fin 29) := [1,9,13,15,18,21,28]
private noncomputable def box787 : List (Fin 29) := [1,8,14,16,19,21,27]
private noncomputable def box788 : List (Fin 29) := [1,7,13,16,19,21,28]
private noncomputable def box789 : List (Fin 29) := [5,7,12,13,14,20,28]
private noncomputable def box790 : List (Fin 29) := [1,8,12,14,20,25,26]
private noncomputable def box791 : List (Fin 29) := [1,5,13,14,20,24,28]
private noncomputable def box792 : List (Fin 29) := [1,9,12,14,16,25,28]
private noncomputable def box793 : List (Fin 29) := [5,7,13,14,15,20,26]
private noncomputable def box794 : List (Fin 29) := [1,7,12,15,18,23,28]
private noncomputable def box795 : List (Fin 29) := [1,7,13,15,16,26,28]
private noncomputable def box796 : List (Fin 29) := [1,8,11,14,20,23,27]
private noncomputable def box797 : List (Fin 29) := [1,7,11,15,19,23,28]
private noncomputable def box798 : List (Fin 29) := [1,7,11,14,19,25,27]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(87,box785),(1595,box711),(4031,box784),(232,box786),(1131,box787),(203,box788),(435,box789),(435,box790),(1450,box16),(29,box791),(174,box792),(1450,box585),(609,box793),(377,box794),(87,box795),(29,box796),(58,box797),(203,box798)] [] 3045
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box799 : List (Fin 29) := [1,4,6,12,17,23,28]
private noncomputable def pos121 := box799 :: pos119
private noncomputable def neg121 := box799 :: neg106
private noncomputable def mask121 := fullMask 1 box799 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box799 ||| a) eq119
private noncomputable def box800 : List (Fin 29) := [2,5,12,13,18,24,27]
private noncomputable def box801 : List (Fin 29) := [2,8,12,15,18,20,26]
private noncomputable def box802 : List (Fin 29) := [4,8,9,13,19,20,26]
private noncomputable def box803 : List (Fin 29) := [4,8,9,12,18,20,27]
private noncomputable def box804 : List (Fin 29) := [3,8,11,14,16,19,27]
private noncomputable def box805 : List (Fin 29) := [5,8,11,15,16,19,25]
private noncomputable def box806 : List (Fin 29) := [2,7,12,14,20,22,25]
private noncomputable def box807 : List (Fin 29) := [2,7,9,16,20,22,26]
private noncomputable def box808 : List (Fin 29) := [5,7,11,13,17,19,26]
private noncomputable def box809 : List (Fin 29) := [3,6,10,13,18,22,26]
private noncomputable def box810 : List (Fin 29) := [5,7,10,13,15,22,26]
private noncomputable def box811 : List (Fin 29) := [5,7,11,13,15,21,26]
private noncomputable def box812 : List (Fin 29) := [5,7,9,14,18,21,25]
private noncomputable def box813 : List (Fin 29) := [2,9,13,15,19,21,24]
private noncomputable def box814 : List (Fin 29) := [2,8,11,15,18,22,25]
private noncomputable def box815 : List (Fin 29) := [5,8,9,14,19,21,24]
private noncomputable def box816 : List (Fin 29) := [3,7,9,15,19,22,25]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(58,box800),(116,box801),(58,box802),(87,box803),(1450,box799),(1160,box17),(116,box804),(609,box805),(29,box806),(696,box807),(290,box16),(290,box808),(116,box809),(145,box810),(29,box811),(58,box812),(116,box813),(377,box814),(58,box815),(58,box816)] [(29,box447)] 1421
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box817 : List (Fin 29) := [1,8,11,13,16,19,23]
private noncomputable def pos123 := box817 :: pos121
private noncomputable def neg123 := box817 :: neg106
private noncomputable def mask123 := fullMask 1 box817 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box817 ||| a) eq121
private noncomputable def box818 : List (Fin 29) := [4,6,7,14,20,21,28]
private noncomputable def box819 : List (Fin 29) := [2,7,10,15,18,22,26]
private noncomputable def box820 : List (Fin 29) := [4,5,10,12,17,22,28]
private noncomputable def box821 : List (Fin 29) := [4,6,10,15,17,20,26]
private noncomputable def box822 : List (Fin 29) := [5,6,9,12,18,22,26]
private noncomputable def box823 : List (Fin 29) := [3,5,7,15,17,25,28]
private noncomputable def box824 : List (Fin 29) := [2,5,7,16,18,26,28]
private noncomputable def box825 : List (Fin 29) := [3,5,7,16,20,22,28]
private noncomputable def box826 : List (Fin 29) := [2,5,7,17,20,25,27]
private noncomputable def box827 : List (Fin 29) := [2,4,7,17,21,24,28]
private noncomputable def box828 : List (Fin 29) := [4,6,11,15,18,20,25]
private noncomputable def box829 : List (Fin 29) := [2,4,9,18,20,22,28]
private noncomputable def box830 : List (Fin 29) := [2,4,7,15,21,25,28]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(87,box711),(464,box817),(58,box818),(290,box17),(29,box819),(29,box820),(58,box821),(203,box822),(87,box823),(29,box824),(29,box825),(29,box16),(29,box826),(87,box827),(87,box828),(29,box829),(58,box830)] [] 406
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box831 : List (Fin 29) := [3,6,11,13,16,18,20]
private noncomputable def pos125 := box831 :: pos123
private noncomputable def neg125 := box831 :: neg106
private noncomputable def mask125 := fullMask 1 box831 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box831 ||| a) eq123
private noncomputable def box832 : List (Fin 29) := [4,7,10,14,17,20,25]
private noncomputable def box833 : List (Fin 29) := [5,7,8,12,21,24,25]
private noncomputable def box834 : List (Fin 29) := [1,5,9,16,21,24,28]
private noncomputable def box835 : List (Fin 29) := [1,5,8,18,21,24,28]
private noncomputable def box836 : List (Fin 29) := [1,5,10,15,19,25,28]
private noncomputable def box837 : List (Fin 29) := [1,5,10,17,23,25,26]
private noncomputable def box838 : List (Fin 29) := [2,7,8,10,21,25,28]
private noncomputable def box839 : List (Fin 29) := [1,7,10,12,22,24,28]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(174,box711),(29,box832),(319,box831),(58,box833),(29,box834),(58,box17),(58,box835),(29,box836),(29,box837),(29,box838),(29,box839)] [] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box840 : List (Fin 29) := [3,5,8,12,16,20,24]
private noncomputable def pos127 := box840 :: pos125
private noncomputable def neg127 := box840 :: neg106
private noncomputable def mask127 := fullMask 1 box840 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box840 ||| a) eq125
private noncomputable def box841 : List (Fin 29) := [1,7,12,15,18,22,28]
private noncomputable def box842 : List (Fin 29) := [4,7,11,15,18,21,23]
private noncomputable def box843 : List (Fin 29) := [3,6,11,13,17,19,28]
private noncomputable def box844 : List (Fin 29) := [4,6,10,14,17,19,27]
private noncomputable def box845 : List (Fin 29) := [1,6,15,17,19,22,26]
private noncomputable def box846 : List (Fin 29) := [1,7,11,16,18,22,28]
private noncomputable def box847 : List (Fin 29) := [1,6,11,14,21,22,28]
private noncomputable def box848 : List (Fin 29) := [1,7,9,14,21,23,28]
private noncomputable def box849 : List (Fin 29) := [1,7,12,14,19,23,27]
private noncomputable def box850 : List (Fin 29) := [1,6,10,14,19,24,28]
private noncomputable def box851 : List (Fin 29) := [2,7,10,14,19,23,25]
private noncomputable def box852 : List (Fin 29) := [2,6,10,14,18,23,26]
private noncomputable def box853 : List (Fin 29) := [2,6,10,15,18,22,26]
private noncomputable def box854 : List (Fin 29) := [1,9,11,13,19,22,28]
private noncomputable def box855 : List (Fin 29) := [4,7,11,13,15,21,26]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(377,box711),(986,box840),(116,box16),(58,box841),(29,box842),(174,box843),(29,box844),(87,box845),(348,box846),(58,box847),(29,box848),(87,box849),(319,box17),(29,box850),(174,box851),(87,box852),(174,box853),(116,box854),(87,box855)] [] 812
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box856 : List (Fin 29) := [2,4,8,12,18,22,25]
private noncomputable def pos129 := box856 :: pos127
private noncomputable def neg129 := box856 :: neg106
private noncomputable def mask129 : Nat := unionDigits% 29 1 1 mask113 [1,7,11,12,15,18,25] [1,5,8,13,16,19,28] [3,4,6,10,17,22,24] [1,4,6,12,17,23,28] [1,8,11,13,16,19,23] [3,6,11,13,16,18,20] [3,5,8,12,16,20,24] [2,4,8,12,18,22,25]
private theorem cached129 : fullMask 1 box856 ||| mask127 = mask129 := by decide +kernel
private theorem eq129 : fullUnion 1 pos129 = mask129 := (congrArg (fun a => fullMask 1 box856 ||| a) eq127).trans cached129
private noncomputable def box857 : List (Fin 29) := [6,7,9,13,18,19,26]
private noncomputable def box858 : List (Fin 29) := [5,7,9,10,19,20,28]
private noncomputable def box859 : List (Fin 29) := [1,9,11,16,19,20,28]
private noncomputable def box860 : List (Fin 29) := [5,7,9,14,16,20,26]
private noncomputable def box861 : List (Fin 29) := [1,6,13,15,17,23,28]
private noncomputable def box862 : List (Fin 29) := [1,7,11,16,19,23,26]
private noncomputable def box863 : List (Fin 29) := [5,9,10,16,17,20,23]
private noncomputable def box864 : List (Fin 29) := [5,6,10,13,17,20,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(29,box857),(203,box17),(203,box856),(29,box858),(29,box859),(87,box860),(116,box861),(29,box843),(58,box862),(29,box863),(29,box864)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box865 : List (Fin 29) := [2,5,8,11,17,20,28]
private noncomputable def pos131 := box865 :: pos129
private noncomputable def neg131 := box865 :: neg106
private noncomputable def mask131 := fullMask 1 box865 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box865 ||| a) eq129
private noncomputable def box866 : List (Fin 29) := [4,7,12,14,18,21,23]
private noncomputable def box867 : List (Fin 29) := [4,7,12,13,15,22,25]
private noncomputable def box868 : List (Fin 29) := [4,6,9,15,18,21,25]
private noncomputable def box869 : List (Fin 29) := [4,7,9,14,18,19,26]
private noncomputable def box870 : List (Fin 29) := [1,6,12,16,19,23,26]
private noncomputable def box871 : List (Fin 29) := [1,9,13,16,18,22,25]
private noncomputable def box872 : List (Fin 29) := [5,7,9,13,16,22,25]
private noncomputable def box873 : List (Fin 29) := [4,6,9,13,18,23,25]
private noncomputable def box874 : List (Fin 29) := [1,7,12,15,19,23,26]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(203,box865),(203,box17),(29,box866),(58,box867),(29,box868),(58,box869),(116,box870),(58,box871),(29,box872),(29,box873),(29,box874)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box875 : List (Fin 29) := [1,6,10,16,17,22,25]
private noncomputable def pos133 := box875 :: pos131
private noncomputable def neg133 := box875 :: neg106
private noncomputable def mask133 := fullMask 1 box875 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box875 ||| a) eq131
private noncomputable def box876 : List (Fin 29) := [1,4,12,18,19,22,27]
private noncomputable def box877 : List (Fin 29) := [3,7,9,13,18,20,26]
private noncomputable def box878 : List (Fin 29) := [4,8,12,13,15,19,25]
private noncomputable def box879 : List (Fin 29) := [4,6,8,13,15,21,28]
private noncomputable def box880 : List (Fin 29) := [4,6,11,12,15,19,28]
private noncomputable def box881 : List (Fin 29) := [4,7,12,15,16,20,23]
private noncomputable def box882 : List (Fin 29) := [2,4,8,14,20,23,28]
private noncomputable def box883 : List (Fin 29) := [4,5,8,15,18,20,28]
private noncomputable def box884 : List (Fin 29) := [5,7,9,12,17,19,26]
private noncomputable def box885 : List (Fin 29) := [1,5,12,16,18,21,28]
private noncomputable def box886 : List (Fin 29) := [1,5,7,15,21,24,28]
private noncomputable def box887 : List (Fin 29) := [2,5,9,13,19,22,28]
private noncomputable def box888 : List (Fin 29) := [2,5,7,15,19,23,28]
private noncomputable def box889 : List (Fin 29) := [4,5,11,13,19,20,26]
private noncomputable def box890 : List (Fin 29) := [4,8,11,13,17,19,24]
private noncomputable def box891 : List (Fin 29) := [5,8,11,12,18,20,23]
private noncomputable def box892 : List (Fin 29) := [1,5,12,15,18,22,28]
private noncomputable def box893 : List (Fin 29) := [5,7,11,12,14,20,26]
private noncomputable def box894 : List (Fin 29) := [2,4,7,12,20,26,28]
private noncomputable def box895 : List (Fin 29) := [4,6,12,15,18,20,23]
private noncomputable def box896 : List (Fin 29) := [4,6,12,13,19,20,24]
private noncomputable def box897 : List (Fin 29) := [2,7,12,15,18,21,24]
private noncomputable def box898 : List (Fin 29) := [2,6,12,15,19,21,24]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(7540,box711),(58,box876),(20387,box875),(7598,box877),(58,box16),(16965,box17),(4118,box878),(3393,box879),(261,box880),(1595,box881),(6322,box882),(638,box883),(6032,box884),(2581,box885),(754,box886),(3335,box887),(4524,box888),(145,box889),(5597,box890),(4495,box891),(783,box892),(1276,box893),(1972,box894),(87,box895),(377,box896),(812,box897),(58,box898)] [] 24563
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box899 : List (Fin 29) := [1,5,7,12,22,24,28]
private noncomputable def box900 : List (Fin 29) := [2,4,6,12,20,25,28]
private noncomputable def box901 : List (Fin 29) := [1,5,6,18,20,25,27]
private noncomputable def box902 : List (Fin 29) := [0,6,13,16,20,22,28]
private noncomputable def box903 : List (Fin 29) := [0,6,13,17,21,22,27]
private noncomputable def box904 : List (Fin 29) := [4,8,13,15,16,18,22]
private noncomputable def box905 : List (Fin 29) := [4,9,12,14,16,18,22]
private noncomputable def box906 : List (Fin 29) := [1,3,15,17,21,22,26]
private noncomputable def box907 : List (Fin 29) := [3,6,9,17,19,21,23]
private noncomputable def box908 : List (Fin 29) := [2,6,8,13,19,23,26]
private noncomputable def box909 : List (Fin 29) := [6,7,8,12,17,19,26]
private noncomputable def box910 : List (Fin 29) := [5,6,10,11,15,20,26]
private noncomputable def box911 : List (Fin 29) := [4,5,11,13,17,19,26]
private noncomputable def box912 : List (Fin 29) := [5,7,10,13,16,20,23]
private noncomputable def box913 : List (Fin 29) := [5,7,11,12,15,17,26]
private noncomputable def box914 : List (Fin 29) := [1,7,11,16,17,20,28]
private noncomputable def box915 : List (Fin 29) := [4,8,9,12,16,19,25]
private noncomputable def box916 : List (Fin 29) := [2,4,9,17,20,23,25]
private noncomputable def box917 : List (Fin 29) := [5,7,9,13,15,19,25]
private noncomputable def box918 : List (Fin 29) := [2,6,11,15,18,22,24]
private noncomputable def box919 : List (Fin 29) := [1,3,9,11,22,25,28]
private noncomputable def box920 : List (Fin 29) := [1,2,9,13,22,26,28]
private noncomputable def box921 : List (Fin 29) := [1,5,11,16,18,21,28]
private noncomputable def box922 : List (Fin 29) := [1,5,11,15,18,22,28]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(3248,box899),(1015,box900),(3045,box901),(3045,box902),(580,box903),(4872,box904),(3625,box905),(26825,box17),(1015,box906),(754,box907),(14587,box908),(3480,box909),(58,box910),(261,box911),(1943,box912),(9744,box913),(8178,box914),(7511,box915),(13166,box916),(3857,box917),(377,box918),(1856,box919),(1305,box920),(1276,box921),(10527,box922)] [] 30450
private theorem checked135 : leaf135.checkCount tally 6 376740 mask133 pos133 neg106 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq133 checked135
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg106 := SignCertificate.splitExcludes box875 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg106 := SignCertificate.splitExcludes box865 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg106 := SignCertificate.splitExcludes box856 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg106 := SignCertificate.splitExcludes box840 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg106 := SignCertificate.splitExcludes box831 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg106 := SignCertificate.splitExcludes box817 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg106 := SignCertificate.splitExcludes box799 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg106 := SignCertificate.splitExcludes box784 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg106 := SignCertificate.splitExcludes box770 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg106 := SignCertificate.splitExcludes box756 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg106 := SignCertificate.splitExcludes box742 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg106 := SignCertificate.splitExcludes box726 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg106 := SignCertificate.splitExcludes box720 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.splitExcludes box712 (by decide) ok109 ok108
private noncomputable def box923 : List (Fin 29) := [2,5,7,12,17,20,25]
private noncomputable def pos136 := box923 :: pos106
private noncomputable def neg136 := box923 :: seedNeg
private noncomputable def mask136 := fullMask 1 box923 ||| mask106
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box923 ||| a) eq106
private noncomputable def box924 : List (Fin 29) := [1,6,12,16,19,23,28]
private noncomputable def box925 : List (Fin 29) := [4,8,11,15,16,19,26]
private noncomputable def box926 : List (Fin 29) := [4,6,9,12,16,22,28]
private noncomputable def box927 : List (Fin 29) := [6,8,9,15,16,20,26]
private noncomputable def box928 : List (Fin 29) := [4,9,11,15,19,21,23]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(203,box17),(290,box923),(116,box247),(58,box924),(58,box925),(29,box926),(29,box16),(29,box927),(29,box928)] [] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask106 pos106 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos106 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq106 checked137
private noncomputable def box929 : List (Fin 29) := [4,6,8,12,15,17,22]
private noncomputable def pos138 := box929 :: pos136
private noncomputable def neg138 := box929 :: seedNeg
private noncomputable def mask138 := fullMask 1 box929 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box929 ||| a) eq136
private noncomputable def box930 : List (Fin 29) := [2,5,11,16,20,24,26]
private noncomputable def box931 : List (Fin 29) := [1,5,13,17,19,23,28]
private noncomputable def box932 : List (Fin 29) := [2,7,11,13,21,23,26]
private noncomputable def box933 : List (Fin 29) := [2,7,11,15,19,22,26]
private noncomputable def box934 : List (Fin 29) := [2,7,10,14,19,24,26]
private noncomputable def box935 : List (Fin 29) := [1,5,11,16,20,24,28]
private noncomputable def box936 : List (Fin 29) := [1,5,9,17,20,26,28]
private noncomputable def box937 : List (Fin 29) := [2,7,9,13,18,23,28]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(232,box929),(203,box17),(29,box930),(58,box16),(29,box931),(29,box932),(29,box933),(58,box934),(58,box935),(58,box936),(58,box937)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box938 : List (Fin 29) := [1,7,11,12,17,20,22]
private noncomputable def pos140 := box938 :: pos138
private noncomputable def neg140 := box938 :: seedNeg
private noncomputable def mask140 : Nat := unionDigits% 29 1 1 seedMask [0,5,9,11,19,24,28] [0,3,6,15,19,26,28] [1,3,5,11,17,21,28] [1,5,8,12,17,22,25] [0,2,9,15,23,26,27] [2,5,7,12,17,20,25] [4,6,8,12,15,17,22] [1,7,11,12,17,20,22]
private theorem cached140 : fullMask 1 box938 ||| mask138 = mask140 := by decide +kernel
private theorem eq140 : fullUnion 1 pos140 = mask140 := (congrArg (fun a => fullMask 1 box938 ||| a) eq138).trans cached140
private noncomputable def box939 : List (Fin 29) := [2,6,12,13,16,23,28]
private noncomputable def box940 : List (Fin 29) := [5,8,12,15,16,19,25]
private noncomputable def box941 : List (Fin 29) := [2,5,8,15,18,25,28]
private noncomputable def box942 : List (Fin 29) := [2,4,9,14,19,25,28]
private noncomputable def box943 : List (Fin 29) := [4,6,9,13,18,23,26]
private noncomputable def box944 : List (Fin 29) := [4,5,9,16,18,23,26]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(29,box939),(203,box17),(58,box940),(203,box938),(116,box941),(29,box942),(29,box62),(87,box943),(87,box944)] [] 203
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box945 : List (Fin 29) := [2,6,8,12,16,18,26]
private noncomputable def pos142 := box945 :: pos140
private noncomputable def neg142 := box945 :: seedNeg
private noncomputable def mask142 := fullMask 1 box945 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box945 ||| a) eq140
private noncomputable def box946 : List (Fin 29) := [5,9,10,15,17,19,25]
private noncomputable def box947 : List (Fin 29) := [5,7,11,15,20,21,23]
private noncomputable def box948 : List (Fin 29) := [1,4,11,20,21,23,28]
private noncomputable def box949 : List (Fin 29) := [1,7,9,15,21,23,28]
private noncomputable def box950 : List (Fin 29) := [3,5,9,11,20,23,28]
private noncomputable def box951 : List (Fin 29) := [1,5,11,20,21,23,27]
private noncomputable def box952 : List (Fin 29) := [1,8,9,15,20,23,28]
private noncomputable def box953 : List (Fin 29) := [1,7,9,16,20,23,28]
private noncomputable def box954 : List (Fin 29) := [4,5,9,16,21,23,25]
private noncomputable def box955 : List (Fin 29) := [3,5,9,14,16,23,28]
private noncomputable def box956 : List (Fin 29) := [1,5,12,15,20,23,28]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(1885,box17),(116,box946),(1972,box945),(87,box947),(116,box948),(319,box949),(145,box950),(87,box951),(174,box16),(58,box952),(58,box953),(261,box954),(29,box955),(493,box956)] [(754,box711)] 1218
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box957 : List (Fin 29) := [1,7,11,13,16,17,25]
private noncomputable def pos144 := box957 :: pos142
private noncomputable def neg144 := box957 :: seedNeg
private noncomputable def mask144 := fullMask 1 box957 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box957 ||| a) eq142
private noncomputable def box958 : List (Fin 29) := [3,5,9,18,19,22,26]
private noncomputable def box959 : List (Fin 29) := [2,5,10,16,21,23,26]
private noncomputable def box960 : List (Fin 29) := [5,6,13,15,20,22,23]
private noncomputable def box961 : List (Fin 29) := [2,4,9,15,20,23,28]
private noncomputable def box962 : List (Fin 29) := [2,5,7,17,21,23,28]
private noncomputable def box963 : List (Fin 29) := [2,6,9,15,19,21,28]
private noncomputable def box964 : List (Fin 29) := [2,6,8,13,20,23,28]
private noncomputable def box965 : List (Fin 29) := [4,6,10,15,20,22,24]
private noncomputable def box966 : List (Fin 29) := [4,5,8,12,20,22,28]
private noncomputable def box967 : List (Fin 29) := [4,6,8,15,19,22,26]
private noncomputable def box968 : List (Fin 29) := [2,5,8,16,18,24,28]
private noncomputable def box969 : List (Fin 29) := [4,5,6,18,20,23,28]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(551,box17),(145,box958),(58,box16),(754,box957),(29,box959),(58,box960),(29,box961),(58,box962),(58,box530),(116,box963),(145,box964),(29,box965),(203,box966),(29,box967),(203,box369),(29,box968),(29,box969)] [] 609
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box970 : List (Fin 29) := [1,4,6,12,20,23,26]
private noncomputable def pos146 := box970 :: pos144
private noncomputable def neg146 := box970 :: seedNeg
private noncomputable def mask146 := fullMask 1 box970 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box970 ||| a) eq144
private noncomputable def box971 : List (Fin 29) := [2,6,9,16,17,22,28]
private noncomputable def box972 : List (Fin 29) := [4,8,13,15,16,19,25]
private noncomputable def box973 : List (Fin 29) := [5,8,11,15,17,19,24]
private noncomputable def box974 : List (Fin 29) := [2,5,12,13,18,22,28]
private noncomputable def box975 : List (Fin 29) := [2,8,13,16,18,21,25]
private noncomputable def box976 : List (Fin 29) := [2,5,11,15,17,22,28]
private noncomputable def box977 : List (Fin 29) := [2,8,11,15,17,22,26]
private noncomputable def box978 : List (Fin 29) := [2,7,9,14,15,25,28]
private noncomputable def box979 : List (Fin 29) := [4,7,11,14,16,18,28]
private noncomputable def box980 : List (Fin 29) := [5,7,9,13,16,22,26]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(203,box17),(203,box970),(29,box971),(87,box16),(29,box972),(87,box973),(29,box974),(29,box975),(29,box976),(29,box977),(29,box978),(58,box979),(29,box517),(58,box980)] [(87,box7)] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box981 : List (Fin 29) := [1,5,8,12,17,20,28]
private noncomputable def pos148 := box981 :: pos146
private noncomputable def neg148 := box981 :: seedNeg
private noncomputable def mask148 := fullMask 1 box981 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box981 ||| a) eq146
private noncomputable def box982 : List (Fin 29) := [2,5,12,13,19,23,27]
private noncomputable def box983 : List (Fin 29) := [2,4,9,16,19,23,28]
private noncomputable def box984 : List (Fin 29) := [4,7,11,13,16,22,25]
private noncomputable def box985 : List (Fin 29) := [4,6,9,15,17,23,25]
private noncomputable def box986 : List (Fin 29) := [3,7,11,14,16,23,25]
private noncomputable def box987 : List (Fin 29) := [2,7,9,14,18,23,27]
private noncomputable def box988 : List (Fin 29) := [2,6,9,14,19,23,27]
private noncomputable def box989 : List (Fin 29) := [2,6,10,17,18,23,26]
private noncomputable def box990 : List (Fin 29) := [2,6,11,15,19,22,26]
private noncomputable def box991 : List (Fin 29) := [4,9,11,13,16,19,26]
private noncomputable def box992 : List (Fin 29) := [3,7,11,17,18,19,26]
private noncomputable def box993 : List (Fin 29) := [3,7,12,15,18,19,26]
private noncomputable def box994 : List (Fin 29) := [4,7,9,13,16,22,26]
private noncomputable def box995 : List (Fin 29) := [2,6,11,16,19,24,25]
private noncomputable def box996 : List (Fin 29) := [2,8,10,16,18,23,25]
private noncomputable def box997 : List (Fin 29) := [2,6,12,16,17,23,26]
private noncomputable def box998 : List (Fin 29) := [2,7,13,16,19,23,24]
private noncomputable def box999 : List (Fin 29) := [4,9,13,15,16,19,24]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(319,box982),(10295,box17),(319,box983),(2407,box16),(12064,box981),(3190,box984),(3828,box985),(2320,box986),(1508,box987),(261,box988),(1653,box989),(5829,box990),(522,box991),(203,box992),(435,box993),(116,box809),(3248,box994),(319,box995),(319,box996),(377,box997),(1479,box998),(290,box999)] [] 12383
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box1000 : List (Fin 29) := [4,5,11,12,13,18,23]
private noncomputable def pos150 := box1000 :: pos148
private noncomputable def neg150 := box1000 :: seedNeg
private noncomputable def mask150 := fullMask 1 box1000 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box1000 ||| a) eq148
private noncomputable def box1001 : List (Fin 29) := [1,6,10,16,20,24,27]
private noncomputable def box1002 : List (Fin 29) := [3,8,9,17,19,20,25]
private noncomputable def box1003 : List (Fin 29) := [2,6,8,15,16,25,28]
private noncomputable def box1004 : List (Fin 29) := [2,7,9,15,20,22,26]
private noncomputable def box1005 : List (Fin 29) := [2,7,9,16,19,22,26]
private noncomputable def box1006 : List (Fin 29) := [1,6,16,17,20,22,26]
private noncomputable def box1007 : List (Fin 29) := [1,7,9,14,20,24,28]
private noncomputable def box1008 : List (Fin 29) := [1,8,13,16,17,21,28]
private noncomputable def box1009 : List (Fin 29) := [1,8,9,16,17,25,28]
private noncomputable def box1010 : List (Fin 29) := [6,7,8,14,19,20,26]
private noncomputable def box1011 : List (Fin 29) := [1,6,8,17,19,25,28]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(29,box1001),(580,box17),(29,box1002),(174,box1003),(609,box1000),(58,box16),(232,box1004),(145,box1005),(174,box1006),(29,box1007),(29,box1008),(58,box611),(58,box1009),(58,box1010),(261,box1011)] [] 609
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1012 : List (Fin 29) := [2,4,5,10,13,24,28]
private noncomputable def pos152 := box1012 :: pos150
private noncomputable def neg152 := box1012 :: seedNeg
private noncomputable def mask152 := fullMask 1 box1012 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1012 ||| a) eq150
private noncomputable def box1013 : List (Fin 29) := [1,8,13,15,18,23,26]
private noncomputable def box1014 : List (Fin 29) := [1,8,12,15,20,22,26]
private noncomputable def box1015 : List (Fin 29) := [1,8,12,16,18,23,26]
private noncomputable def box1016 : List (Fin 29) := [1,5,15,17,20,23,26]
private noncomputable def box1017 : List (Fin 29) := [3,6,9,14,17,21,27]
private noncomputable def box1018 : List (Fin 29) := [5,6,8,16,17,21,26]
private noncomputable def box1019 : List (Fin 29) := [6,8,13,15,17,19,22]
private noncomputable def box1020 : List (Fin 29) := [1,8,11,15,17,22,28]
private noncomputable def box1021 : List (Fin 29) := [4,6,8,15,17,22,26]
private noncomputable def box1022 : List (Fin 29) := [3,7,8,15,17,23,26]
private noncomputable def box1023 : List (Fin 29) := [4,7,13,16,17,20,23]
private noncomputable def box1024 : List (Fin 29) := [6,7,11,14,16,22,23]
private noncomputable def box1025 : List (Fin 29) := [1,7,14,15,21,22,26]
private noncomputable def box1026 : List (Fin 29) := [3,8,9,15,16,21,26]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(1044,box17),(2233,box1012),(87,box1013),(493,box1014),(493,box1015),(261,box1016),(1653,box16),(609,box1017),(290,box1018),(580,box623),(58,box1019),(58,box1020),(174,box1021),(551,box1022),(232,box1023),(609,box1024),(261,box1025),(29,box1026)] [(406,box7),(58,box18)] 2233
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1027 : List (Fin 29) := [4,6,7,11,13,20,26]
private noncomputable def pos154 := box1027 :: pos152
private noncomputable def neg154 := box1027 :: seedNeg
private noncomputable def mask154 := fullMask 1 box1027 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1027 ||| a) eq152
private noncomputable def box1028 : List (Fin 29) := [1,9,12,16,19,22,25]
private noncomputable def box1029 : List (Fin 29) := [2,5,9,15,19,21,28]
private noncomputable def box1030 : List (Fin 29) := [2,8,12,15,17,21,25]
private noncomputable def box1031 : List (Fin 29) := [1,4,14,17,18,23,28]
private noncomputable def box1032 : List (Fin 29) := [2,5,12,16,17,23,26]
private noncomputable def box1033 : List (Fin 29) := [2,8,9,15,17,23,26]
private noncomputable def box1034 : List (Fin 29) := [2,8,9,16,18,23,25]
private noncomputable def box1035 : List (Fin 29) := [1,5,15,16,18,23,27]
private noncomputable def box1036 : List (Fin 29) := [5,8,12,16,17,19,22]
private noncomputable def box1037 : List (Fin 29) := [1,5,11,15,18,24,28]
private noncomputable def box1038 : List (Fin 29) := [1,8,12,16,19,23,25]
private noncomputable def box1039 : List (Fin 29) := [1,5,8,16,21,24,28]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(203,box17),(203,box1027),(29,box1028),(58,box16),(58,box1029),(58,box1030),(58,box1031),(29,box1032),(29,box1033),(29,box1034),(29,box1035),(29,box1036),(29,box1037),(29,box1038),(29,box1039)] [(58,box7)] 203
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1040 : List (Fin 29) := [2,6,11,15,16,20,23]
private noncomputable def pos156 := box1040 :: pos154
private noncomputable def neg156 := box1040 :: seedNeg
private noncomputable def mask156 : Nat := unionDigits% 29 1 1 mask140 [2,6,8,12,16,18,26] [1,7,11,13,16,17,25] [1,4,6,12,20,23,26] [1,5,8,12,17,20,28] [4,5,11,12,13,18,23] [2,4,5,10,13,24,28] [4,6,7,11,13,20,26] [2,6,11,15,16,20,23]
private theorem cached156 : fullMask 1 box1040 ||| mask154 = mask156 := by decide +kernel
private theorem eq156 : fullUnion 1 pos156 = mask156 := (congrArg (fun a => fullMask 1 box1040 ||| a) eq154).trans cached156
private noncomputable def box1041 : List (Fin 29) := [1,5,12,14,18,23,28]
private noncomputable def box1042 : List (Fin 29) := [4,6,9,13,17,22,25]
private noncomputable def box1043 : List (Fin 29) := [4,8,10,12,17,19,26]
private noncomputable def box1044 : List (Fin 29) := [2,4,7,13,19,26,28]
private noncomputable def box1045 : List (Fin 29) := [1,5,8,15,19,26,28]
private noncomputable def box1046 : List (Fin 29) := [1,5,8,16,19,25,28]
private noncomputable def box1047 : List (Fin 29) := [5,7,8,13,18,21,25]
private noncomputable def box1048 : List (Fin 29) := [3,7,8,13,18,22,26]
private noncomputable def box1049 : List (Fin 29) := [4,7,9,12,17,21,26]
private noncomputable def box1050 : List (Fin 29) := [1,7,12,17,18,22,26]
private noncomputable def box1051 : List (Fin 29) := [4,5,9,12,18,22,27]
private noncomputable def box1052 : List (Fin 29) := [1,8,9,13,17,25,28]
private noncomputable def box1053 : List (Fin 29) := [1,5,11,13,19,24,28]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(29,box1041),(174,box1040),(174,box17),(58,box1042),(29,box1043),(29,box16),(29,box1044),(29,box1045),(58,box1046),(29,box1047),(29,box1048),(58,box1049),(29,box1050),(29,box1051),(29,box1052),(29,box1053)] [] 203
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1054 : List (Fin 29) := [1,6,8,15,18,23,28]
private noncomputable def pos158 := box1054 :: pos156
private noncomputable def neg158 := box1054 :: seedNeg
private noncomputable def mask158 := fullMask 1 box1054 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1054 ||| a) eq156
private noncomputable def box1055 : List (Fin 29) := [5,8,11,15,16,19,22]
private noncomputable def box1056 : List (Fin 29) := [3,5,8,13,17,22,27]
private noncomputable def box1057 : List (Fin 29) := [4,5,8,14,17,22,26]
private noncomputable def box1058 : List (Fin 29) := [2,4,9,15,19,24,26]
private noncomputable def box1059 : List (Fin 29) := [2,7,12,15,18,20,25]
private noncomputable def box1060 : List (Fin 29) := [2,6,11,13,18,22,26]
private noncomputable def box1061 : List (Fin 29) := [2,6,8,16,20,23,25]
private noncomputable def box1062 : List (Fin 29) := [4,8,12,13,17,19,23]
private noncomputable def box1063 : List (Fin 29) := [1,4,12,17,20,23,26]
private noncomputable def box1064 : List (Fin 29) := [4,7,9,12,17,20,26]
private noncomputable def box1065 : List (Fin 29) := [5,6,9,14,17,20,25]
private noncomputable def box1066 : List (Fin 29) := [2,5,8,12,16,25,28]
private noncomputable def box1067 : List (Fin 29) := [1,6,12,16,20,22,25]
private noncomputable def box1068 : List (Fin 29) := [2,5,6,16,19,23,28]
private noncomputable def box1069 : List (Fin 29) := [2,5,11,15,18,23,25]
private noncomputable def box1070 : List (Fin 29) := [2,4,9,13,19,22,28]
private noncomputable def box1071 : List (Fin 29) := [2,5,9,13,16,23,28]
private noncomputable def box1072 : List (Fin 29) := [2,5,9,12,18,22,28]
private noncomputable def box1073 : List (Fin 29) := [1,7,11,17,19,22,25]
private noncomputable def box1074 : List (Fin 29) := [4,7,11,13,16,19,25]
private noncomputable def box1075 : List (Fin 29) := [2,5,8,13,19,22,28]
private noncomputable def box1076 : List (Fin 29) := [2,5,10,15,18,22,26]
private noncomputable def box1077 : List (Fin 29) := [2,6,8,14,19,23,26]
private noncomputable def box1078 : List (Fin 29) := [1,5,11,17,20,22,26]
private noncomputable def box1079 : List (Fin 29) := [2,6,9,15,19,21,26]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(18096,box1055),(8584,box1056),(928,box1057),(8584,box1058),(125396,box17),(11484,box1059),(22765,box1060),(1798,box1061),(14123,box1062),(2900,box1063),(59566,box1064),(7453,box1065),(13079,box1066),(20329,box1067),(2523,box1068),(70325,box1054),(8323,box1069),(3509,box1070),(33785,box1071),(3915,box1072),(8584,box16),(18560,box1073),(44370,box1074),(6844,box1075),(8584,box1076),(203,box1077),(21866,box1078),(8584,box1079)] [] 133980
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1080 : List (Fin 29) := [1,3,10,13,15,24,27]
private noncomputable def box1081 : List (Fin 29) := [1,3,9,16,21,22,24]
private noncomputable def box1082 : List (Fin 29) := [1,3,9,16,18,21,28]
private noncomputable def box1083 : List (Fin 29) := [2,3,7,8,15,26,28]
private noncomputable def box1084 : List (Fin 29) := [0,5,14,17,18,21,24]
private noncomputable def box1085 : List (Fin 29) := [0,6,7,13,22,23,28]
private noncomputable def box1086 : List (Fin 29) := [0,6,7,16,21,23,27]
private noncomputable def box1087 : List (Fin 29) := [6,8,10,12,13,16,18]
private noncomputable def box1088 : List (Fin 29) := [6,8,9,11,12,16,21]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(8874,box1080),(1943,box1081),(8294,box1082),(1508,box1083),(13978,box1084),(2378,box1085),(3306,box1086),(928,box1087),(9251,box1088)] [] 12180
private theorem checked160 : leaf160.checkCount tally 6 376740 mask158 pos158 seedNeg := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq158 checked160
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.splitExcludes box1054 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box1040 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box1027 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box1012 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box1000 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box981 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box970 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box957 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box945 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box938 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box929 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box923 (by decide) ok138 ok137
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box711 (by decide) ok136 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box698 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos68 seedNeg := SignCertificate.splitExcludes box682 (by decide) ok104 ok103
private theorem ok68 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box447 (by decide) ok102 ok69
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok68 ok1

theorem region25 : SignCertificate.Excludes 28 6 [[2,4,6,8,13,23,26],[1,4,6,9,15,18,28],[2,5,8,12,15,18,25],[1,5,7,15,18,20,23],[0,7,9,14,18,22,27],[1,4,11,15,16,19,22],[4,6,8,9,12,17,20],[0,4,12,14,20,24,26],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,9,12,18,19,20,25],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
