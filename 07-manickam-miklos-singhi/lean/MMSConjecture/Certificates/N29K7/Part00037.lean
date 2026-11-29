import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,3,5,11,21,22,27]
private noncomputable def box1 : List (Fin 29) := [1,4,11,15,16,18,23]
private noncomputable def box2 : List (Fin 29) := [2,5,8,10,14,19,24]
private noncomputable def box3 : List (Fin 29) := [3,6,7,11,12,16,20]
private noncomputable def box4 : List (Fin 29) := [1,5,7,12,17,21,25]
private noncomputable def box5 : List (Fin 29) := [1,4,8,11,14,19,27]
private noncomputable def box6 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box7 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box8 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box9 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box10 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box11 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,8,12,15,17,20,26]
private noncomputable def box16 : List (Fin 29) := [0,6,8,14,20,24,27]
private noncomputable def box17 : List (Fin 29) := [0,9,10,14,15,23,27]
private noncomputable def box18 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16,box17,box18]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [0,3,8,11,20,26,28] [1,4,8,11,14,19,27] [1,5,7,12,17,21,25] [3,6,7,11,12,16,20] [2,5,8,10,14,19,24] [1,4,11,15,16,18,23] [1,3,5,11,21,22,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box19 : List (Fin 29) := [0,6,10,12,16,23,28]
private noncomputable def pos0 := box19 :: seedPos
private noncomputable def neg0 := box19 :: seedNeg
private noncomputable def mask0 := fullMask 1 box19 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [3,4,7,9,11,24,25]
private noncomputable def pos1 := box20 :: seedPos
private noncomputable def neg1 := box20 :: neg0
private noncomputable def mask1 := fullMask 1 box20 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [2,8,12,14,17,21,28]
private noncomputable def box22 : List (Fin 29) := [3,6,11,14,19,22,26]
private noncomputable def box23 : List (Fin 29) := [4,11,12,15,20,22,23]
private noncomputable def box24 : List (Fin 29) := [2,5,14,16,21,22,27]
private noncomputable def box25 : List (Fin 29) := [2,5,13,17,20,21,28]
private noncomputable def box26 : List (Fin 29) := [2,5,16,18,19,22,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(29,box21),(1015,box20),(899,box19),(1160,box15),(29,box22),(116,box23),(522,box24),(116,box25),(348,box26)] [(29,box6)] 1015
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box27 : List (Fin 29) := [2,3,5,11,18,22,28]
private noncomputable def pos3 := box27 :: pos1
private noncomputable def neg3 := box27 :: neg0
private noncomputable def mask3 := fullMask 1 box27 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box27 ||| a) eq1
private noncomputable def box28 : List (Fin 29) := [4,7,10,13,19,24,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(609,box27),(58,box19),(290,box16),(609,box15),(116,box17),(261,box28)] [(203,box6),(58,box7)] 406
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box29 : List (Fin 29) := [2,4,7,10,18,23,25]
private noncomputable def pos5 := box29 :: pos3
private noncomputable def neg5 := box29 :: neg0
private noncomputable def mask5 := fullMask 1 box29 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box29 ||| a) eq3
private noncomputable def box30 : List (Fin 29) := [3,5,11,18,19,21,27]
private noncomputable def box31 : List (Fin 29) := [3,5,9,14,20,22,28]
private noncomputable def box32 : List (Fin 29) := [3,6,11,14,17,22,27]
private noncomputable def box33 : List (Fin 29) := [3,5,13,15,19,21,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(116,box19),(29,box30),(232,box29),(261,box15),(116,box31),(58,box16),(29,box32),(29,box33)] [(29,box6)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box34 : List (Fin 29) := [3,5,7,11,14,19,25]
private noncomputable def pos7 := box34 :: pos5
private noncomputable def neg7 := box34 :: neg0
private noncomputable def mask7 := fullMask 1 box34 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box34 ||| a) eq5
private noncomputable def box35 : List (Fin 29) := [2,8,9,13,20,22,28]
private noncomputable def box36 : List (Fin 29) := [2,4,13,19,21,23,27]
private noncomputable def box37 : List (Fin 29) := [4,8,10,16,19,21,24]
private noncomputable def box38 : List (Fin 29) := [2,4,10,18,22,23,28]
private noncomputable def box39 : List (Fin 29) := [2,4,13,16,21,24,27]
private noncomputable def box40 : List (Fin 29) := [2,9,13,17,21,22,24]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(29,box35),(435,box34),(29,box36),(406,box15),(174,box19),(29,box37),(232,box16),(203,box38),(116,box39),(29,box40)] [] 406
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box41 : List (Fin 29) := [3,4,9,13,16,18,23]
private noncomputable def pos9 := box41 :: pos7
private noncomputable def neg9 := box41 :: neg0
private noncomputable def mask9 := fullMask 1 box41 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box41 ||| a) eq7
private noncomputable def box42 : List (Fin 29) := [2,5,10,12,21,25,28]
private noncomputable def box43 : List (Fin 29) := [2,7,11,15,19,22,26]
private noncomputable def box44 : List (Fin 29) := [1,7,11,18,19,22,28]
private noncomputable def box45 : List (Fin 29) := [1,5,11,14,22,25,28]
private noncomputable def box46 : List (Fin 29) := [2,5,12,18,19,22,27]
private noncomputable def box47 : List (Fin 29) := [1,5,11,17,19,25,28]
private noncomputable def box48 : List (Fin 29) := [2,5,10,19,21,24,26]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(87,box19),(232,box41),(58,box15),(174,box16),(29,box42),(116,box43),(29,box44),(29,box45),(29,box46),(29,box47),(29,box48)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box49 : List (Fin 29) := [2,4,8,14,18,20,25]
private noncomputable def pos11 := box49 :: pos9
private noncomputable def neg11 := box49 :: neg0
private noncomputable def mask11 := fullMask 1 box49 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box49 ||| a) eq9
private noncomputable def box50 : List (Fin 29) := [6,7,11,13,19,22,24]
private noncomputable def box51 : List (Fin 29) := [1,9,11,18,19,22,27]
private noncomputable def box52 : List (Fin 29) := [1,7,10,15,22,24,27]
private noncomputable def box53 : List (Fin 29) := [3,7,10,13,17,22,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(87,box18),(29,box15),(348,box49),(29,box50),(232,box19),(29,box51),(58,box52),(58,box53)] [(29,box7)] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box54 : List (Fin 29) := [1,7,10,13,17,18,21]
private noncomputable def pos13 := box54 :: pos11
private noncomputable def neg13 := box54 :: neg0
private noncomputable def mask13 := fullMask 1 box54 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box54 ||| a) eq11
private noncomputable def box55 : List (Fin 29) := [3,4,12,15,20,24,27]
private noncomputable def box56 : List (Fin 29) := [2,4,9,16,20,25,28]
private noncomputable def box57 : List (Fin 29) := [2,4,9,14,23,25,28]
private noncomputable def box58 : List (Fin 29) := [2,5,8,16,22,25,27]
private noncomputable def box59 : List (Fin 29) := [2,5,12,15,20,25,26]
private noncomputable def box60 : List (Fin 29) := [3,5,9,16,21,24,26]
private noncomputable def box61 : List (Fin 29) := [3,5,9,15,23,24,26]
private noncomputable def box62 : List (Fin 29) := [4,5,9,15,19,25,26]
private noncomputable def box63 : List (Fin 29) := [3,5,8,12,19,26,28]
private noncomputable def box64 : List (Fin 29) := [3,4,8,15,21,25,28]
private noncomputable def box65 : List (Fin 29) := [3,4,9,15,23,25,27]
private noncomputable def box66 : List (Fin 29) := [2,4,12,19,22,25,26]
private noncomputable def box67 : List (Fin 29) := [4,5,11,14,19,23,26]
private noncomputable def box68 : List (Fin 29) := [2,5,9,15,20,25,27]
private noncomputable def box69 : List (Fin 29) := [3,5,11,12,19,25,27]
private noncomputable def box70 : List (Fin 29) := [2,4,11,15,21,26,27]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(2204,box54),(203,box55),(116,box18),(290,box56),(116,box57),(754,box16),(870,box19),(58,box58),(319,box59),(522,box60),(145,box61),(174,box62),(87,box63),(261,box64),(319,box65),(58,box66),(58,box67),(58,box68),(87,box69),(145,box70)] [(116,box10)] 1624
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box71 : List (Fin 29) := [0,4,14,16,21,23,25]
private noncomputable def pos15 := box71 :: pos13
private noncomputable def neg15 := box71 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,9,11,24,25] [2,3,5,11,18,22,28] [2,4,7,10,18,23,25] [3,5,7,11,14,19,25] [3,4,9,13,16,18,23] [2,4,8,14,18,20,25] [1,7,10,13,17,18,21] [0,4,14,16,21,23,25]
private theorem cached15 : fullMask 1 box71 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box71 ||| a) eq13).trans cached15
private noncomputable def box72 : List (Fin 29) := [2,4,5,18,19,22,25]
private noncomputable def pos16 := box72 :: pos13
private noncomputable def neg16 := box72 :: neg15
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,9,11,24,25] [2,3,5,11,18,22,28] [2,4,7,10,18,23,25] [3,5,7,11,14,19,25] [3,4,9,13,16,18,23] [2,4,8,14,18,20,25] [1,7,10,13,17,18,21] [2,4,5,18,19,22,25]
private theorem cached16 : fullMask 1 box72 ||| mask13 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box72 ||| a) eq13).trans cached16
private noncomputable def box73 : List (Fin 29) := [1,7,9,15,19,24,28]
private noncomputable def box74 : List (Fin 29) := [3,8,13,14,17,20,26]
private noncomputable def box75 : List (Fin 29) := [7,8,11,13,17,21,24]
private noncomputable def box76 : List (Fin 29) := [3,6,9,15,17,21,28]
private noncomputable def box77 : List (Fin 29) := [3,7,9,14,16,23,27]
private noncomputable def box78 : List (Fin 29) := [3,7,9,14,19,21,27]
private noncomputable def box79 : List (Fin 29) := [3,8,11,13,16,21,27]
private noncomputable def box80 : List (Fin 29) := [3,7,11,13,17,21,27]
private noncomputable def box81 : List (Fin 29) := [3,7,8,14,21,24,26]
private noncomputable def box82 : List (Fin 29) := [3,9,11,13,17,21,26]
private noncomputable def box83 : List (Fin 29) := [3,7,11,13,20,21,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(1218,box72),(116,box73),(29,box74),(493,box15),(290,box16),(522,box17),(1015,box19),(174,box75),(87,box76),(145,box77),(58,box78),(58,box79),(145,box80),(174,box81),(290,box82),(232,box83)] [] 1218
private theorem checked17 : leaf17.checkCount tally 6 376740 mask13 pos13 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos13 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq13 checked17
private noncomputable def box84 : List (Fin 29) := [2,6,8,11,15,19,26]
private noncomputable def pos18 := box84 :: pos16
private noncomputable def neg18 := box84 :: neg15
private noncomputable def mask18 := fullMask 1 box84 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box84 ||| a) eq16
private noncomputable def box85 : List (Fin 29) := [1,5,10,19,22,24,27]
private noncomputable def box86 : List (Fin 29) := [3,5,10,13,18,24,27]
private noncomputable def box87 : List (Fin 29) := [5,8,10,13,18,22,24]
private noncomputable def box88 : List (Fin 29) := [1,5,13,18,20,22,28]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(203,box71),(348,box84),(29,box85),(58,box86),(87,box19),(29,box87),(87,box88)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box89 : List (Fin 29) := [2,4,9,11,13,18,28]
private noncomputable def pos20 := box89 :: pos18
private noncomputable def neg20 := box89 :: neg15
private noncomputable def mask20 := fullMask 1 box89 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box89 ||| a) eq18
private noncomputable def box90 : List (Fin 29) := [5,7,10,12,19,22,25]
private noncomputable def box91 : List (Fin 29) := [3,6,12,17,20,22,24]
private noncomputable def box92 : List (Fin 29) := [3,7,11,12,18,23,26]
private noncomputable def box93 : List (Fin 29) := [1,7,10,16,19,24,27]
private noncomputable def box94 : List (Fin 29) := [1,7,12,16,20,22,27]
private noncomputable def box95 : List (Fin 29) := [3,7,10,13,19,22,26]
private noncomputable def box96 : List (Fin 29) := [3,6,10,17,19,21,26]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(232,box89),(174,box71),(58,box15),(145,box16),(29,box90),(29,box91),(29,box92),(29,box93),(29,box94),(87,box95),(29,box96)] [(29,box7)] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box97 : List (Fin 29) := [2,4,10,13,17,21,24]
private noncomputable def pos22 := box97 :: pos20
private noncomputable def neg22 := box97 :: neg15
private noncomputable def mask22 := fullMask 1 box97 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box97 ||| a) eq20
private noncomputable def box98 : List (Fin 29) := [3,6,9,15,19,20,28]
private noncomputable def box99 : List (Fin 29) := [4,5,9,15,19,23,26]
private noncomputable def box100 : List (Fin 29) := [1,5,9,15,19,26,28]
private noncomputable def box101 : List (Fin 29) := [3,7,9,12,19,22,27]
private noncomputable def box102 : List (Fin 29) := [3,5,9,16,19,22,27]
private noncomputable def box103 : List (Fin 29) := [3,7,8,15,19,22,27]
private noncomputable def box104 : List (Fin 29) := [1,6,9,15,22,23,28]
private noncomputable def box105 : List (Fin 29) := [3,6,9,16,18,23,26]
private noncomputable def box106 : List (Fin 29) := [4,7,9,15,16,22,26]
private noncomputable def box107 : List (Fin 29) := [1,7,11,17,20,22,27]
private noncomputable def box108 : List (Fin 29) := [1,6,9,18,19,26,27]
private noncomputable def box109 : List (Fin 29) := [1,7,12,18,19,23,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(145,box98),(3509,box97),(1479,box16),(1363,box19),(696,box15),(29,box99),(667,box100),(29,box101),(435,box102),(435,box103),(261,box104),(435,box105),(203,box106),(116,box107),(58,box108),(348,box109)] [(116,box9)] 2436
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box110 : List (Fin 29) := [1,4,8,13,18,20,27]
private noncomputable def pos24 := box110 :: pos22
private noncomputable def neg24 := box110 :: neg15
private noncomputable def mask24 := fullMask 1 box110 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box110 ||| a) eq22
private noncomputable def box111 : List (Fin 29) := [2,6,7,15,19,25,28]
private noncomputable def box112 : List (Fin 29) := [2,7,11,16,17,23,26]
private noncomputable def box113 : List (Fin 29) := [5,7,9,11,17,24,26]
private noncomputable def box114 : List (Fin 29) := [3,5,11,15,21,24,25]
private noncomputable def box115 : List (Fin 29) := [3,7,9,16,19,23,25]
private noncomputable def box116 : List (Fin 29) := [3,7,12,15,19,22,24]
private noncomputable def box117 : List (Fin 29) := [3,7,10,14,17,22,26]
private noncomputable def box118 : List (Fin 29) := [3,7,11,12,19,22,26]
private noncomputable def box119 : List (Fin 29) := [3,6,9,14,19,23,26]
private noncomputable def box120 : List (Fin 29) := [2,6,12,15,19,22,26]
private noncomputable def box121 : List (Fin 29) := [2,9,11,15,19,22,25]
private noncomputable def box122 : List (Fin 29) := [2,6,9,14,22,25,26]
private noncomputable def box123 : List (Fin 29) := [2,6,11,15,21,22,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(29,box111),(1102,box110),(261,box71),(58,box15),(145,box112),(116,box113),(232,box114),(58,box115),(580,box19),(174,box116),(261,box117),(29,box118),(58,box119),(58,box120),(203,box121),(29,box122),(58,box123)] [(87,box7)] 812
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box124 : List (Fin 29) := [2,5,7,10,11,24,27]
private noncomputable def pos26 := box124 :: pos24
private noncomputable def neg26 := box124 :: neg15
private noncomputable def mask26 := fullMask 1 box124 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box124 ||| a) eq24
private noncomputable def box125 : List (Fin 29) := [3,6,8,16,18,21,28]
private noncomputable def box126 : List (Fin 29) := [4,8,13,16,19,21,22]
private noncomputable def box127 : List (Fin 29) := [3,5,13,17,19,22,25]
private noncomputable def box128 : List (Fin 29) := [1,8,13,14,19,21,28]
private noncomputable def box129 : List (Fin 29) := [3,6,9,13,17,22,28]
private noncomputable def box130 : List (Fin 29) := [3,6,13,14,18,19,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(58,box125),(203,box124),(174,box71),(203,box15),(29,box126),(29,box127),(29,box128),(87,box129),(29,box130)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box131 : List (Fin 29) := [3,5,6,9,13,21,28]
private noncomputable def pos28 := box131 :: pos26
private noncomputable def neg28 := box131 :: neg15
private noncomputable def mask28 := fullMask 1 box131 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box131 ||| a) eq26
private noncomputable def box132 : List (Fin 29) := [2,7,11,15,19,23,25]
private noncomputable def box133 : List (Fin 29) := [2,4,11,18,19,24,27]
private noncomputable def box134 : List (Fin 29) := [2,7,10,14,18,22,27]
private noncomputable def box135 : List (Fin 29) := [1,7,10,18,21,22,27]
private noncomputable def box136 : List (Fin 29) := [4,9,11,14,18,19,24]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(116,box71),(29,box16),(29,box17),(203,box131),(29,box19),(203,box15),(87,box132),(87,box133),(29,box134),(29,box135),(29,box136)] [(29,box7)] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box137 : List (Fin 29) := [5,7,9,11,13,15,22]
private noncomputable def pos30 := box137 :: pos28
private noncomputable def neg30 := box137 :: neg15
private noncomputable def mask30 := fullMask 1 box137 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box137 ||| a) eq28
private noncomputable def box138 : List (Fin 29) := [2,4,11,17,19,24,27]
private noncomputable def box139 : List (Fin 29) := [2,3,10,16,21,25,28]
private noncomputable def box140 : List (Fin 29) := [2,3,10,18,19,26,28]
private noncomputable def box141 : List (Fin 29) := [3,6,10,12,19,23,26]
private noncomputable def box142 : List (Fin 29) := [1,3,12,16,21,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(145,box71),(145,box16),(203,box137),(58,box15),(29,box19),(58,box138),(29,box139),(116,box140),(29,box141),(29,box142)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box143 : List (Fin 29) := [1,6,8,11,18,22,25]
private noncomputable def pos32 := box143 :: pos30
private noncomputable def neg32 := box143 :: neg15
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [2,6,8,11,15,19,26] [2,4,9,11,13,18,28] [2,4,10,13,17,21,24] [1,4,8,13,18,20,27] [2,5,7,10,11,24,27] [3,5,6,9,13,21,28] [5,7,9,11,13,15,22] [1,6,8,11,18,22,25]
private theorem cached32 : fullMask 1 box143 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box143 ||| a) eq30).trans cached32
private noncomputable def box144 : List (Fin 29) := [2,4,13,17,19,24,26]
private noncomputable def box145 : List (Fin 29) := [2,4,13,16,17,23,28]
private noncomputable def box146 : List (Fin 29) := [3,4,10,15,19,22,28]
private noncomputable def box147 : List (Fin 29) := [3,5,12,13,17,21,28]
private noncomputable def box148 : List (Fin 29) := [2,5,9,13,21,24,27]
private noncomputable def box149 : List (Fin 29) := [2,5,7,15,20,24,28]
private noncomputable def box150 : List (Fin 29) := [2,3,10,16,21,24,28]
private noncomputable def box151 : List (Fin 29) := [2,4,10,16,20,24,27]
private noncomputable def box152 : List (Fin 29) := [3,7,11,13,16,20,27]
private noncomputable def box153 : List (Fin 29) := [3,7,9,14,16,20,28]
private noncomputable def box154 : List (Fin 29) := [4,7,10,12,15,21,27]
private noncomputable def box155 : List (Fin 29) := [3,5,7,13,19,24,28]
private noncomputable def box156 : List (Fin 29) := [3,5,10,13,19,24,26]
private noncomputable def box157 : List (Fin 29) := [3,5,10,13,17,24,27]
private noncomputable def box158 : List (Fin 29) := [2,7,10,14,19,21,27]
private noncomputable def box159 : List (Fin 29) := [2,5,9,14,19,24,27]
private noncomputable def box160 : List (Fin 29) := [3,5,9,14,19,21,28]
private noncomputable def box161 : List (Fin 29) := [3,10,13,15,17,20,23]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(406,box144),(377,box145),(406,box146),(3103,box143),(1276,box15),(174,box147),(290,box148),(464,box149),(1189,box71),(29,box150),(203,box151),(493,box152),(174,box153),(464,box154),(377,box155),(116,box156),(377,box157),(435,box158),(783,box159),(464,box160),(580,box19),(435,box161)] [] 3045
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box162 : List (Fin 29) := [1,4,6,10,22,24,27]
private noncomputable def pos34 := box162 :: pos32
private noncomputable def neg34 := box162 :: neg15
private noncomputable def mask34 := fullMask 1 box162 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box162 ||| a) eq32
private noncomputable def box163 : List (Fin 29) := [2,4,14,16,20,23,26]
private noncomputable def box164 : List (Fin 29) := [3,6,11,15,18,21,25]
private noncomputable def box165 : List (Fin 29) := [3,7,12,13,18,21,25]
private noncomputable def box166 : List (Fin 29) := [2,7,13,16,20,21,24]
private noncomputable def box167 : List (Fin 29) := [2,7,11,17,19,21,25]
private noncomputable def box168 : List (Fin 29) := [3,7,13,16,18,19,25]
private noncomputable def box169 : List (Fin 29) := [2,5,13,14,18,21,28]
private noncomputable def box170 : List (Fin 29) := [2,5,9,14,18,23,28]
private noncomputable def box171 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box172 : List (Fin 29) := [3,9,11,14,16,20,25]
private noncomputable def box173 : List (Fin 29) := [3,5,11,14,19,22,26]
private noncomputable def box174 : List (Fin 29) := [5,7,11,13,16,19,26]
private noncomputable def box175 : List (Fin 29) := [5,8,9,13,16,21,25]
private noncomputable def box176 : List (Fin 29) := [5,7,11,14,16,19,25]
private noncomputable def box177 : List (Fin 29) := [3,8,11,15,16,19,26]
private noncomputable def box178 : List (Fin 29) := [3,8,13,15,17,21,23]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(261,box163),(5626,box162),(4785,box15),(1363,box19),(377,box164),(580,box165),(261,box166),(1537,box167),(1276,box168),(406,box169),(2233,box170),(1189,box171),(696,box160),(1421,box172),(522,box173),(145,box174),(348,box175),(348,box176),(174,box177),(580,box178),(261,box152)] [] 5887
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box179 : List (Fin 29) := [1,3,8,17,21,24,25]
private noncomputable def pos36 := box179 :: pos34
private noncomputable def neg36 := box179 :: neg15
private noncomputable def mask36 := fullMask 1 box179 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box179 ||| a) eq34
private noncomputable def box180 : List (Fin 29) := [1,5,9,16,19,23,28]
private noncomputable def box181 : List (Fin 29) := [3,5,11,13,17,22,27]
private noncomputable def box182 : List (Fin 29) := [2,5,12,14,18,22,27]
private noncomputable def box183 : List (Fin 29) := [4,7,11,13,16,20,25]
private noncomputable def box184 : List (Fin 29) := [4,6,12,13,18,20,25]
private noncomputable def box185 : List (Fin 29) := [4,7,11,12,18,19,26]
private noncomputable def box186 : List (Fin 29) := [2,6,11,15,19,20,27]
private noncomputable def box187 : List (Fin 29) := [5,11,12,14,16,19,22]
private noncomputable def box188 : List (Fin 29) := [5,7,9,15,16,19,26]
private noncomputable def box189 : List (Fin 29) := [5,7,11,15,18,21,22]
private noncomputable def box190 : List (Fin 29) := [4,5,11,15,18,20,26]
private noncomputable def box191 : List (Fin 29) := [2,7,9,13,19,22,27]
private noncomputable def box192 : List (Fin 29) := [2,7,11,13,18,22,26]
private noncomputable def box193 : List (Fin 29) := [4,7,10,14,16,19,26]
private noncomputable def box194 : List (Fin 29) := [2,5,9,14,19,22,28]
private noncomputable def box195 : List (Fin 29) := [4,7,13,14,17,20,23]
private noncomputable def box196 : List (Fin 29) := [3,5,11,14,19,21,26]
private noncomputable def box197 : List (Fin 29) := [4,6,11,13,15,20,27]
private noncomputable def box198 : List (Fin 29) := [5,7,11,13,19,20,23]
private noncomputable def box199 : List (Fin 29) := [4,7,11,13,14,20,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(551,box180),(1972,box17),(551,box16),(8613,box19),(12238,box179),(145,box181),(2233,box182),(464,box183),(87,box184),(493,box185),(319,box186),(29,box187),(928,box188),(145,box189),(4553,box190),(1653,box15),(4060,box191),(2552,box192),(2204,box193),(3625,box194),(1479,box195),(406,box196),(3219,box197),(174,box198),(290,box199)] [] 12789
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box200 : List (Fin 29) := [1,4,10,18,19,21,26]
private noncomputable def pos38 := box200 :: pos36
private noncomputable def neg38 := box200 :: neg15
private noncomputable def mask38 := fullMask 1 box200 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box200 ||| a) eq36
private noncomputable def box201 : List (Fin 29) := [1,5,9,13,21,24,28]
private noncomputable def box202 : List (Fin 29) := [3,8,9,15,17,22,24]
private noncomputable def box203 : List (Fin 29) := [4,8,9,13,15,22,25]
private noncomputable def box204 : List (Fin 29) := [4,6,11,13,15,22,25]
private noncomputable def box205 : List (Fin 29) := [2,5,9,15,17,24,27]
private noncomputable def box206 : List (Fin 29) := [3,7,9,14,17,22,25]
private noncomputable def box207 : List (Fin 29) := [2,5,9,12,16,25,28]
private noncomputable def box208 : List (Fin 29) := [1,5,12,15,20,22,27]
private noncomputable def box209 : List (Fin 29) := [3,5,9,13,16,24,27]
private noncomputable def box210 : List (Fin 29) := [3,8,13,14,15,21,24]
private noncomputable def box211 : List (Fin 29) := [3,8,11,14,16,20,24]
private noncomputable def box212 : List (Fin 29) := [2,5,11,13,19,22,27]
private noncomputable def box213 : List (Fin 29) := [2,8,11,13,17,23,25]
private noncomputable def box214 : List (Fin 29) := [2,8,12,13,18,21,25]
private noncomputable def box215 : List (Fin 29) := [3,7,8,13,16,23,27]
private noncomputable def box216 : List (Fin 29) := [2,5,8,14,18,23,28]
private noncomputable def box217 : List (Fin 29) := [3,5,8,15,17,23,27]
private noncomputable def box218 : List (Fin 29) := [3,7,11,13,17,22,24]
private noncomputable def box219 : List (Fin 29) := [3,7,11,13,15,23,25]
private noncomputable def box220 : List (Fin 29) := [3,7,13,15,16,20,24]
private noncomputable def box221 : List (Fin 29) := [2,5,7,15,20,23,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(203,box201),(4292,box19),(6786,box200),(116,box202),(638,box203),(493,box204),(1653,box205),(3509,box206),(1624,box207),(290,box208),(174,box209),(377,box210),(319,box211),(3132,box16),(1943,box212),(348,box213),(551,box214),(1131,box15),(493,box215),(580,box216),(232,box217),(928,box218),(754,box219),(1015,box220),(1218,box221)] [] 7917
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box222 : List (Fin 29) := [1,9,11,13,18,21,24]
private noncomputable def pos40 := box222 :: pos38
private noncomputable def neg40 := box222 :: neg15
private noncomputable def mask40 := fullMask 1 box222 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box222 ||| a) eq38
private noncomputable def box223 : List (Fin 29) := [2,5,7,13,20,23,28]
private noncomputable def box224 : List (Fin 29) := [2,6,11,13,18,22,26]
private noncomputable def box225 : List (Fin 29) := [3,5,8,13,19,22,27]
private noncomputable def box226 : List (Fin 29) := [2,4,8,15,18,24,28]
private noncomputable def box227 : List (Fin 29) := [1,5,7,15,19,25,28]
private noncomputable def box228 : List (Fin 29) := [4,6,9,14,17,20,25]
private noncomputable def box229 : List (Fin 29) := [2,5,9,16,19,23,26]
private noncomputable def box230 : List (Fin 29) := [3,7,10,11,17,20,27]
private noncomputable def box231 : List (Fin 29) := [3,6,10,12,16,22,26]
private noncomputable def box232 : List (Fin 29) := [3,6,9,12,17,22,26]
private noncomputable def box233 : List (Fin 29) := [3,5,10,12,17,24,26]
private noncomputable def box234 : List (Fin 29) := [3,5,10,14,17,22,26]
private noncomputable def box235 : List (Fin 29) := [2,7,10,15,19,20,26]
private noncomputable def box236 : List (Fin 29) := [2,4,7,14,19,25,28]
private noncomputable def box237 : List (Fin 29) := [2,6,9,13,18,22,27]
private noncomputable def box238 : List (Fin 29) := [2,7,10,14,17,20,27]
private noncomputable def box239 : List (Fin 29) := [4,7,11,14,16,19,23]
private noncomputable def box240 : List (Fin 29) := [2,6,11,15,18,22,25]
private noncomputable def box241 : List (Fin 29) := [2,5,8,14,20,23,27]
private noncomputable def box242 : List (Fin 29) := [1,4,12,17,19,24,27]
private noncomputable def box243 : List (Fin 29) := [2,6,11,12,17,22,27]
private noncomputable def box244 : List (Fin 29) := [4,5,10,12,17,22,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(116,box223),(3132,box19),(6061,box71),(2378,box15),(1218,box224),(3480,box225),(3538,box226),(5017,box227),(667,box228),(1218,box16),(870,box229),(7395,box222),(3335,box230),(2291,box231),(3277,box232),(261,box233),(145,box234),(1624,box235),(986,box236),(580,box237),(1276,box238),(435,box239),(58,box240),(2175,box241),(377,box242),(348,box243),(725,box244)] [] 12789
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box245 : List (Fin 29) := [1,6,14,16,17,21,26]
private noncomputable def box246 : List (Fin 29) := [1,6,14,15,18,22,25]
private noncomputable def box247 : List (Fin 29) := [1,6,13,16,19,21,25]
private noncomputable def box248 : List (Fin 29) := [1,9,12,13,17,20,27]
private noncomputable def box249 : List (Fin 29) := [1,4,5,15,20,27,28]
private noncomputable def box250 : List (Fin 29) := [0,9,11,15,16,24,27]
private noncomputable def box251 : List (Fin 29) := [0,9,10,13,16,24,28]
private noncomputable def box252 : List (Fin 29) := [4,8,9,11,17,20,23]
private noncomputable def box253 : List (Fin 29) := [4,10,11,14,17,18,20]
private noncomputable def box254 : List (Fin 29) := [4,7,10,11,15,20,24]
private noncomputable def box255 : List (Fin 29) := [2,3,8,15,19,23,28]
private noncomputable def box256 : List (Fin 29) := [2,3,11,15,19,23,27]
private noncomputable def box257 : List (Fin 29) := [0,4,13,17,21,25,26]
private noncomputable def box258 : List (Fin 29) := [2,5,7,13,21,24,26]
private noncomputable def box259 : List (Fin 29) := [0,2,13,18,22,26,27]
private noncomputable def box260 : List (Fin 29) := [3,5,7,13,17,24,26]
private noncomputable def box261 : List (Fin 29) := [3,8,9,12,17,19,25]
private noncomputable def box262 : List (Fin 29) := [4,8,9,13,17,19,22]
private noncomputable def box263 : List (Fin 29) := [3,7,9,14,19,21,22]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(58,box245),(435,box246),(29,box247),(87,box248),(406,box249),(203,box250),(435,box19),(87,box251),(406,box252),(58,box253),(58,box254),(87,box255),(87,box256),(58,box257),(609,box258),(232,box259),(58,box260),(493,box261),(29,box262),(290,box263)] [] 1015
private theorem checked42 : leaf42.checkCount tally 6 376740 mask40 pos40 neg15 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq40 checked42
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg15 := SignCertificate.splitExcludes box222 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg15 := SignCertificate.splitExcludes box200 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg15 := SignCertificate.splitExcludes box179 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg15 := SignCertificate.splitExcludes box162 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg15 := SignCertificate.splitExcludes box143 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg15 := SignCertificate.splitExcludes box137 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg15 := SignCertificate.splitExcludes box131 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg15 := SignCertificate.splitExcludes box124 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg15 := SignCertificate.splitExcludes box110 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg15 := SignCertificate.splitExcludes box97 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg15 := SignCertificate.splitExcludes box89 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg15 := SignCertificate.splitExcludes box84 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.splitExcludes box72 (by decide) ok18 ok17
private noncomputable def box264 : List (Fin 29) := [1,3,6,9,16,25,28]
private noncomputable def pos43 := box264 :: pos15
private noncomputable def neg43 := box264 :: neg0
private noncomputable def mask43 := fullMask 1 box264 ||| mask15
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box264 ||| a) eq15
private noncomputable def box265 : List (Fin 29) := [2,6,10,13,18,24,27]
private noncomputable def box266 : List (Fin 29) := [2,5,12,19,20,21,27]
private noncomputable def box267 : List (Fin 29) := [4,7,11,17,19,22,23]
private noncomputable def box268 : List (Fin 29) := [5,7,11,16,19,21,23]
private noncomputable def box269 : List (Fin 29) := [5,7,11,14,21,22,23]
private noncomputable def box270 : List (Fin 29) := [4,7,11,14,18,22,24]
private noncomputable def box271 : List (Fin 29) := [4,8,11,13,18,22,24]
private noncomputable def box272 : List (Fin 29) := [4,9,11,14,20,21,23]
private noncomputable def box273 : List (Fin 29) := [2,5,10,14,22,23,27]
private noncomputable def box274 : List (Fin 29) := [2,5,12,14,19,23,27]
private noncomputable def box275 : List (Fin 29) := [2,5,11,14,20,23,27]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(203,box265),(609,box266),(2030,box264),(58,box16),(348,box17),(1247,box15),(377,box18),(87,box267),(203,box268),(29,box269),(638,box270),(725,box271),(174,box272),(145,box273),(87,box274),(174,box275)] [(406,box6)] 1624
private theorem checked44 : leaf44.checkCount tally 6 376740 mask15 pos15 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos15 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq15 checked44
private noncomputable def box276 : List (Fin 29) := [1,3,9,15,19,21,26]
private noncomputable def pos45 := box276 :: pos43
private noncomputable def neg45 := box276 :: neg0
private noncomputable def mask45 := fullMask 1 box276 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box276 ||| a) eq43
private noncomputable def box277 : List (Fin 29) := [5,7,12,14,18,22,23]
private noncomputable def box278 : List (Fin 29) := [5,7,11,15,18,22,23]
private noncomputable def box279 : List (Fin 29) := [4,7,10,13,18,22,25]
private noncomputable def box280 : List (Fin 29) := [4,7,11,14,18,20,25]
private noncomputable def box281 : List (Fin 29) := [4,5,8,14,17,23,28]
private noncomputable def box282 : List (Fin 29) := [2,7,8,13,18,24,28]
private noncomputable def box283 : List (Fin 29) := [2,5,11,13,18,23,28]
private noncomputable def box284 : List (Fin 29) := [2,5,10,14,17,24,28]
private noncomputable def box285 : List (Fin 29) := [4,8,11,12,17,22,25]
private noncomputable def box286 : List (Fin 29) := [5,8,10,13,17,20,25]
private noncomputable def box287 : List (Fin 29) := [2,5,12,15,18,23,27]
private noncomputable def box288 : List (Fin 29) := [4,7,12,13,16,22,25]
private noncomputable def box289 : List (Fin 29) := [2,5,7,14,22,25,28]
private noncomputable def box290 : List (Fin 29) := [2,5,11,16,17,24,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(58,box277),(493,box278),(4959,box276),(2407,box16),(1943,box19),(841,box279),(580,box280),(87,box281),(609,box282),(1566,box283),(116,box284),(580,box285),(667,box286),(116,box287),(1566,box288),(29,box289),(1131,box290)] [(87,box6)] 4263
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box291 : List (Fin 29) := [2,7,9,12,15,19,22]
private noncomputable def pos47 := box291 :: pos45
private noncomputable def neg47 := box291 :: neg0
private noncomputable def mask47 := fullMask 1 box291 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box291 ||| a) eq45
private noncomputable def box292 : List (Fin 29) := [3,5,9,13,18,24,27]
private noncomputable def box293 : List (Fin 29) := [1,4,10,17,21,25,28]
private noncomputable def box294 : List (Fin 29) := [4,5,11,15,16,25,26]
private noncomputable def box295 : List (Fin 29) := [3,5,11,17,18,22,26]
private noncomputable def box296 : List (Fin 29) := [3,4,10,16,18,26,27]
private noncomputable def box297 : List (Fin 29) := [3,5,13,14,17,24,26]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(29,box292),(261,box291),(58,box18),(145,box16),(58,box19),(145,box293),(29,box294),(58,box295),(29,box296),(29,box297)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box298 : List (Fin 29) := [1,6,9,11,15,21,25]
private noncomputable def pos49 := box298 :: pos47
private noncomputable def neg49 := box298 :: neg0
private noncomputable def mask49 := fullMask 1 box298 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box298 ||| a) eq47
private noncomputable def box299 : List (Fin 29) := [2,5,12,16,19,23,26]
private noncomputable def box300 : List (Fin 29) := [2,5,12,13,16,24,28]
private noncomputable def box301 : List (Fin 29) := [2,4,9,16,19,24,28]
private noncomputable def box302 : List (Fin 29) := [3,4,8,16,19,24,28]
private noncomputable def box303 : List (Fin 29) := [4,5,11,18,20,23,24]
private noncomputable def box304 : List (Fin 29) := [4,7,12,14,16,23,24]
private noncomputable def box305 : List (Fin 29) := [4,7,13,14,18,20,24]
private noncomputable def box306 : List (Fin 29) := [3,5,10,14,18,22,27]
private noncomputable def box307 : List (Fin 29) := [2,4,11,18,20,23,27]
private noncomputable def box308 : List (Fin 29) := [3,4,12,14,19,22,28]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(667,box299),(174,box300),(2320,box298),(493,box19),(145,box18),(522,box15),(667,box16),(87,box301),(638,box302),(87,box303),(29,box304),(145,box305),(754,box306),(406,box307),(435,box308)] [] 1827
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box309 : List (Fin 29) := [1,3,11,15,18,21,26]
private noncomputable def pos51 := box309 :: pos49
private noncomputable def neg51 := box309 :: neg0
private noncomputable def mask51 := fullMask 1 box309 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box309 ||| a) eq49
private noncomputable def box310 : List (Fin 29) := [5,7,9,13,17,22,25]
private noncomputable def box311 : List (Fin 29) := [4,7,11,13,19,20,25]
private noncomputable def box312 : List (Fin 29) := [2,5,10,14,19,24,27]
private noncomputable def box313 : List (Fin 29) := [2,7,9,13,19,23,27]
private noncomputable def box314 : List (Fin 29) := [2,5,8,13,22,23,28]
private noncomputable def box315 : List (Fin 29) := [2,5,8,14,19,24,28]
private noncomputable def box316 : List (Fin 29) := [4,8,10,14,17,22,24]
private noncomputable def box317 : List (Fin 29) := [2,5,9,14,20,24,27]
private noncomputable def box318 : List (Fin 29) := [4,7,9,15,17,22,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(29,box310),(116,box19),(232,box309),(87,box16),(58,box311),(29,box286),(29,box312),(29,box313),(29,box314),(29,box315),(29,box171),(29,box316),(29,box317),(87,box318)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box319 : List (Fin 29) := [2,4,8,10,14,18,28]
private noncomputable def pos53 := box319 :: pos51
private noncomputable def neg53 := box319 :: neg0
private noncomputable def mask53 := fullMask 1 box319 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box319 ||| a) eq51
private noncomputable def box320 : List (Fin 29) := [1,7,13,15,19,22,27]
private noncomputable def box321 : List (Fin 29) := [3,6,11,15,18,22,25]
private noncomputable def box322 : List (Fin 29) := [3,6,12,13,21,22,25]
private noncomputable def box323 : List (Fin 29) := [1,7,13,20,21,23,25]
private noncomputable def box324 : List (Fin 29) := [1,7,11,13,20,24,27]
private noncomputable def box325 : List (Fin 29) := [1,5,11,18,21,23,27]
private noncomputable def box326 : List (Fin 29) := [1,5,10,16,21,25,27]
private noncomputable def box327 : List (Fin 29) := [3,7,12,15,17,21,25]
private noncomputable def box328 : List (Fin 29) := [3,7,12,15,19,21,24]
private noncomputable def box329 : List (Fin 29) := [3,5,11,18,20,22,25]
private noncomputable def box330 : List (Fin 29) := [1,7,12,18,22,24,25]
private noncomputable def box331 : List (Fin 29) := [5,7,11,12,16,22,25]
private noncomputable def box332 : List (Fin 29) := [1,7,12,16,20,23,26]
private noncomputable def box333 : List (Fin 29) := [1,5,13,16,19,24,27]
private noncomputable def box334 : List (Fin 29) := [1,5,12,16,22,23,27]
private noncomputable def box335 : List (Fin 29) := [3,7,12,13,17,23,25]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(1189,box319),(580,box18),(551,box16),(116,box320),(290,box15),(406,box321),(58,box322),(29,box323),(116,box324),(87,box325),(29,box326),(58,box327),(174,box328),(58,box329),(145,box330),(145,box331),(145,box332),(29,box333),(87,box334),(87,box335)] [(174,box7)] 1015
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box336 : List (Fin 29) := [1,4,7,12,17,22,28]
private noncomputable def pos55 := box336 :: pos53
private noncomputable def neg55 := box336 :: neg0
private noncomputable def mask55 := fullMask 1 box336 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box336 ||| a) eq53
private noncomputable def box337 : List (Fin 29) := [2,5,9,16,19,23,27]
private noncomputable def box338 : List (Fin 29) := [3,5,10,15,20,24,25]
private noncomputable def box339 : List (Fin 29) := [2,5,10,16,19,24,26]
private noncomputable def box340 : List (Fin 29) := [2,6,11,16,19,24,25]
private noncomputable def box341 : List (Fin 29) := [3,6,10,14,19,23,25]
private noncomputable def box342 : List (Fin 29) := [3,9,11,14,16,21,25]
private noncomputable def box343 : List (Fin 29) := [3,5,11,15,17,21,27]
private noncomputable def box344 : List (Fin 29) := [3,5,11,14,18,23,26]
private noncomputable def box345 : List (Fin 29) := [5,6,9,11,18,23,26]
private noncomputable def box346 : List (Fin 29) := [3,8,9,13,19,21,26]
private noncomputable def box347 : List (Fin 29) := [3,6,9,13,18,23,26]
private noncomputable def box348 : List (Fin 29) := [2,5,10,13,21,23,27]
private noncomputable def box349 : List (Fin 29) := [5,9,11,13,17,18,25]
private noncomputable def box350 : List (Fin 29) := [3,9,11,15,19,21,23]
private noncomputable def box351 : List (Fin 29) := [3,6,10,15,18,23,25]
private noncomputable def box352 : List (Fin 29) := [2,10,11,15,19,21,25]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(232,box337),(1624,box336),(87,box17),(754,box16),(783,box15),(87,box338),(493,box339),(290,box340),(145,box341),(609,box342),(87,box343),(29,box344),(87,box345),(87,box346),(145,box347),(464,box348),(145,box349),(232,box350),(203,box351),(145,box352)] [] 1624
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box353 : List (Fin 29) := [3,5,8,11,15,21,24]
private noncomputable def pos57 := box353 :: pos55
private noncomputable def neg57 := box353 :: neg0
private noncomputable def mask57 : Nat := unionDigits% 29 1 1 mask15 [1,3,6,9,16,25,28] [1,3,9,15,19,21,26] [2,7,9,12,15,19,22] [1,6,9,11,15,21,25] [1,3,11,15,18,21,26] [2,4,8,10,14,18,28] [1,4,7,12,17,22,28] [3,5,8,11,15,21,24]
private theorem cached57 : fullMask 1 box353 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box353 ||| a) eq55).trans cached57
private noncomputable def box354 : List (Fin 29) := [2,4,14,16,21,22,27]
private noncomputable def box355 : List (Fin 29) := [2,7,11,14,18,22,26]
private noncomputable def box356 : List (Fin 29) := [2,7,12,17,18,19,27]
private noncomputable def box357 : List (Fin 29) := [1,4,13,17,20,25,27]
private noncomputable def box358 : List (Fin 29) := [1,4,14,18,20,24,27]
private noncomputable def box359 : List (Fin 29) := [2,4,9,18,19,25,27]
private noncomputable def box360 : List (Fin 29) := [1,6,14,18,20,22,26]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(29,box354),(406,box19),(464,box353),(145,box355),(29,box356),(116,box15),(58,box357),(58,box358),(203,box359),(29,box16),(145,box360)] [] 406
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box361 : List (Fin 29) := [1,5,11,13,16,20,26]
private noncomputable def pos59 := box361 :: pos57
private noncomputable def neg59 := box361 :: neg0
private noncomputable def mask59 := fullMask 1 box361 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box361 ||| a) eq57
private noncomputable def box362 : List (Fin 29) := [3,4,8,18,19,24,27]
private noncomputable def box363 : List (Fin 29) := [2,7,8,15,19,22,27]
private noncomputable def box364 : List (Fin 29) := [2,4,7,17,21,24,28]
private noncomputable def box365 : List (Fin 29) := [2,4,8,18,21,24,27]
private noncomputable def box366 : List (Fin 29) := [2,7,10,17,19,22,25]
private noncomputable def box367 : List (Fin 29) := [2,4,7,15,21,25,28]
private noncomputable def box368 : List (Fin 29) := [3,8,9,14,18,22,25]
private noncomputable def box369 : List (Fin 29) := [3,7,10,14,17,19,27]
private noncomputable def box370 : List (Fin 29) := [3,6,12,15,18,22,24]
private noncomputable def box371 : List (Fin 29) := [2,4,9,15,22,24,27]
private noncomputable def box372 : List (Fin 29) := [4,7,9,12,19,22,25]
private noncomputable def box373 : List (Fin 29) := [3,4,9,17,19,23,27]
private noncomputable def box374 : List (Fin 29) := [3,8,10,15,18,21,24]
private noncomputable def box375 : List (Fin 29) := [2,7,13,15,19,21,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(145,box16),(464,box19),(609,box361),(58,box362),(58,box363),(87,box364),(29,box365),(29,box366),(58,box367),(232,box368),(29,box369),(58,box370),(145,box371),(87,box372),(145,box373),(87,box374),(203,box375)] [] 609
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box376 : List (Fin 29) := [2,4,5,10,21,25,26]
private noncomputable def pos61 := box376 :: pos59
private noncomputable def neg61 := box376 :: neg0
private noncomputable def mask61 := fullMask 1 box376 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box376 ||| a) eq59
private noncomputable def box377 : List (Fin 29) := [1,6,9,15,19,23,28]
private noncomputable def box378 : List (Fin 29) := [3,7,9,14,16,19,28]
private noncomputable def box379 : List (Fin 29) := [3,9,13,17,18,20,22]
private noncomputable def box380 : List (Fin 29) := [3,8,9,16,18,22,24]
private noncomputable def box381 : List (Fin 29) := [4,7,11,14,18,19,24]
private noncomputable def box382 : List (Fin 29) := [1,7,9,16,18,24,27]
private noncomputable def box383 : List (Fin 29) := [1,7,9,15,19,24,27]
private noncomputable def box384 : List (Fin 29) := [1,7,13,18,19,23,25]
private noncomputable def box385 : List (Fin 29) := [1,7,12,15,18,22,27]
private noncomputable def box386 : List (Fin 29) := [1,9,13,17,18,22,25]
private noncomputable def box387 : List (Fin 29) := [3,8,11,14,19,21,23]
private noncomputable def box388 : List (Fin 29) := [3,9,13,14,17,19,24]
private noncomputable def box389 : List (Fin 29) := [2,8,12,14,19,22,24]
private noncomputable def box390 : List (Fin 29) := [5,7,11,15,17,19,23]
private noncomputable def box391 : List (Fin 29) := [3,7,9,15,20,22,24]
private noncomputable def box392 : List (Fin 29) := [3,7,11,17,18,20,24]
private noncomputable def box393 : List (Fin 29) := [1,7,10,15,18,22,28]
private noncomputable def box394 : List (Fin 29) := [1,7,8,18,20,22,28]
private noncomputable def box395 : List (Fin 29) := [2,5,8,16,19,22,28]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(522,box15),(377,box16),(1276,box376),(87,box377),(203,box378),(957,box19),(290,box379),(87,box380),(145,box381),(87,box382),(87,box383),(58,box384),(493,box385),(87,box386),(261,box387),(377,box388),(58,box389),(58,box390),(116,box391),(87,box392),(58,box393),(29,box394),(87,box395)] [] 1421
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box396 : List (Fin 29) := [1,3,7,18,20,23,27]
private noncomputable def pos63 := box396 :: pos61
private noncomputable def neg63 := box396 :: neg0
private noncomputable def mask63 := fullMask 1 box396 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box396 ||| a) eq61
private noncomputable def box397 : List (Fin 29) := [5,8,9,13,15,19,26]
private noncomputable def box398 : List (Fin 29) := [4,8,9,14,17,19,25]
private noncomputable def box399 : List (Fin 29) := [4,6,10,13,16,22,25]
private noncomputable def box400 : List (Fin 29) := [2,9,11,15,17,21,25]
private noncomputable def box401 : List (Fin 29) := [2,5,9,14,16,24,28]
private noncomputable def box402 : List (Fin 29) := [2,6,10,14,19,22,26]
private noncomputable def box403 : List (Fin 29) := [4,8,11,13,14,19,26]
private noncomputable def box404 : List (Fin 29) := [4,6,9,11,14,22,28]
private noncomputable def box405 : List (Fin 29) := [4,5,11,13,19,22,25]
private noncomputable def box406 : List (Fin 29) := [4,6,10,14,16,21,25]
private noncomputable def box407 : List (Fin 29) := [4,8,11,13,15,21,24]
private noncomputable def box408 : List (Fin 29) := [4,8,9,13,17,21,24]
private noncomputable def box409 : List (Fin 29) := [4,8,10,13,14,22,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(203,box19),(232,box15),(29,box397),(29,box398),(406,box396),(29,box399),(116,box400),(174,box401),(116,box402),(29,box403),(29,box404),(203,box405),(29,box406),(29,box407),(29,box408),(29,box409)] [(29,box71)] 406
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box410 : List (Fin 29) := [1,8,10,13,19,21,24]
private noncomputable def pos65 := box410 :: pos63
private noncomputable def neg65 := box410 :: neg0
private noncomputable def mask65 := fullMask 1 box410 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box410 ||| a) eq63
private noncomputable def box411 : List (Fin 29) := [4,6,7,14,18,20,27]
private noncomputable def box412 : List (Fin 29) := [1,4,7,17,22,25,28]
private noncomputable def box413 : List (Fin 29) := [3,4,9,16,19,22,27]
private noncomputable def box414 : List (Fin 29) := [2,6,11,15,17,21,26]
private noncomputable def box415 : List (Fin 29) := [2,7,11,14,17,21,26]
private noncomputable def box416 : List (Fin 29) := [3,7,9,13,16,21,26]
private noncomputable def box417 : List (Fin 29) := [2,7,11,15,16,21,26]
private noncomputable def box418 : List (Fin 29) := [4,5,11,14,17,21,25]
private noncomputable def box419 : List (Fin 29) := [3,5,11,14,18,22,25]
private noncomputable def box420 : List (Fin 29) := [4,7,9,11,18,21,25]
private noncomputable def box421 : List (Fin 29) := [2,5,9,13,19,23,27]
private noncomputable def box422 : List (Fin 29) := [2,4,7,15,19,25,28]
private noncomputable def box423 : List (Fin 29) := [4,5,9,11,15,24,27]
private noncomputable def box424 : List (Fin 29) := [2,6,9,13,16,23,27]
private noncomputable def box425 : List (Fin 29) := [2,4,11,16,18,23,27]
private noncomputable def box426 : List (Fin 29) := [3,4,9,14,18,24,27]
private noncomputable def box427 : List (Fin 29) := [2,5,7,15,20,24,27]
private noncomputable def box428 : List (Fin 29) := [3,5,7,15,19,22,27]
private noncomputable def box429 : List (Fin 29) := [4,5,7,15,20,22,26]
private noncomputable def box430 : List (Fin 29) := [3,6,9,14,18,20,26]
private noncomputable def box431 : List (Fin 29) := [2,4,9,14,21,24,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(58,box411),(3538,box410),(2146,box412),(2958,box19),(203,box413),(232,box414),(319,box415),(493,box416),(116,box417),(2726,box15),(261,box418),(2581,box419),(116,box420),(812,box421),(580,box422),(174,box423),(841,box424),(1073,box425),(261,box426),(1102,box427),(551,box428),(203,box429),(1595,box430),(609,box431)] [] 5684
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box432 : List (Fin 29) := [1,8,11,16,19,22,25]
private noncomputable def box433 : List (Fin 29) := [2,7,11,15,17,22,24]
private noncomputable def box434 : List (Fin 29) := [5,7,10,13,17,20,21]
private noncomputable def box435 : List (Fin 29) := [1,2,9,18,21,26,28]
private noncomputable def box436 : List (Fin 29) := [2,5,9,13,18,24,26]
private noncomputable def box437 : List (Fin 29) := [3,7,10,12,19,21,24]
private noncomputable def box438 : List (Fin 29) := [1,4,7,16,22,24,28]
private noncomputable def box439 : List (Fin 29) := [4,7,9,12,16,20,24]
private noncomputable def box440 : List (Fin 29) := [3,4,10,14,19,21,27]
private noncomputable def box441 : List (Fin 29) := [3,6,10,14,15,18,27]
private noncomputable def box442 : List (Fin 29) := [3,4,11,14,18,22,26]
private noncomputable def box443 : List (Fin 29) := [2,3,11,14,20,25,27]
private noncomputable def box444 : List (Fin 29) := [2,5,11,15,19,22,25]
private noncomputable def box445 : List (Fin 29) := [1,5,8,14,20,23,28]
private noncomputable def box446 : List (Fin 29) := [1,5,8,13,21,25,27]
private noncomputable def box447 : List (Fin 29) := [2,5,7,15,19,23,27]
private noncomputable def box448 : List (Fin 29) := [3,5,9,15,20,21,25]
private noncomputable def box449 : List (Fin 29) := [2,6,8,14,18,21,27]
private noncomputable def box450 : List (Fin 29) := [2,6,14,17,18,21,23]
private noncomputable def box451 : List (Fin 29) := [3,6,13,14,17,19,24]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(16849,box432),(3538,box433),(638,box434),(8410,box435),(15544,box15),(7743,box436),(5742,box437),(7569,box438),(18879,box439),(31900,box19),(5249,box440),(6206,box441),(18038,box442),(4002,box443),(7308,box444),(1856,box445),(15051,box446),(10614,box447),(6525,box448),(2291,box16),(6322,box449),(1798,box450),(3973,box451)] [] 49735
private theorem checked67 : leaf67.checkCount tally 6 376740 mask65 pos65 neg0 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq65 checked67
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box410 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box396 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box376 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box361 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box353 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box336 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box319 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box309 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box298 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box291 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box276 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box264 (by decide) ok45 ok44
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box71 (by decide) ok43 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box54 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box49 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box41 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box34 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box29 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box27 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box20 (by decide) ok3 ok2
private noncomputable def box452 : List (Fin 29) := [2,4,5,10,11,23,28]
private noncomputable def pos68 := box452 :: pos0
private noncomputable def neg68 := box452 :: seedNeg
private noncomputable def mask68 := fullMask 1 box452 ||| mask0
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box452 ||| a) eq0
private noncomputable def box453 : List (Fin 29) := [5,7,12,17,19,20,24]
private noncomputable def box454 : List (Fin 29) := [3,9,12,15,19,20,25]
private noncomputable def box455 : List (Fin 29) := [3,7,13,14,18,22,25]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(435,box452),(29,box453),(29,box454),(319,box16),(522,box15),(377,box455)] [(29,box6)] 406
private theorem checked69 : leaf69.checkCount tally 6 376740 mask0 pos0 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos0 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq0 checked69
private noncomputable def box456 : List (Fin 29) := [2,3,5,10,19,22,28]
private noncomputable def pos70 := box456 :: pos68
private noncomputable def neg70 := box456 :: seedNeg
private noncomputable def mask70 := fullMask 1 box456 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box456 ||| a) eq68
private noncomputable def box457 : List (Fin 29) := [4,7,11,13,17,23,25]
private noncomputable def box458 : List (Fin 29) := [4,7,11,12,16,24,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(261,box456),(174,box16),(58,box17),(261,box15),(145,box457),(29,box458)] [(87,box6)] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box459 : List (Fin 29) := [1,4,6,16,19,22,24]
private noncomputable def pos72 := box459 :: pos70
private noncomputable def neg72 := box459 :: seedNeg
private noncomputable def mask72 := fullMask 1 box459 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box459 ||| a) eq70
private noncomputable def box460 : List (Fin 29) := [3,7,12,13,18,21,26]
private noncomputable def box461 : List (Fin 29) := [3,9,10,13,18,21,26]
private noncomputable def box462 : List (Fin 29) := [3,5,10,12,18,24,28]
private noncomputable def box463 : List (Fin 29) := [3,8,10,12,17,21,28]
private noncomputable def box464 : List (Fin 29) := [5,7,10,12,15,21,28]
private noncomputable def box465 : List (Fin 29) := [2,5,10,13,18,26,28]
private noncomputable def box466 : List (Fin 29) := [5,8,10,13,17,21,25]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(638,box459),(261,box17),(58,box460),(116,box15),(145,box461),(145,box16),(29,box462),(174,box463),(29,box464),(174,box465),(29,box466)] [(29,box10),(87,box11)] 406
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box467 : List (Fin 29) := [1,7,10,12,16,19,22]
private noncomputable def pos74 := box467 :: pos72
private noncomputable def neg74 := box467 :: seedNeg
private noncomputable def mask74 := fullMask 1 box467 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box467 ||| a) eq72
private noncomputable def box468 : List (Fin 29) := [2,4,10,16,20,24,28]
private noncomputable def box469 : List (Fin 29) := [2,4,9,15,21,25,28]
private noncomputable def box470 : List (Fin 29) := [3,4,8,15,22,24,28]
private noncomputable def box471 : List (Fin 29) := [3,5,9,14,18,24,27]
private noncomputable def box472 : List (Fin 29) := [3,4,9,15,18,26,28]
private noncomputable def box473 : List (Fin 29) := [3,6,13,14,18,21,26]
private noncomputable def box474 : List (Fin 29) := [4,6,11,15,17,22,25]
private noncomputable def box475 : List (Fin 29) := [2,5,11,15,21,25,26]
private noncomputable def box476 : List (Fin 29) := [3,5,10,13,21,25,26]
private noncomputable def box477 : List (Fin 29) := [3,6,11,13,18,23,26]
private noncomputable def box478 : List (Fin 29) := [2,5,11,13,18,25,28]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(1044,box467),(290,box18),(58,box468),(522,box16),(348,box469),(58,box470),(319,box471),(232,box472),(58,box473),(116,box474),(87,box475),(29,box476),(116,box477),(87,box478)] [] 812
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box479 : List (Fin 29) := [1,3,7,10,14,24,28]
private noncomputable def pos76 := box479 :: pos74
private noncomputable def neg76 := box479 :: seedNeg
private noncomputable def mask76 := fullMask 1 box479 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box479 ||| a) eq74
private noncomputable def box480 : List (Fin 29) := [5,6,9,15,19,22,25]
private noncomputable def box481 : List (Fin 29) := [4,8,9,13,19,22,25]
private noncomputable def box482 : List (Fin 29) := [4,10,12,16,19,20,23]
private noncomputable def box483 : List (Fin 29) := [4,9,11,15,19,22,23]
private noncomputable def box484 : List (Fin 29) := [4,6,11,13,18,20,27]
private noncomputable def box485 : List (Fin 29) := [4,6,9,13,18,21,27]
private noncomputable def box486 : List (Fin 29) := [2,5,10,15,22,23,27]
private noncomputable def box487 : List (Fin 29) := [2,6,11,17,20,22,26]
private noncomputable def box488 : List (Fin 29) := [4,5,11,14,18,21,27]
private noncomputable def box489 : List (Fin 29) := [2,6,11,19,21,23,25]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(174,box18),(551,box479),(58,box480),(87,box481),(377,box15),(29,box482),(29,box483),(58,box484),(87,box485),(58,box486),(87,box487),(87,box102),(29,box488),(116,box489)] [(145,box6)] 406
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box490 : List (Fin 29) := [1,3,10,13,19,21,25]
private noncomputable def pos78 := box490 :: pos76
private noncomputable def neg78 := box490 :: seedNeg
private noncomputable def mask78 := fullMask 1 box490 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box490 ||| a) eq76
private noncomputable def box491 : List (Fin 29) := [2,7,10,15,18,24,26]
private noncomputable def box492 : List (Fin 29) := [5,6,9,12,16,22,28]
private noncomputable def box493 : List (Fin 29) := [4,7,8,11,17,24,28]
private noncomputable def box494 : List (Fin 29) := [2,6,11,16,17,23,27]
private noncomputable def box495 : List (Fin 29) := [5,6,7,16,17,23,28]
private noncomputable def box496 : List (Fin 29) := [4,5,7,16,18,24,28]
private noncomputable def box497 : List (Fin 29) := [2,7,9,14,18,24,27]
private noncomputable def box498 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def box499 : List (Fin 29) := [5,7,11,15,17,21,24]
private noncomputable def box500 : List (Fin 29) := [4,7,11,15,18,21,24]
private noncomputable def box501 : List (Fin 29) := [4,5,9,12,18,23,28]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(29,box491),(580,box490),(203,box15),(174,box16),(87,box492),(29,box493),(87,box494),(58,box495),(116,box496),(58,box497),(58,box498),(29,box499),(29,box500),(87,box17),(116,box501)] [(58,box9)] 406
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box502 : List (Fin 29) := [3,4,7,12,15,18,25]
private noncomputable def pos80 := box502 :: pos78
private noncomputable def neg80 := box502 :: seedNeg
private noncomputable def mask80 : Nat := unionDigits% 29 1 1 seedMask [0,6,10,12,16,23,28] [2,4,5,10,11,23,28] [2,3,5,10,19,22,28] [1,4,6,16,19,22,24] [1,7,10,12,16,19,22] [1,3,7,10,14,24,28] [1,3,10,13,19,21,25] [3,4,7,12,15,18,25]
private theorem cached80 : fullMask 1 box502 ||| mask78 = mask80 := by decide +kernel
private theorem eq80 : fullUnion 1 pos80 = mask80 := (congrArg (fun a => fullMask 1 box502 ||| a) eq78).trans cached80
private noncomputable def box503 : List (Fin 29) := [2,6,11,13,19,22,28]
private noncomputable def box504 : List (Fin 29) := [2,5,11,13,20,23,28]
private noncomputable def box505 : List (Fin 29) := [2,9,11,17,21,23,24]
private noncomputable def box506 : List (Fin 29) := [2,6,11,16,20,22,26]
private noncomputable def box507 : List (Fin 29) := [2,5,10,17,21,24,26]
private noncomputable def box508 : List (Fin 29) := [1,8,10,19,21,22,28]
private noncomputable def box509 : List (Fin 29) := [1,5,11,19,22,23,28]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(232,box502),(116,box16),(58,box503),(29,box504),(87,box17),(29,box505),(29,box506),(87,box15),(58,box507),(58,box508),(58,box509)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box510 : List (Fin 29) := [3,5,9,11,16,17,22]
private noncomputable def pos82 := box510 :: pos80
private noncomputable def neg82 := box510 :: seedNeg
private noncomputable def mask82 := fullMask 1 box510 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box510 ||| a) eq80
private noncomputable def box511 : List (Fin 29) := [2,4,10,13,22,25,28]
private noncomputable def box512 : List (Fin 29) := [1,4,13,18,19,26,28]
private noncomputable def box513 : List (Fin 29) := [2,4,7,19,21,26,28]
private noncomputable def box514 : List (Fin 29) := [2,7,12,15,19,23,25]
private noncomputable def box515 : List (Fin 29) := [1,4,12,19,21,24,28]
private noncomputable def box516 : List (Fin 29) := [1,7,12,13,21,24,28]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(232,box510),(29,box18),(174,box16),(87,box15),(29,box17),(58,box511),(29,box512),(58,box513),(87,box514),(29,box515),(29,box516)] [] 203
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box517 : List (Fin 29) := [3,7,9,10,14,18,22]
private noncomputable def pos84 := box517 :: pos82
private noncomputable def neg84 := box517 :: seedNeg
private noncomputable def mask84 := fullMask 1 box517 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box517 ||| a) eq82
private noncomputable def box518 : List (Fin 29) := [2,6,12,17,19,23,25]
private noncomputable def box519 : List (Fin 29) := [1,4,12,16,21,25,28]
private noncomputable def box520 : List (Fin 29) := [2,5,10,13,19,24,28]
private noncomputable def box521 : List (Fin 29) := [2,4,11,16,19,25,27]
private noncomputable def box522 : List (Fin 29) := [2,6,10,16,19,23,26]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(29,box518),(232,box517),(116,box519),(116,box18),(58,box15),(145,box16),(87,box520),(58,box521),(29,box522)] [(29,box10)] 203
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box523 : List (Fin 29) := [0,7,13,16,19,22,23]
private noncomputable def pos86 := box523 :: pos84
private noncomputable def neg86 := box523 :: seedNeg
private noncomputable def mask86 := fullMask 1 box523 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box523 ||| a) eq84
private noncomputable def box524 : List (Fin 29) := [2,4,6,11,18,21,28]
private noncomputable def pos87 := box524 :: pos84
private noncomputable def neg87 := box524 :: neg86
private noncomputable def mask87 := fullMask 1 box524 ||| mask84
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box524 ||| a) eq84
private noncomputable def box525 : List (Fin 29) := [3,5,11,13,17,24,27]
private noncomputable def box526 : List (Fin 29) := [4,5,10,12,20,25,26]
private noncomputable def box527 : List (Fin 29) := [3,5,10,16,17,25,26]
private noncomputable def box528 : List (Fin 29) := [3,5,12,14,17,24,26]
private noncomputable def box529 : List (Fin 29) := [3,5,9,12,19,25,27]
private noncomputable def box530 : List (Fin 29) := [3,5,10,16,21,24,25]
private noncomputable def box531 : List (Fin 29) := [5,9,10,13,17,20,25]
private noncomputable def box532 : List (Fin 29) := [3,8,10,12,20,24,25]
private noncomputable def box533 : List (Fin 29) := [3,7,9,14,19,24,25]
private noncomputable def box534 : List (Fin 29) := [3,8,9,13,22,23,25]
private noncomputable def box535 : List (Fin 29) := [3,5,10,14,18,25,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(580,box17),(58,box18),(319,box16),(696,box15),(783,box523),(58,box525),(1218,box524),(87,box526),(174,box527),(145,box528),(261,box529),(203,box530),(87,box531),(29,box532),(116,box533),(174,box534),(58,box535)] [] 1218
private theorem checked88 : leaf88.checkCount tally 6 376740 mask84 pos84 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos84 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq84 checked88
private noncomputable def box536 : List (Fin 29) := [1,6,9,11,15,18,27]
private noncomputable def pos89 := box536 :: pos87
private noncomputable def neg89 := box536 :: neg86
private noncomputable def mask89 := fullMask 1 box536 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box536 ||| a) eq87
private noncomputable def box537 : List (Fin 29) := [4,5,10,14,20,23,25]
private noncomputable def box538 : List (Fin 29) := [3,5,12,14,20,23,25]
private noncomputable def box539 : List (Fin 29) := [2,4,8,14,21,26,28]
private noncomputable def box540 : List (Fin 29) := [2,4,8,17,21,24,28]
private noncomputable def box541 : List (Fin 29) := [3,5,9,13,22,24,26]
private noncomputable def box542 : List (Fin 29) := [3,7,10,13,21,22,25]
private noncomputable def box543 : List (Fin 29) := [3,4,10,12,20,25,28]
private noncomputable def box544 : List (Fin 29) := [3,5,10,17,20,23,25]
private noncomputable def box545 : List (Fin 29) := [3,5,9,14,21,23,26]
private noncomputable def box546 : List (Fin 29) := [2,5,12,14,19,25,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(58,box15),(145,box523),(232,box536),(29,box537),(58,box538),(58,box539),(87,box540),(29,box541),(29,box542),(29,box543),(29,box544),(29,box545),(29,box546)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box547 : List (Fin 29) := [3,4,9,11,13,20,26]
private noncomputable def pos91 := box547 :: pos89
private noncomputable def neg91 := box547 :: neg86
private noncomputable def mask91 := fullMask 1 box547 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box547 ||| a) eq89
private noncomputable def box548 : List (Fin 29) := [1,5,10,16,19,25,28]
private noncomputable def box549 : List (Fin 29) := [2,5,10,15,17,23,28]
private noncomputable def box550 : List (Fin 29) := [2,6,10,12,17,25,28]
private noncomputable def box551 : List (Fin 29) := [2,8,12,14,18,22,25]
private noncomputable def box552 : List (Fin 29) := [1,5,8,16,22,25,28]
private noncomputable def box553 : List (Fin 29) := [2,7,12,16,17,24,25]
private noncomputable def box554 : List (Fin 29) := [2,5,7,16,21,24,28]
private noncomputable def box555 : List (Fin 29) := [1,6,12,17,18,24,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(232,box547),(116,box16),(58,box15),(145,box523),(58,box548),(58,box549),(58,box550),(29,box551),(29,box552),(29,box553),(29,box554),(29,box555)] [(29,box6)] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box556 : List (Fin 29) := [3,6,8,9,12,15,28]
private noncomputable def pos93 := box556 :: pos91
private noncomputable def neg93 := box556 :: neg86
private noncomputable def mask93 := fullMask 1 box556 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box556 ||| a) eq91
private noncomputable def box557 : List (Fin 29) := [2,4,11,17,20,25,26]
private noncomputable def box558 : List (Fin 29) := [2,4,10,18,21,25,26]
private noncomputable def box559 : List (Fin 29) := [4,5,11,17,19,21,25]
private noncomputable def box560 : List (Fin 29) := [2,5,11,17,20,24,25]
private noncomputable def box561 : List (Fin 29) := [1,4,11,18,20,24,28]
private noncomputable def box562 : List (Fin 29) := [1,5,11,16,21,24,27]
private noncomputable def box563 : List (Fin 29) := [2,5,10,14,20,23,27]
private noncomputable def box564 : List (Fin 29) := [2,4,12,14,21,24,27]
private noncomputable def box565 : List (Fin 29) := [1,4,13,18,24,25,26]
private noncomputable def box566 : List (Fin 29) := [1,4,12,18,22,24,27]
private noncomputable def box567 : List (Fin 29) := [2,5,11,14,17,25,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(1798,box556),(116,box17),(406,box18),(348,box15),(1595,box523),(58,box557),(754,box558),(58,box559),(203,box560),(435,box561),(377,box562),(464,box16),(87,box563),(29,box564),(58,box565),(58,box566),(493,box567)] [(609,box19)] 1624
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box568 : List (Fin 29) := [4,6,8,12,14,18,20]
private noncomputable def pos95 := box568 :: pos93
private noncomputable def neg95 := box568 :: neg86
private noncomputable def mask95 := fullMask 1 box568 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box568 ||| a) eq93
private noncomputable def box569 : List (Fin 29) := [2,5,11,13,16,25,28]
private noncomputable def box570 : List (Fin 29) := [2,5,10,17,18,25,26]
private noncomputable def box571 : List (Fin 29) := [2,5,10,16,17,24,27]
private noncomputable def box572 : List (Fin 29) := [2,3,9,16,21,26,28]
private noncomputable def box573 : List (Fin 29) := [2,7,10,12,21,24,26]
private noncomputable def box574 : List (Fin 29) := [3,5,9,13,20,24,26]
private noncomputable def box575 : List (Fin 29) := [1,3,11,17,21,26,28]
private noncomputable def box576 : List (Fin 29) := [1,5,11,17,22,25,26]
private noncomputable def box577 : List (Fin 29) := [1,3,10,18,23,25,28]
private noncomputable def box578 : List (Fin 29) := [3,5,10,11,19,24,28]
private noncomputable def box579 : List (Fin 29) := [2,5,7,15,23,25,27]
private noncomputable def box580 : List (Fin 29) := [2,7,9,11,22,25,27]
private noncomputable def box581 : List (Fin 29) := [2,5,9,15,20,25,26]
private noncomputable def box582 : List (Fin 29) := [2,7,11,16,17,24,25]
private noncomputable def box583 : List (Fin 29) := [2,3,10,17,22,24,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(406,box569),(145,box570),(1334,box571),(3161,box17),(4843,box523),(928,box572),(406,box573),(8468,box568),(406,box574),(3712,box575),(2030,box576),(2378,box577),(406,box578),(841,box579),(957,box580),(1711,box148),(116,box16),(493,box581),(609,box582),(290,box583)] [] 8120
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box584 : List (Fin 29) := [1,3,5,15,17,25,28]
private noncomputable def pos97 := box584 :: pos95
private noncomputable def neg97 := box584 :: neg86
private noncomputable def mask97 : Nat := unionDigits% 29 1 1 mask80 [3,5,9,11,16,17,22] [3,7,9,10,14,18,22] [2,4,6,11,18,21,28] [1,6,9,11,15,18,27] [3,4,9,11,13,20,26] [3,6,8,9,12,15,28] [4,6,8,12,14,18,20] [1,3,5,15,17,25,28]
private theorem cached97 : fullMask 1 box584 ||| mask95 = mask97 := by decide +kernel
private theorem eq97 : fullUnion 1 pos97 = mask97 := (congrArg (fun a => fullMask 1 box584 ||| a) eq95).trans cached97
private noncomputable def box585 : List (Fin 29) := [4,7,9,14,19,22,24]
private noncomputable def box586 : List (Fin 29) := [5,9,10,12,18,21,24]
private noncomputable def box587 : List (Fin 29) := [4,8,10,12,16,21,26]
private noncomputable def box588 : List (Fin 29) := [4,7,11,13,18,21,24]
private noncomputable def box589 : List (Fin 29) := [2,9,11,14,18,20,26]
private noncomputable def box590 : List (Fin 29) := [2,6,10,13,18,23,27]
private noncomputable def box591 : List (Fin 29) := [2,8,10,12,19,22,27]
private noncomputable def box592 : List (Fin 29) := [2,6,11,12,20,23,27]
private noncomputable def box593 : List (Fin 29) := [4,6,9,11,21,23,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(87,box16),(203,box584),(29,box585),(29,box586),(87,box587),(116,box523),(58,box588),(87,box589),(29,box590),(58,box591),(29,box592),(29,box593)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box594 : List (Fin 29) := [3,5,7,10,12,21,28]
private noncomputable def pos99 := box594 :: pos97
private noncomputable def neg99 := box594 :: neg86
private noncomputable def mask99 := fullMask 1 box594 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box594 ||| a) eq97
private noncomputable def box595 : List (Fin 29) := [2,6,9,15,18,24,26]
private noncomputable def box596 : List (Fin 29) := [2,4,10,16,18,25,27]
private noncomputable def box597 : List (Fin 29) := [2,4,9,16,19,25,27]
private noncomputable def box598 : List (Fin 29) := [1,4,11,16,21,25,27]
private noncomputable def box599 : List (Fin 29) := [4,9,11,14,17,18,25]
private noncomputable def box600 : List (Fin 29) := [2,6,11,15,19,22,25]
private noncomputable def box601 : List (Fin 29) := [1,4,11,18,19,24,28]
private noncomputable def box602 : List (Fin 29) := [3,6,11,15,18,22,24]
private noncomputable def box603 : List (Fin 29) := [4,5,11,13,18,23,25]
private noncomputable def box604 : List (Fin 29) := [2,6,11,14,17,23,26]
private noncomputable def box605 : List (Fin 29) := [2,4,11,17,20,23,26]
private noncomputable def box606 : List (Fin 29) := [2,4,14,16,18,24,26]
private noncomputable def box607 : List (Fin 29) := [1,4,13,17,19,25,27]
private noncomputable def box608 : List (Fin 29) := [2,9,11,14,16,23,25]
private noncomputable def box609 : List (Fin 29) := [1,9,14,17,18,22,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(725,box594),(87,box17),(406,box523),(319,box15),(203,box595),(58,box596),(116,box597),(116,box598),(348,box16),(29,box599),(116,box600),(87,box601),(87,box602),(87,box603),(58,box604),(145,box605),(87,box606),(87,box607),(29,box608),(174,box609)] [] 812
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box610 : List (Fin 29) := [1,4,9,14,17,21,28]
private noncomputable def pos101 := box610 :: pos99
private noncomputable def neg101 := box610 :: neg86
private noncomputable def mask101 := fullMask 1 box610 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box610 ||| a) eq99
private noncomputable def box611 : List (Fin 29) := [2,6,8,15,19,24,26]
private noncomputable def box612 : List (Fin 29) := [5,7,10,11,18,22,25]
private noncomputable def box613 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box614 : List (Fin 29) := [2,7,9,11,19,25,27]
private noncomputable def box615 : List (Fin 29) := [2,5,10,12,20,24,27]
private noncomputable def box616 : List (Fin 29) := [2,7,11,12,18,22,27]
private noncomputable def box617 : List (Fin 29) := [2,5,8,12,22,25,27]
private noncomputable def box618 : List (Fin 29) := [3,7,10,12,16,23,26]
private noncomputable def box619 : List (Fin 29) := [3,5,11,12,16,25,27]
private noncomputable def box620 : List (Fin 29) := [3,7,10,13,16,24,25]
private noncomputable def box621 : List (Fin 29) := [3,8,11,12,16,23,25]
private noncomputable def box622 : List (Fin 29) := [2,5,11,17,18,24,25]
private noncomputable def box623 : List (Fin 29) := [2,8,11,16,18,20,25]
private noncomputable def box624 : List (Fin 29) := [2,5,10,15,19,23,26]
private noncomputable def box625 : List (Fin 29) := [2,5,11,13,20,23,26]
private noncomputable def box626 : List (Fin 29) := [3,7,10,13,18,20,26]
private noncomputable def box627 : List (Fin 29) := [3,5,8,13,19,23,27]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(696,box611),(522,box15),(1160,box523),(377,box612),(2639,box610),(986,box613),(174,box614),(725,box615),(29,box616),(87,box617),(667,box618),(522,box619),(58,box620),(87,box621),(957,box16),(203,box622),(145,box623),(464,box624),(116,box625),(174,box626),(145,box627)] [] 2639
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box628 : List (Fin 29) := [1,5,7,10,21,24,27]
private noncomputable def pos103 := box628 :: pos101
private noncomputable def neg103 := box628 :: neg86
private noncomputable def mask103 := fullMask 1 box628 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box628 ||| a) eq101
private noncomputable def box629 : List (Fin 29) := [3,4,9,16,18,23,27]
private noncomputable def box630 : List (Fin 29) := [2,5,10,15,17,22,28]
private noncomputable def box631 : List (Fin 29) := [3,8,9,14,18,20,25]
private noncomputable def box632 : List (Fin 29) := [3,6,9,13,19,22,25]
private noncomputable def box633 : List (Fin 29) := [2,6,9,14,18,22,27]
private noncomputable def box634 : List (Fin 29) := [3,7,9,14,17,19,28]
private noncomputable def box635 : List (Fin 29) := [2,4,11,16,18,22,28]
private noncomputable def box636 : List (Fin 29) := [2,4,12,16,21,23,25]
private noncomputable def box637 : List (Fin 29) := [2,9,11,15,16,21,25]
private noncomputable def box638 : List (Fin 29) := [3,6,10,14,15,23,26]
private noncomputable def box639 : List (Fin 29) := [3,6,11,13,14,23,28]
private noncomputable def box640 : List (Fin 29) := [2,4,12,14,19,23,27]
private noncomputable def box641 : List (Fin 29) := [2,4,13,16,18,23,26]
private noncomputable def box642 : List (Fin 29) := [4,9,11,14,16,19,23]
private noncomputable def box643 : List (Fin 29) := [3,6,11,13,16,23,25]
private noncomputable def box644 : List (Fin 29) := [1,4,13,16,19,23,28]
private noncomputable def box645 : List (Fin 29) := [3,5,13,14,18,21,25]
private noncomputable def box646 : List (Fin 29) := [2,6,11,14,18,23,25]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(841,box629),(87,box523),(812,box16),(12673,box15),(13021,box628),(435,box630),(1131,box631),(7192,box632),(551,box633),(1508,box634),(6322,box635),(116,box636),(348,box637),(116,box638),(1276,box639),(1044,box17),(1827,box640),(1827,box641),(2001,box642),(1479,box643),(1595,box644),(1160,box645),(3190,box646)] [] 14616
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box647 : List (Fin 29) := [2,5,9,14,16,21,26]
private noncomputable def pos105 := box647 :: pos103
private noncomputable def neg105 := box647 :: neg86
private noncomputable def mask105 := fullMask 1 box647 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box647 ||| a) eq103
private noncomputable def box648 : List (Fin 29) := [3,4,7,13,19,25,28]
private noncomputable def box649 : List (Fin 29) := [1,3,10,15,23,25,28]
private noncomputable def box650 : List (Fin 29) := [3,7,11,12,17,22,24]
private noncomputable def box651 : List (Fin 29) := [2,4,10,13,17,25,28]
private noncomputable def box652 : List (Fin 29) := [3,6,10,12,18,22,25]
private noncomputable def box653 : List (Fin 29) := [3,7,10,12,17,19,27]
private noncomputable def box654 : List (Fin 29) := [1,4,10,18,20,23,28]
private noncomputable def box655 : List (Fin 29) := [1,4,11,16,20,23,28]
private noncomputable def box656 : List (Fin 29) := [4,8,11,12,15,19,25]
private noncomputable def box657 : List (Fin 29) := [1,7,10,13,18,25,27]
private noncomputable def box658 : List (Fin 29) := [1,8,10,13,19,23,27]
private noncomputable def box659 : List (Fin 29) := [3,4,11,13,17,24,27]
private noncomputable def box660 : List (Fin 29) := [3,5,8,13,17,23,27]
private noncomputable def box661 : List (Fin 29) := [1,4,11,15,21,25,27]
private noncomputable def box662 : List (Fin 29) := [1,7,11,12,18,24,28]
private noncomputable def box663 : List (Fin 29) := [1,4,9,15,21,25,28]
private noncomputable def box664 : List (Fin 29) := [3,8,11,13,17,19,24]
private noncomputable def box665 : List (Fin 29) := [4,6,8,11,17,22,27]
private noncomputable def box666 : List (Fin 29) := [1,6,11,15,19,22,27]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(1102,box647),(232,box648),(29,box649),(87,box17),(145,box650),(435,box523),(580,box16),(116,box651),(464,box652),(29,box653),(377,box654),(145,box655),(174,box656),(87,box657),(29,box658),(29,box659),(116,box660),(87,box661),(290,box662),(116,box15),(29,box663),(174,box664),(29,box665),(145,box666)] [] 1218
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box667 : List (Fin 29) := [1,7,13,16,17,23,24]
private noncomputable def box668 : List (Fin 29) := [1,7,13,15,18,22,24]
private noncomputable def box669 : List (Fin 29) := [2,3,7,14,21,26,28]
private noncomputable def box670 : List (Fin 29) := [2,7,9,11,19,23,26]
private noncomputable def box671 : List (Fin 29) := [4,5,6,12,18,24,28]
private noncomputable def box672 : List (Fin 29) := [0,6,14,17,20,21,28]
private noncomputable def box673 : List (Fin 29) := [0,4,15,17,23,24,26]
private noncomputable def box674 : List (Fin 29) := [3,6,9,12,19,21,25]
private noncomputable def box675 : List (Fin 29) := [3,6,9,11,19,22,25]
private noncomputable def box676 : List (Fin 29) := [2,6,11,12,19,22,25]
private noncomputable def box677 : List (Fin 29) := [3,4,8,14,18,23,27]
private noncomputable def box678 : List (Fin 29) := [2,4,10,14,18,23,27]
private noncomputable def box679 : List (Fin 29) := [1,5,8,16,20,24,27]
private noncomputable def box680 : List (Fin 29) := [1,5,11,16,20,23,25]
private noncomputable def box681 : List (Fin 29) := [2,5,9,16,19,23,25]
private noncomputable def box682 : List (Fin 29) := [2,5,8,16,21,23,25]
private noncomputable def box683 : List (Fin 29) := [1,7,11,14,17,21,28]
private noncomputable def box684 : List (Fin 29) := [4,7,10,13,14,21,24]
private noncomputable def box685 : List (Fin 29) := [3,7,11,13,18,21,22]
private noncomputable def box686 : List (Fin 29) := [3,6,10,13,17,21,24]
private noncomputable def box687 : List (Fin 29) := [1,6,7,13,21,25,28]
private noncomputable def box688 : List (Fin 29) := [2,4,7,13,19,25,28]
private noncomputable def box689 : List (Fin 29) := [1,4,7,16,19,26,28]
private noncomputable def box690 : List (Fin 29) := [1,4,6,16,21,26,28]
private noncomputable def box691 : List (Fin 29) := [1,7,12,14,18,22,25]
private noncomputable def box692 : List (Fin 29) := [2,5,9,13,18,22,28]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(261,box667),(261,box668),(1276,box669),(319,box670),(3045,box671),(261,box672),(928,box673),(1218,box674),(4611,box675),(5046,box676),(11513,box15),(9222,box17),(2146,box677),(4466,box678),(6090,box679),(4060,box680),(1450,box681),(2175,box682),(2088,box683),(1363,box684),(5800,box685),(6873,box686),(174,box687),(2088,box688),(7192,box689),(696,box690),(1102,box691),(5104,box692)] [] 21924
private theorem checked107 : leaf107.checkCount tally 6 376740 mask105 pos105 neg86 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg86 := SignCertificate.splitExcludes box647 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg86 := SignCertificate.splitExcludes box628 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg86 := SignCertificate.splitExcludes box610 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg86 := SignCertificate.splitExcludes box594 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg86 := SignCertificate.splitExcludes box584 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg86 := SignCertificate.splitExcludes box568 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg86 := SignCertificate.splitExcludes box556 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg86 := SignCertificate.splitExcludes box547 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg86 := SignCertificate.splitExcludes box536 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.splitExcludes box524 (by decide) ok89 ok88
private noncomputable def box693 : List (Fin 29) := [2,5,10,13,16,19,23]
private noncomputable def pos108 := box693 :: pos86
private noncomputable def neg108 := box693 :: seedNeg
private noncomputable def mask108 := fullMask 1 box693 ||| mask86
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box693 ||| a) eq86
private noncomputable def box694 : List (Fin 29) := [3,4,7,15,20,25,28]
private noncomputable def box695 : List (Fin 29) := [4,5,7,12,18,26,28]
private noncomputable def box696 : List (Fin 29) := [1,4,9,17,22,25,28]
private noncomputable def box697 : List (Fin 29) := [1,7,10,18,22,24,26]
private noncomputable def box698 : List (Fin 29) := [4,7,10,11,19,22,26]
private noncomputable def box699 : List (Fin 29) := [3,7,11,12,16,22,27]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(580,box693),(319,box16),(261,box15),(116,box694),(29,box695),(232,box696),(58,box697),(29,box698),(116,box699)] [(58,box523)] 406
private theorem checked109 : leaf109.checkCount tally 6 376740 mask86 pos86 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos86 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq86 checked109
private noncomputable def box700 : List (Fin 29) := [1,5,7,11,13,22,28]
private noncomputable def pos110 := box700 :: pos108
private noncomputable def neg110 := box700 :: seedNeg
private noncomputable def mask110 := fullMask 1 box700 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box700 ||| a) eq108
private noncomputable def box701 : List (Fin 29) := [3,4,10,15,18,24,27]
private noncomputable def box702 : List (Fin 29) := [2,4,9,18,20,24,27]
private noncomputable def box703 : List (Fin 29) := [2,6,10,17,20,24,25]
private noncomputable def box704 : List (Fin 29) := [2,9,14,16,19,21,24]
private noncomputable def box705 : List (Fin 29) := [3,9,10,15,17,21,25]
private noncomputable def box706 : List (Fin 29) := [2,6,12,16,19,23,25]
private noncomputable def box707 : List (Fin 29) := [2,6,10,16,19,21,27]
private noncomputable def box708 : List (Fin 29) := [4,6,9,13,19,21,26]
private noncomputable def box709 : List (Fin 29) := [3,4,9,18,19,23,27]
private noncomputable def box710 : List (Fin 29) := [2,4,14,17,20,23,26]
private noncomputable def box711 : List (Fin 29) := [4,8,10,14,18,21,24]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(1015,box700),(290,box701),(87,box702),(290,box16),(87,box17),(638,box15),(87,box703),(58,box704),(435,box705),(493,box706),(29,box707),(58,box347),(58,box708),(232,box709),(261,box710),(87,box711)] [] 1015
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box712 : List (Fin 29) := [1,4,6,14,16,21,28]
private noncomputable def pos112 := box712 :: pos110
private noncomputable def neg112 := box712 :: seedNeg
private noncomputable def mask112 := fullMask 1 box712 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box712 ||| a) eq110
private noncomputable def box713 : List (Fin 29) := [2,5,11,16,18,22,27]
private noncomputable def box714 : List (Fin 29) := [3,8,12,13,19,22,24]
private noncomputable def box715 : List (Fin 29) := [2,7,10,11,19,25,27]
private noncomputable def box716 : List (Fin 29) := [2,9,10,13,19,22,26]
private noncomputable def box717 : List (Fin 29) := [2,7,10,13,19,24,26]
private noncomputable def box718 : List (Fin 29) := [5,7,10,12,17,22,25]
private noncomputable def box719 : List (Fin 29) := [3,5,9,11,22,24,27]
private noncomputable def box720 : List (Fin 29) := [3,7,10,13,18,23,25]
private noncomputable def box721 : List (Fin 29) := [2,9,11,13,19,24,25]
private noncomputable def box722 : List (Fin 29) := [2,8,11,18,20,22,24]
private noncomputable def box723 : List (Fin 29) := [2,7,10,17,19,23,25]
private noncomputable def box724 : List (Fin 29) := [2,9,11,18,19,22,24]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(116,box713),(58,box18),(638,box15),(58,box16),(58,box17),(29,box714),(812,box712),(29,box592),(29,box715),(29,box716),(87,box717),(116,box718),(348,box719),(435,box720),(174,box721),(87,box722),(58,box723),(174,box337),(29,box724)] [] 812
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box725 : List (Fin 29) := [3,6,7,9,14,21,25]
private noncomputable def pos114 := box725 :: pos112
private noncomputable def neg114 := box725 :: seedNeg
private noncomputable def mask114 := fullMask 1 box725 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box725 ||| a) eq112
private noncomputable def box726 : List (Fin 29) := [2,5,11,13,22,24,26]
private noncomputable def box727 : List (Fin 29) := [1,5,10,17,19,24,28]
private noncomputable def box728 : List (Fin 29) := [1,4,11,19,22,24,27]
private noncomputable def box729 : List (Fin 29) := [2,5,12,13,19,22,28]
private noncomputable def box730 : List (Fin 29) := [4,8,11,13,18,20,24]
private noncomputable def box731 : List (Fin 29) := [2,4,11,16,18,23,28]
private noncomputable def box732 : List (Fin 29) := [2,4,13,17,18,23,27]
private noncomputable def box733 : List (Fin 29) := [1,5,10,16,20,24,28]
private noncomputable def box734 : List (Fin 29) := [1,5,10,18,21,24,27]
private noncomputable def box735 : List (Fin 29) := [2,5,8,16,19,24,27]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(29,box726),(58,box18),(319,box15),(145,box17),(406,box725),(87,box727),(145,box728),(145,box729),(58,box730),(145,box731),(58,box732),(29,box733),(29,box734),(29,box735)] [] 406
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box736 : List (Fin 29) := [2,4,7,13,16,23,25]
private noncomputable def pos116 := box736 :: pos114
private noncomputable def neg116 := box736 :: seedNeg
private noncomputable def mask116 : Nat := unionDigits% 29 1 1 mask80 [3,5,9,11,16,17,22] [3,7,9,10,14,18,22] [0,7,13,16,19,22,23] [2,5,10,13,16,19,23] [1,5,7,11,13,22,28] [1,4,6,14,16,21,28] [3,6,7,9,14,21,25] [2,4,7,13,16,23,25]
private theorem cached116 : fullMask 1 box736 ||| mask114 = mask116 := by decide +kernel
private theorem eq116 : fullUnion 1 pos116 = mask116 := (congrArg (fun a => fullMask 1 box736 ||| a) eq114).trans cached116
private noncomputable def box737 : List (Fin 29) := [2,5,10,14,19,22,28]
private noncomputable def box738 : List (Fin 29) := [3,5,11,13,16,22,28]
private noncomputable def box739 : List (Fin 29) := [5,6,9,11,18,21,27]
private noncomputable def box740 : List (Fin 29) := [3,6,10,17,18,20,26]
private noncomputable def box741 : List (Fin 29) := [3,6,10,14,18,19,28]
private noncomputable def box742 : List (Fin 29) := [3,6,9,11,19,22,28]
private noncomputable def box743 : List (Fin 29) := [1,5,11,18,22,24,26]
private noncomputable def box744 : List (Fin 29) := [1,5,11,16,19,23,28]
private noncomputable def box745 : List (Fin 29) := [1,5,10,17,21,24,27]
private noncomputable def box746 : List (Fin 29) := [1,10,11,14,19,21,28]
private noncomputable def box747 : List (Fin 29) := [3,9,10,14,18,22,24]
private noncomputable def box748 : List (Fin 29) := [3,5,10,14,19,21,27]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(145,box737),(29,box738),(203,box16),(609,box736),(609,box15),(87,box739),(29,box740),(29,box741),(261,box742),(87,box743),(58,box744),(174,box745),(87,box746),(87,box747),(29,box748)] [] 609
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box749 : List (Fin 29) := [1,2,5,16,20,25,28]
private noncomputable def pos118 := box749 :: pos116
private noncomputable def neg118 := box749 :: seedNeg
private noncomputable def mask118 := fullMask 1 box749 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box749 ||| a) eq116
private noncomputable def box750 : List (Fin 29) := [3,6,9,13,18,21,27]
private noncomputable def box751 : List (Fin 29) := [3,5,9,12,19,23,27]
private noncomputable def box752 : List (Fin 29) := [3,6,8,12,19,23,27]
private noncomputable def box753 : List (Fin 29) := [3,7,11,14,18,22,24]
private noncomputable def box754 : List (Fin 29) := [4,6,11,13,18,23,24]
private noncomputable def box755 : List (Fin 29) := [4,7,10,13,19,21,24]
private noncomputable def box756 : List (Fin 29) := [4,6,9,13,19,22,25]
private noncomputable def box757 : List (Fin 29) := [3,6,9,12,19,23,26]
private noncomputable def box758 : List (Fin 29) := [4,7,10,13,17,19,26]
private noncomputable def box759 : List (Fin 29) := [4,6,9,12,18,22,26]
private noncomputable def box760 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box761 : List (Fin 29) := [4,6,8,11,17,22,28]
private noncomputable def box762 : List (Fin 29) := [4,8,11,14,17,21,23]
private noncomputable def box763 : List (Fin 29) := [3,8,11,13,18,22,24]
private noncomputable def box764 : List (Fin 29) := [1,8,10,16,19,22,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(551,box749),(348,box15),(87,box750),(29,box751),(87,box752),(261,box17),(319,box753),(87,box754),(174,box755),(58,box756),(58,box757),(116,box758),(87,box759),(58,box760),(58,box761),(29,box762),(29,box739),(29,box763),(58,box764)] [] 609
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box765 : List (Fin 29) := [1,2,11,13,19,25,26]
private noncomputable def pos120 := box765 :: pos118
private noncomputable def neg120 := box765 :: seedNeg
private noncomputable def mask120 := fullMask 1 box765 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box765 ||| a) eq118
private noncomputable def box766 : List (Fin 29) := [3,8,10,11,16,24,26]
private noncomputable def box767 : List (Fin 29) := [5,7,10,12,17,21,24]
private noncomputable def box768 : List (Fin 29) := [5,6,11,16,17,21,23]
private noncomputable def box769 : List (Fin 29) := [4,5,7,16,18,21,28]
private noncomputable def box770 : List (Fin 29) := [2,6,13,16,20,22,24]
private noncomputable def box771 : List (Fin 29) := [3,4,9,16,20,22,27]
private noncomputable def box772 : List (Fin 29) := [3,6,9,12,18,21,27]
private noncomputable def box773 : List (Fin 29) := [3,6,9,15,18,22,25]
private noncomputable def box774 : List (Fin 29) := [3,7,12,16,18,21,23]
private noncomputable def box775 : List (Fin 29) := [4,6,12,14,16,22,24]
private noncomputable def box776 : List (Fin 29) := [4,8,10,15,17,19,24]
private noncomputable def box777 : List (Fin 29) := [1,7,10,16,17,23,28]
private noncomputable def box778 : List (Fin 29) := [3,6,8,12,18,21,28]
private noncomputable def box779 : List (Fin 29) := [3,5,9,14,16,22,28]
private noncomputable def box780 : List (Fin 29) := [3,5,8,12,17,24,28]
private noncomputable def box781 : List (Fin 29) := [3,5,9,12,17,22,28]
private noncomputable def box782 : List (Fin 29) := [4,6,9,12,15,22,27]
private noncomputable def box783 : List (Fin 29) := [4,7,8,11,17,20,28]
private noncomputable def box784 : List (Fin 29) := [4,7,10,15,18,21,23]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(2291,box17),(2494,box15),(87,box766),(12238,box765),(812,box767),(899,box768),(2204,box769),(1160,box770),(8613,box16),(957,box771),(58,box772),(1160,box773),(1276,box774),(1073,box775),(1160,box776),(1160,box777),(377,box778),(2233,box779),(493,box780),(6757,box781),(58,box782),(174,box783),(7772,box784)] [] 13398
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box785 : List (Fin 29) := [1,4,9,13,19,23,26]
private noncomputable def pos122 := box785 :: pos120
private noncomputable def neg122 := box785 :: seedNeg
private noncomputable def mask122 := fullMask 1 box785 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box785 ||| a) eq120
private noncomputable def box786 : List (Fin 29) := [4,5,9,12,22,24,25]
private noncomputable def box787 : List (Fin 29) := [3,7,12,14,15,18,28]
private noncomputable def box788 : List (Fin 29) := [3,6,11,12,20,22,25]
private noncomputable def box789 : List (Fin 29) := [5,7,9,11,18,21,25]
private noncomputable def box790 : List (Fin 29) := [1,5,14,18,22,23,25]
private noncomputable def box791 : List (Fin 29) := [2,5,10,16,17,21,28]
private noncomputable def box792 : List (Fin 29) := [2,6,10,12,17,22,28]
private noncomputable def box793 : List (Fin 29) := [2,7,10,16,18,22,25]
private noncomputable def box794 : List (Fin 29) := [3,7,11,13,18,22,24]
private noncomputable def box795 : List (Fin 29) := [3,6,11,15,18,21,24]
private noncomputable def box796 : List (Fin 29) := [3,5,7,15,16,25,28]
private noncomputable def box797 : List (Fin 29) := [3,5,9,12,19,22,27]
private noncomputable def box798 : List (Fin 29) := [3,5,10,12,16,24,27]
private noncomputable def box799 : List (Fin 29) := [3,7,11,12,14,21,28]
private noncomputable def box800 : List (Fin 29) := [2,5,11,14,17,21,28]
private noncomputable def box801 : List (Fin 29) := [3,8,11,12,17,21,25]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(58,box786),(29,box787),(174,box788),(754,box16),(145,box789),(667,box15),(58,box790),(1363,box785),(348,box791),(58,box792),(667,box793),(58,box794),(435,box795),(290,box796),(58,box797),(116,box798),(232,box799),(348,box800),(29,box801)] [] 1421
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box802 : List (Fin 29) := [2,5,6,9,19,24,27]
private noncomputable def pos124 := box802 :: pos122
private noncomputable def neg124 := box802 :: seedNeg
private noncomputable def mask124 := fullMask 1 box802 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box802 ||| a) eq122
private noncomputable def box803 : List (Fin 29) := [3,7,11,13,16,21,25]
private noncomputable def box804 : List (Fin 29) := [1,4,12,15,21,23,28]
private noncomputable def box805 : List (Fin 29) := [3,4,10,12,20,22,28]
private noncomputable def box806 : List (Fin 29) := [1,4,7,18,22,25,28]
private noncomputable def box807 : List (Fin 29) := [1,4,9,16,22,24,28]
private noncomputable def box808 : List (Fin 29) := [1,4,10,14,22,25,28]
private noncomputable def box809 : List (Fin 29) := [4,7,11,14,18,21,22]
private noncomputable def box810 : List (Fin 29) := [3,8,11,13,18,22,23]
private noncomputable def box811 : List (Fin 29) := [4,8,10,14,16,20,23]
private noncomputable def box812 : List (Fin 29) := [1,7,13,16,18,22,26]
private noncomputable def box813 : List (Fin 29) := [1,7,10,14,18,23,28]
private noncomputable def box814 : List (Fin 29) := [3,4,10,14,18,21,28]
private noncomputable def box815 : List (Fin 29) := [2,4,14,18,21,22,25]
private noncomputable def box816 : List (Fin 29) := [1,10,13,14,18,23,25]
private noncomputable def box817 : List (Fin 29) := [3,6,10,14,17,22,25]
private noncomputable def box818 : List (Fin 29) := [3,10,11,14,19,21,22]
private noncomputable def box819 : List (Fin 29) := [1,4,11,17,20,23,28]
private noncomputable def box820 : List (Fin 29) := [1,7,11,16,21,23,25]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(1044,box15),(145,box17),(29,box18),(580,box803),(1189,box802),(261,box804),(29,box805),(58,box806),(29,box807),(116,box808),(145,box809),(145,box810),(29,box811),(145,box812),(87,box813),(406,box814),(29,box815),(203,box816),(29,box817),(29,box818),(116,box819),(203,box820)] [] 1218
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box821 : List (Fin 29) := [1,5,11,18,19,21,25]
private noncomputable def pos126 := box821 :: pos124
private noncomputable def neg126 := box821 :: seedNeg
private noncomputable def mask126 := fullMask 1 box821 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box821 ||| a) eq124
private noncomputable def box822 : List (Fin 29) := [4,6,10,12,16,23,24]
private noncomputable def box823 : List (Fin 29) := [1,3,10,15,22,25,28]
private noncomputable def box824 : List (Fin 29) := [3,6,9,13,16,22,26]
private noncomputable def box825 : List (Fin 29) := [2,5,9,13,17,23,28]
private noncomputable def box826 : List (Fin 29) := [4,7,10,13,16,21,23]
private noncomputable def box827 : List (Fin 29) := [3,7,10,15,17,22,23]
private noncomputable def box828 : List (Fin 29) := [4,7,9,14,17,20,23]
private noncomputable def box829 : List (Fin 29) := [2,7,11,13,16,22,26]
private noncomputable def box830 : List (Fin 29) := [2,4,12,15,17,23,27]
private noncomputable def box831 : List (Fin 29) := [2,6,11,14,16,22,26]
private noncomputable def box832 : List (Fin 29) := [2,7,9,12,16,21,28]
private noncomputable def box833 : List (Fin 29) := [3,7,10,13,17,21,24]
private noncomputable def box834 : List (Fin 29) := [2,7,10,12,16,22,27]
private noncomputable def box835 : List (Fin 29) := [3,7,10,14,16,22,24]
private noncomputable def box836 : List (Fin 29) := [3,6,8,11,15,23,28]
private noncomputable def box837 : List (Fin 29) := [3,4,8,14,17,23,28]
private noncomputable def box838 : List (Fin 29) := [2,4,9,13,19,24,28]
private noncomputable def box839 : List (Fin 29) := [3,4,7,13,18,25,28]
private noncomputable def box840 : List (Fin 29) := [3,4,9,12,16,25,28]
private noncomputable def box841 : List (Fin 29) := [3,7,10,12,16,20,26]
private noncomputable def box842 : List (Fin 29) := [2,4,10,12,21,23,28]
private noncomputable def box843 : List (Fin 29) := [1,4,7,15,22,26,28]
private noncomputable def box844 : List (Fin 29) := [2,6,10,13,18,22,26]
private noncomputable def box845 : List (Fin 29) := [2,4,10,14,18,23,28]
private noncomputable def box846 : List (Fin 29) := [2,7,10,13,16,23,26]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(522,box822),(3248,box16),(261,box823),(2146,box824),(2494,box15),(5452,box821),(1247,box825),(116,box826),(290,box827),(580,box828),(522,box829),(1044,box830),(58,box831),(87,box832),(754,box833),(1450,box834),(957,box17),(928,box835),(667,box836),(290,box837),(1247,box838),(551,box839),(435,box840),(377,box841),(290,box842),(986,box843),(58,box844),(638,box845),(58,box846)] [] 6699
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box847 : List (Fin 29) := [1,7,9,13,18,23,27]
private noncomputable def box848 : List (Fin 29) := [3,4,5,14,19,27,28]
private noncomputable def box849 : List (Fin 29) := [0,3,12,17,23,24,28]
private noncomputable def box850 : List (Fin 29) := [3,8,10,13,14,21,24]
private noncomputable def box851 : List (Fin 29) := [3,9,11,12,14,19,25]
private noncomputable def box852 : List (Fin 29) := [0,3,13,17,22,24,28]
private noncomputable def box853 : List (Fin 29) := [2,5,12,13,17,22,26]
private noncomputable def box854 : List (Fin 29) := [2,5,8,16,19,22,26]
private noncomputable def box855 : List (Fin 29) := [2,5,11,13,17,23,26]
private noncomputable def box856 : List (Fin 29) := [4,6,9,10,17,21,25]
private noncomputable def box857 : List (Fin 29) := [4,6,9,11,18,21,23]
private noncomputable def box858 : List (Fin 29) := [4,6,10,14,17,19,22]
private noncomputable def box859 : List (Fin 29) := [4,6,12,14,17,19,21]
private noncomputable def box860 : List (Fin 29) := [1,5,13,16,21,23,25]
private noncomputable def box861 : List (Fin 29) := [1,4,10,16,20,22,28]
private noncomputable def box862 : List (Fin 29) := [1,5,11,16,19,21,28]
private noncomputable def box863 : List (Fin 29) := [2,7,11,15,16,21,24]
private noncomputable def box864 : List (Fin 29) := [3,6,7,10,16,23,28]
private noncomputable def box865 : List (Fin 29) := [3,7,10,12,15,20,25]
private noncomputable def box866 : List (Fin 29) := [1,3,7,15,23,25,28]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(11658,box847),(4553,box848),(1218,box849),(638,box850),(7772,box851),(6235,box852),(4901,box853),(6815,box854),(6525,box855),(12296,box856),(899,box857),(174,box858),(2668,box859),(10150,box16),(1160,box860),(6409,box861),(3045,box862),(9396,box15),(8758,box863),(812,box864),(1044,box865),(4727,box866)] [] 26999
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box821 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box802 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box785 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box765 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box749 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box736 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box725 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box712 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box700 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box693 (by decide) ok110 ok109
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box523 (by decide) ok108 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box517 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 seedNeg := SignCertificate.splitExcludes box510 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 seedNeg := SignCertificate.splitExcludes box502 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 seedNeg := SignCertificate.splitExcludes box490 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 seedNeg := SignCertificate.splitExcludes box479 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 seedNeg := SignCertificate.splitExcludes box467 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 seedNeg := SignCertificate.splitExcludes box459 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 seedNeg := SignCertificate.splitExcludes box456 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box452 (by decide) ok70 ok69
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box19 (by decide) ok68 ok1

theorem region37 : SignCertificate.Excludes 28 6 [[1,3,5,11,21,22,27],[1,4,11,15,16,18,23],[2,5,8,10,14,19,24],[3,6,7,11,12,16,20],[1,5,7,12,17,21,25],[1,4,8,11,14,19,27],[0,3,8,11,20,26,28],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,12,15,17,20,26],[0,6,8,14,20,24,27],[0,9,10,14,15,23,27],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
