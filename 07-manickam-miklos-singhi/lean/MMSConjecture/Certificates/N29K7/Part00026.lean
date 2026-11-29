import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,9,12,18,19,20,25]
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
private noncomputable def box16 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [0,7,9,14,18,22,27] [1,5,7,15,18,20,23] [2,5,8,12,15,18,25] [1,4,6,9,15,18,28] [0,9,12,18,19,20,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box17 : List (Fin 29) := [0,5,11,14,18,23,28]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [2,7,9,13,16,18,20]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [4,6,10,12,21,23,26]
private noncomputable def box20 : List (Fin 29) := [5,6,11,12,21,22,26]
private noncomputable def box21 : List (Fin 29) := [5,6,9,12,19,25,26]
private noncomputable def box22 : List (Fin 29) := [1,8,12,17,22,25,26]
private noncomputable def box23 : List (Fin 29) := [5,6,8,12,17,23,28]
private noncomputable def box24 : List (Fin 29) := [1,6,8,15,23,26,28]
private noncomputable def box25 : List (Fin 29) := [5,6,8,16,18,25,26]
private noncomputable def box26 : List (Fin 29) := [4,6,8,12,18,23,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(1131,box16),(1102,box18),(29,box19),(116,box20),(87,box21),(232,box22),(58,box23),(174,box24),(377,box17),(174,box25),(174,box26)] [(290,box4)] 812
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box27 : List (Fin 29) := [1,2,5,9,18,22,28]
private noncomputable def pos3 := box27 :: pos1
private noncomputable def neg3 := box27 :: neg0
private noncomputable def mask3 := fullMask 1 box27 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box27 ||| a) eq1
private noncomputable def box28 : List (Fin 29) := [7,11,12,13,17,20,25]
private noncomputable def box29 : List (Fin 29) := [5,8,12,14,16,20,26]
private noncomputable def box30 : List (Fin 29) := [6,8,11,16,17,19,26]
private noncomputable def box31 : List (Fin 29) := [6,11,13,16,19,20,23]
private noncomputable def box32 : List (Fin 29) := [6,7,11,13,19,20,26]
private noncomputable def box33 : List (Fin 29) := [4,7,13,14,17,22,25]
private noncomputable def box34 : List (Fin 29) := [4,8,12,16,17,23,24]
private noncomputable def box35 : List (Fin 29) := [4,8,11,14,17,22,25]
private noncomputable def box36 : List (Fin 29) := [4,7,12,14,19,20,26]
private noncomputable def box37 : List (Fin 29) := [6,8,12,13,16,22,25]
private noncomputable def box38 : List (Fin 29) := [6,8,11,13,16,23,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(203,box27),(29,box28),(203,box16),(29,box29),(58,box30),(29,box31),(29,box32),(58,box33),(29,box34),(29,box35),(87,box36),(29,box37),(29,box38)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box39 : List (Fin 29) := [1,7,9,12,18,20,25]
private noncomputable def pos5 := box39 :: pos3
private noncomputable def neg5 := box39 :: neg0
private noncomputable def mask5 := fullMask 1 box39 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box39 ||| a) eq3
private noncomputable def box40 : List (Fin 29) := [4,6,12,16,19,21,25]
private noncomputable def box41 : List (Fin 29) := [4,6,8,14,17,22,28]
private noncomputable def box42 : List (Fin 29) := [4,10,13,15,17,19,26]
private noncomputable def box43 : List (Fin 29) := [4,8,13,16,17,22,24]
private noncomputable def box44 : List (Fin 29) := [3,5,12,17,19,22,26]
private noncomputable def box45 : List (Fin 29) := [4,6,10,14,17,23,26]
private noncomputable def box46 : List (Fin 29) := [2,6,16,17,19,22,26]
private noncomputable def box47 : List (Fin 29) := [4,6,12,13,16,22,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(174,box16),(58,box40),(348,box39),(29,box41),(174,box17),(29,box42),(29,box43),(29,box44),(29,box45),(58,box46),(29,box47)] [(145,box0)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box48 : List (Fin 29) := [1,4,7,9,16,23,25]
private noncomputable def pos7 := box48 :: pos5
private noncomputable def neg7 := box48 :: neg0
private noncomputable def mask7 := fullMask 1 box48 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box48 ||| a) eq5
private noncomputable def box49 : List (Fin 29) := [2,7,13,17,18,20,28]
private noncomputable def box50 : List (Fin 29) := [6,8,11,12,16,19,28]
private noncomputable def box51 : List (Fin 29) := [2,5,11,15,19,22,28]
private noncomputable def box52 : List (Fin 29) := [3,6,12,16,19,20,27]
private noncomputable def box53 : List (Fin 29) := [5,6,12,15,18,20,26]
private noncomputable def box54 : List (Fin 29) := [8,10,13,17,19,21,22]
private noncomputable def box55 : List (Fin 29) := [2,7,12,13,20,21,28]
private noncomputable def box56 : List (Fin 29) := [2,7,11,13,18,22,28]
private noncomputable def box57 : List (Fin 29) := [2,8,11,13,17,22,28]
private noncomputable def box58 : List (Fin 29) := [2,9,13,14,19,22,26]
private noncomputable def box59 : List (Fin 29) := [2,6,14,18,19,22,26]
private noncomputable def box60 : List (Fin 29) := [5,8,12,14,18,19,26]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(116,box49),(812,box16),(58,box50),(1044,box48),(58,box51),(203,box52),(667,box53),(174,box54),(29,box55),(116,box56),(435,box57),(145,box58),(203,box17),(87,box59),(58,box60)] [] 1015
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box61 : List (Fin 29) := [1,3,7,15,16,21,26]
private noncomputable def pos9 := box61 :: pos7
private noncomputable def neg9 := box61 :: neg0
private noncomputable def mask9 := fullMask 1 box61 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box61 ||| a) eq7
private noncomputable def box62 : List (Fin 29) := [2,6,10,12,20,23,28]
private noncomputable def box63 : List (Fin 29) := [6,8,9,13,18,23,25]
private noncomputable def box64 : List (Fin 29) := [4,9,10,12,19,24,25]
private noncomputable def box65 : List (Fin 29) := [2,6,10,13,20,24,27]
private noncomputable def box66 : List (Fin 29) := [6,8,12,13,19,20,25]
private noncomputable def box67 : List (Fin 29) := [7,8,11,13,19,20,25]
private noncomputable def box68 : List (Fin 29) := [5,9,11,13,18,22,24]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(58,box16),(319,box61),(58,box62),(145,box17),(29,box63),(58,box64),(29,box65),(87,box66),(29,box67),(29,box68)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box69 : List (Fin 29) := [1,3,7,12,19,22,26]
private noncomputable def pos11 := box69 :: pos9
private noncomputable def neg11 := box69 :: neg0
private noncomputable def mask11 := fullMask 1 box69 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box69 ||| a) eq9
private noncomputable def box70 : List (Fin 29) := [6,9,11,16,17,20,24]
private noncomputable def box71 : List (Fin 29) := [6,7,10,16,17,21,25]
private noncomputable def box72 : List (Fin 29) := [4,8,13,15,17,20,25]
private noncomputable def box73 : List (Fin 29) := [5,9,12,15,16,20,25]
private noncomputable def box74 : List (Fin 29) := [2,6,9,14,17,24,28]
private noncomputable def box75 : List (Fin 29) := [2,9,13,16,17,21,27]
private noncomputable def box76 : List (Fin 29) := [2,6,10,15,18,24,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(116,box16),(319,box69),(29,box70),(58,box71),(174,box17),(58,box72),(87,box73),(29,box74),(29,box75),(29,box76)] [(87,box7)] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box77 : List (Fin 29) := [0,4,6,13,22,25,27]
private noncomputable def pos13 := box77 :: pos11
private noncomputable def neg13 := box77 :: neg0
private noncomputable def mask13 := fullMask 1 box77 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box77 ||| a) eq11
private noncomputable def box78 : List (Fin 29) := [1,5,8,11,16,22,26]
private noncomputable def pos14 := box78 :: pos11
private noncomputable def neg14 := box78 :: neg13
private noncomputable def mask14 := fullMask 1 box78 ||| mask11
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box78 ||| a) eq11
private noncomputable def box79 : List (Fin 29) := [3,9,12,16,19,21,24]
private noncomputable def box80 : List (Fin 29) := [4,7,9,16,18,23,25]
private noncomputable def box81 : List (Fin 29) := [4,7,9,14,19,24,25]
private noncomputable def box82 : List (Fin 29) := [3,7,9,15,18,20,28]
private noncomputable def box83 : List (Fin 29) := [4,9,12,15,19,20,24]
private noncomputable def box84 : List (Fin 29) := [3,9,14,15,19,20,25]
private noncomputable def box85 : List (Fin 29) := [4,7,13,15,18,20,25]
private noncomputable def box86 : List (Fin 29) := [3,7,10,16,18,19,28]
private noncomputable def box87 : List (Fin 29) := [2,4,13,18,19,22,28]
private noncomputable def box88 : List (Fin 29) := [2,7,11,17,19,20,28]
private noncomputable def box89 : List (Fin 29) := [4,6,14,18,19,21,24]
private noncomputable def box90 : List (Fin 29) := [2,10,15,18,19,21,25]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(1044,box16),(2407,box78),(116,box79),(29,box80),(29,box81),(232,box17),(145,box77),(29,box82),(174,box83),(58,box84),(957,box85),(174,box86),(29,box87),(203,box88),(58,box89),(203,box90)] [] 1421
private theorem checked15 : leaf15.checkCount tally 6 376740 mask11 pos11 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos11 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq11 checked15
private noncomputable def box91 : List (Fin 29) := [5,8,9,12,15,17,20]
private noncomputable def pos16 := box91 :: pos14
private noncomputable def neg16 := box91 :: neg13
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,7,9,13,16,18,20] [1,2,5,9,18,22,28] [1,7,9,12,18,20,25] [1,4,7,9,16,23,25] [1,3,7,15,16,21,26] [1,3,7,12,19,22,26] [1,5,8,11,16,22,26] [5,8,9,12,15,17,20]
private theorem cached16 : fullMask 1 box91 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box91 ||| a) eq14).trans cached16
private noncomputable def box92 : List (Fin 29) := [2,7,11,16,19,23,26]
private noncomputable def box93 : List (Fin 29) := [1,6,12,18,19,23,28]
private noncomputable def box94 : List (Fin 29) := [2,7,14,17,18,22,26]
private noncomputable def box95 : List (Fin 29) := [4,10,13,16,17,19,25]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(319,box92),(29,box93),(406,box16),(406,box91),(348,box77),(29,box17),(87,box94),(58,box95)] [] 406
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box96 : List (Fin 29) := [3,5,8,10,15,20,23]
private noncomputable def pos18 := box96 :: pos16
private noncomputable def neg18 := box96 :: neg13
private noncomputable def mask18 := fullMask 1 box96 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box96 ||| a) eq16
private noncomputable def box97 : List (Fin 29) := [1,7,12,17,19,22,28]
private noncomputable def box98 : List (Fin 29) := [2,9,12,16,18,19,28]
private noncomputable def box99 : List (Fin 29) := [2,10,14,16,17,21,26]
private noncomputable def box100 : List (Fin 29) := [1,9,13,17,19,25,26]
private noncomputable def box101 : List (Fin 29) := [2,8,12,16,19,21,26]
private noncomputable def box102 : List (Fin 29) := [1,7,15,17,18,24,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(232,box96),(29,box97),(29,box98),(145,box17),(174,box77),(58,box99),(29,box100),(116,box101),(29,box102)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box103 : List (Fin 29) := [1,8,12,15,18,19,21]
private noncomputable def pos20 := box103 :: pos18
private noncomputable def neg20 := box103 :: neg13
private noncomputable def mask20 := fullMask 1 box103 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box103 ||| a) eq18
private noncomputable def box104 : List (Fin 29) := [2,6,10,17,22,24,25]
private noncomputable def box105 : List (Fin 29) := [2,6,10,16,19,24,26]
private noncomputable def box106 : List (Fin 29) := [2,6,11,16,18,24,26]
private noncomputable def box107 : List (Fin 29) := [4,5,10,13,16,22,28]
private noncomputable def box108 : List (Fin 29) := [4,8,11,13,17,20,26]
private noncomputable def box109 : List (Fin 29) := [4,5,7,11,21,24,28]
private noncomputable def box110 : List (Fin 29) := [3,7,9,11,16,24,28]
private noncomputable def box111 : List (Fin 29) := [3,6,9,11,17,24,28]
private noncomputable def box112 : List (Fin 29) := [3,5,9,11,17,25,28]
private noncomputable def box113 : List (Fin 29) := [4,7,11,14,17,20,26]
private noncomputable def box114 : List (Fin 29) := [5,7,10,14,17,20,26]
private noncomputable def box115 : List (Fin 29) := [4,7,10,11,20,23,26]
private noncomputable def box116 : List (Fin 29) := [2,7,11,14,19,23,26]
private noncomputable def box117 : List (Fin 29) := [2,7,9,15,20,24,26]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(58,box104),(87,box105),(58,box106),(696,box16),(29,box107),(58,box108),(2668,box103),(29,box109),(1537,box77),(174,box110),(87,box111),(870,box112),(87,box113),(232,box17),(667,box114),(87,box115),(145,box116),(638,box117)] [(638,box0)] 1827
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box118 : List (Fin 29) := [2,7,10,15,17,19,21]
private noncomputable def pos22 := box118 :: pos20
private noncomputable def neg22 := box118 :: neg13
private noncomputable def mask22 := fullMask 1 box118 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box118 ||| a) eq20
private noncomputable def box119 : List (Fin 29) := [1,6,10,12,20,26,28]
private noncomputable def box120 : List (Fin 29) := [4,8,9,13,16,24,26]
private noncomputable def box121 : List (Fin 29) := [1,5,9,16,19,25,28]
private noncomputable def box122 : List (Fin 29) := [3,5,9,15,19,24,26]
private noncomputable def box123 : List (Fin 29) := [3,8,9,12,19,24,26]
private noncomputable def box124 : List (Fin 29) := [3,9,12,14,16,23,25]
private noncomputable def box125 : List (Fin 29) := [1,7,12,14,16,26,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(58,box119),(58,box16),(522,box118),(116,box120),(348,box77),(290,box17),(29,box121),(29,box122),(174,box123),(29,box124),(29,box125)] [] 406
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box126 : List (Fin 29) := [1,5,11,15,16,19,25]
private noncomputable def pos24 := box126 :: pos22
private noncomputable def neg24 := box126 :: neg13
private noncomputable def mask24 := fullMask 1 box126 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box126 ||| a) eq22
private noncomputable def box127 : List (Fin 29) := [3,6,8,12,18,22,28]
private noncomputable def box128 : List (Fin 29) := [4,7,9,13,19,21,26]
private noncomputable def box129 : List (Fin 29) := [2,7,9,12,20,22,28]
private noncomputable def box130 : List (Fin 29) := [2,7,10,13,17,22,28]
private noncomputable def box131 : List (Fin 29) := [2,5,8,13,18,24,28]
private noncomputable def box132 : List (Fin 29) := [2,7,8,16,19,23,27]
private noncomputable def box133 : List (Fin 29) := [2,8,12,18,20,23,24]
private noncomputable def box134 : List (Fin 29) := [2,4,9,16,19,23,28]
private noncomputable def box135 : List (Fin 29) := [4,8,10,14,18,23,24]
private noncomputable def box136 : List (Fin 29) := [3,7,10,13,17,23,26]
private noncomputable def box137 : List (Fin 29) := [3,7,8,13,22,23,26]
private noncomputable def box138 : List (Fin 29) := [3,8,9,14,17,23,26]
private noncomputable def box139 : List (Fin 29) := [3,6,7,13,18,23,28]
private noncomputable def box140 : List (Fin 29) := [6,8,13,16,17,21,23]
private noncomputable def box141 : List (Fin 29) := [4,7,9,12,18,23,26]
private noncomputable def box142 : List (Fin 29) := [4,8,9,13,18,21,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(116,box127),(87,box128),(986,box16),(2001,box126),(928,box129),(29,box130),(58,box131),(145,box17),(145,box132),(493,box77),(29,box133),(58,box134),(551,box135),(58,box136),(58,box137),(116,box138),(290,box139),(145,box140),(29,box141),(406,box142)] [] 1624
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box143 : List (Fin 29) := [0,1,4,13,16,26,28]
private noncomputable def pos26 := box143 :: pos24
private noncomputable def neg26 := box143 :: neg13
private noncomputable def mask26 := fullMask 1 box143 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box143 ||| a) eq24
private noncomputable def box144 : List (Fin 29) := [4,8,12,14,18,21,24]
private noncomputable def box145 : List (Fin 29) := [3,6,9,18,19,23,25]
private noncomputable def box146 : List (Fin 29) := [3,7,9,12,18,22,27]
private noncomputable def box147 : List (Fin 29) := [2,9,10,15,21,23,25]
private noncomputable def box148 : List (Fin 29) := [2,7,10,15,19,21,27]
private noncomputable def box149 : List (Fin 29) := [5,7,10,14,17,21,25]
private noncomputable def box150 : List (Fin 29) := [6,8,11,14,20,21,23]
private noncomputable def box151 : List (Fin 29) := [5,8,11,16,19,21,23]
private noncomputable def box152 : List (Fin 29) := [2,6,11,17,19,22,26]
private noncomputable def box153 : List (Fin 29) := [6,8,10,12,17,22,25]
private noncomputable def box154 : List (Fin 29) := [3,6,12,17,20,22,24]
private noncomputable def box155 : List (Fin 29) := [5,8,11,15,18,20,24]
private noncomputable def box156 : List (Fin 29) := [2,6,11,14,20,23,26]
private noncomputable def box157 : List (Fin 29) := [5,9,12,14,17,20,24]
private noncomputable def box158 : List (Fin 29) := [2,7,12,15,20,23,25]
private noncomputable def box159 : List (Fin 29) := [2,6,9,14,19,23,27]
private noncomputable def box160 : List (Fin 29) := [3,8,11,15,19,22,24]
private noncomputable def box161 : List (Fin 29) := [5,10,11,14,19,21,23]
private noncomputable def box162 : List (Fin 29) := [4,9,11,17,19,21,23]
private noncomputable def box163 : List (Fin 29) := [4,8,10,12,20,22,25]
private noncomputable def box164 : List (Fin 29) := [4,9,10,12,19,22,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(58,box144),(812,box143),(116,box145),(261,box146),(29,box147),(87,box148),(232,box149),(58,box150),(58,box151),(145,box152),(116,box153),(116,box154),(377,box155),(29,box156),(116,box157),(232,box158),(232,box159),(87,box160),(232,box16),(29,box161),(29,box162),(58,box163),(29,box164)] [(174,box7)] 812
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box165 : List (Fin 29) := [2,6,8,13,16,20,25]
private noncomputable def pos28 := box165 :: pos26
private noncomputable def neg28 := box165 :: neg13
private noncomputable def mask28 := fullMask 1 box165 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box165 ||| a) eq26
private noncomputable def box166 : List (Fin 29) := [1,7,12,15,19,22,28]
private noncomputable def box167 : List (Fin 29) := [4,8,11,15,17,19,26]
private noncomputable def box168 : List (Fin 29) := [4,7,9,12,19,22,26]
private noncomputable def box169 : List (Fin 29) := [5,7,12,16,18,22,23]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(203,box16),(232,box165),(29,box166),(174,box17),(58,box167),(116,box168),(29,box169)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box170 : List (Fin 29) := [0,3,9,11,17,26,28]
private noncomputable def pos30 := box170 :: pos28
private noncomputable def neg30 := box170 :: neg13
private noncomputable def mask30 := fullMask 1 box170 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box170 ||| a) eq28
private noncomputable def box171 : List (Fin 29) := [1,8,12,14,18,20,24]
private noncomputable def pos31 := box171 :: pos28
private noncomputable def neg31 := box171 :: neg30
private noncomputable def mask31 := fullMask 1 box171 ||| mask28
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box171 ||| a) eq28
private noncomputable def box172 : List (Fin 29) := [2,5,10,15,17,22,28]
private noncomputable def box173 : List (Fin 29) := [2,5,10,14,19,23,27]
private noncomputable def box174 : List (Fin 29) := [2,5,11,16,20,23,26]
private noncomputable def box175 : List (Fin 29) := [4,7,10,14,17,22,25]
private noncomputable def box176 : List (Fin 29) := [4,7,13,16,19,21,23]
private noncomputable def box177 : List (Fin 29) := [3,6,7,15,19,21,28]
private noncomputable def box178 : List (Fin 29) := [5,6,10,12,16,21,27]
private noncomputable def box179 : List (Fin 29) := [5,7,10,12,16,22,26]
private noncomputable def box180 : List (Fin 29) := [5,7,10,13,16,21,26]
private noncomputable def box181 : List (Fin 29) := [4,7,9,16,19,21,25]
private noncomputable def box182 : List (Fin 29) := [4,7,10,15,16,23,25]
private noncomputable def box183 : List (Fin 29) := [2,6,10,16,21,22,26]
private noncomputable def box184 : List (Fin 29) := [2,6,10,15,20,23,26]
private noncomputable def box185 : List (Fin 29) := [2,5,12,16,19,23,26]
private noncomputable def box186 : List (Fin 29) := [5,6,10,15,18,21,25]
private noncomputable def box187 : List (Fin 29) := [3,5,10,16,20,23,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(348,box172),(1450,box173),(783,box174),(5510,box170),(435,box175),(4553,box77),(8613,box171),(2726,box176),(435,box177),(290,box178),(522,box179),(29,box180),(493,box181),(29,box182),(435,box183),(319,box184),(638,box185),(1885,box186),(348,box187)] [(1943,box7),(1827,box0)] 6293
private theorem checked32 : leaf32.checkCount tally 6 376740 mask28 pos28 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos28 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq28 checked32
private noncomputable def box188 : List (Fin 29) := [4,5,8,12,16,18,24]
private noncomputable def pos33 := box188 :: pos31
private noncomputable def neg33 := box188 :: neg30
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask16 [3,5,8,10,15,20,23] [1,8,12,15,18,19,21] [2,7,10,15,17,19,21] [1,5,11,15,16,19,25] [0,1,4,13,16,26,28] [2,6,8,13,16,20,25] [1,8,12,14,18,20,24] [4,5,8,12,16,18,24]
private theorem cached33 : fullMask 1 box188 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box188 ||| a) eq31).trans cached33
private noncomputable def box189 : List (Fin 29) := [2,7,10,14,19,23,26]
private noncomputable def box190 : List (Fin 29) := [2,6,10,16,20,22,26]
private noncomputable def box191 : List (Fin 29) := [1,7,9,16,22,23,27]
private noncomputable def box192 : List (Fin 29) := [1,9,10,19,21,23,26]
private noncomputable def box193 : List (Fin 29) := [2,6,13,15,20,23,25]
private noncomputable def box194 : List (Fin 29) := [1,7,13,15,19,21,28]
private noncomputable def box195 : List (Fin 29) := [1,7,13,17,19,22,27]
private noncomputable def box196 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def box197 : List (Fin 29) := [6,7,11,14,19,22,23]
private noncomputable def box198 : List (Fin 29) := [1,7,11,14,20,22,28]
private noncomputable def box199 : List (Fin 29) := [2,7,9,15,20,23,26]
private noncomputable def box200 : List (Fin 29) := [1,6,12,15,20,23,27]
private noncomputable def box201 : List (Fin 29) := [1,9,13,17,20,22,26]
private noncomputable def box202 : List (Fin 29) := [2,9,11,15,19,21,26]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(174,box170),(435,box188),(58,box189),(58,box190),(29,box191),(29,box192),(29,box77),(174,box193),(232,box16),(87,box194),(58,box195),(29,box196),(29,box197),(29,box17),(116,box198),(29,box199),(29,box200),(58,box201),(58,box202)] [(58,box7)] 406
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box203 : List (Fin 29) := [2,7,8,10,15,22,25]
private noncomputable def pos35 := box203 :: pos33
private noncomputable def neg35 := box203 :: neg30
private noncomputable def mask35 := fullMask 1 box203 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box203 ||| a) eq33
private noncomputable def box204 : List (Fin 29) := [5,6,13,14,19,21,24]
private noncomputable def box205 : List (Fin 29) := [4,6,13,16,18,21,24]
private noncomputable def box206 : List (Fin 29) := [4,9,13,16,18,20,23]
private noncomputable def box207 : List (Fin 29) := [1,5,12,16,20,23,27]
private noncomputable def box208 : List (Fin 29) := [4,6,12,17,18,19,26]
private noncomputable def box209 : List (Fin 29) := [4,6,12,13,19,20,26]
private noncomputable def box210 : List (Fin 29) := [1,6,16,19,20,21,27]
private noncomputable def box211 : List (Fin 29) := [1,5,9,14,19,24,28]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(203,box203),(87,box16),(58,box17),(116,box170),(29,box204),(58,box205),(58,box206),(87,box207),(58,box208),(29,box209),(29,box210),(29,box211)] [] 203
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box212 : List (Fin 29) := [1,2,7,15,19,24,27]
private noncomputable def pos37 := box212 :: pos35
private noncomputable def neg37 := box212 :: neg30
private noncomputable def mask37 := fullMask 1 box212 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box212 ||| a) eq35
private noncomputable def box213 : List (Fin 29) := [6,8,12,14,18,20,23]
private noncomputable def box214 : List (Fin 29) := [3,5,11,16,18,21,26]
private noncomputable def box215 : List (Fin 29) := [4,8,11,13,17,21,25]
private noncomputable def box216 : List (Fin 29) := [5,6,11,14,17,21,25]
private noncomputable def box217 : List (Fin 29) := [4,10,12,16,20,21,22]
private noncomputable def box218 : List (Fin 29) := [5,9,13,15,18,21,22]
private noncomputable def box219 : List (Fin 29) := [5,8,10,16,18,21,23]
private noncomputable def box220 : List (Fin 29) := [4,6,10,13,16,23,26]
private noncomputable def box221 : List (Fin 29) := [3,10,12,15,16,21,25]
private noncomputable def box222 : List (Fin 29) := [3,8,12,15,16,22,25]
private noncomputable def box223 : List (Fin 29) := [5,6,10,13,20,21,25]
private noncomputable def box224 : List (Fin 29) := [4,8,12,14,18,22,23]
private noncomputable def box225 : List (Fin 29) := [4,9,12,16,18,20,23]
private noncomputable def box226 : List (Fin 29) := [6,10,13,14,16,20,23]
private noncomputable def box227 : List (Fin 29) := [4,8,10,14,16,20,26]
private noncomputable def box228 : List (Fin 29) := [6,10,13,15,17,20,22]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(319,box77),(3451,box212),(174,box213),(87,box214),(377,box17),(2755,box170),(174,box215),(377,box216),(174,box217),(377,box218),(261,box219),(203,box220),(29,box221),(580,box222),(1972,box223),(1856,box224),(319,box225),(261,box226),(406,box227),(145,box228)] [] 3451
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box229 : List (Fin 29) := [1,4,6,15,20,22,27]
private noncomputable def pos39 := box229 :: pos37
private noncomputable def neg39 := box229 :: neg30
private noncomputable def mask39 := fullMask 1 box229 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box229 ||| a) eq37
private noncomputable def box230 : List (Fin 29) := [1,5,8,14,18,25,28]
private noncomputable def box231 : List (Fin 29) := [2,9,11,16,19,21,25]
private noncomputable def box232 : List (Fin 29) := [2,7,12,18,19,21,25]
private noncomputable def box233 : List (Fin 29) := [2,7,12,14,19,23,25]
private noncomputable def box234 : List (Fin 29) := [7,8,10,13,18,21,23]
private noncomputable def box235 : List (Fin 29) := [5,8,11,13,16,20,25]
private noncomputable def box236 : List (Fin 29) := [7,8,12,13,16,22,23]
private noncomputable def box237 : List (Fin 29) := [5,7,10,13,18,21,24]
private noncomputable def box238 : List (Fin 29) := [2,8,13,16,18,23,24]
private noncomputable def box239 : List (Fin 29) := [2,10,14,16,18,21,24]
private noncomputable def box240 : List (Fin 29) := [5,10,12,14,16,19,24]
private noncomputable def box241 : List (Fin 29) := [6,8,10,12,16,19,26]
private noncomputable def box242 : List (Fin 29) := [3,5,12,16,19,21,25]
private noncomputable def box243 : List (Fin 29) := [2,7,13,16,18,22,25]
private noncomputable def box244 : List (Fin 29) := [4,8,10,14,16,19,26]
private noncomputable def box245 : List (Fin 29) := [5,8,9,13,17,21,25]
private noncomputable def box246 : List (Fin 29) := [5,8,9,15,16,21,25]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(58,box230),(145,box17),(1740,box170),(145,box16),(29,box231),(116,box232),(1073,box233),(1972,box229),(174,box234),(174,box235),(29,box236),(725,box237),(609,box238),(174,box239),(377,box240),(232,box241),(145,box242),(29,box243),(58,box244),(290,box245),(116,box246)] [] 2030
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box247 : List (Fin 29) := [2,6,12,15,19,21,23]
private noncomputable def pos41 := box247 :: pos39
private noncomputable def neg41 := box247 :: neg30
private noncomputable def mask41 := fullMask 1 box247 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box247 ||| a) eq39
private noncomputable def box248 : List (Fin 29) := [4,8,10,14,17,18,26]
private noncomputable def box249 : List (Fin 29) := [1,5,8,13,20,24,28]
private noncomputable def box250 : List (Fin 29) := [5,10,11,14,18,20,22]
private noncomputable def box251 : List (Fin 29) := [4,9,11,14,16,20,24]
private noncomputable def box252 : List (Fin 29) := [5,8,10,15,18,20,23]
private noncomputable def box253 : List (Fin 29) := [1,5,12,16,18,24,27]
private noncomputable def box254 : List (Fin 29) := [5,8,10,14,16,19,25]
private noncomputable def box255 : List (Fin 29) := [1,7,13,16,20,24,25]
private noncomputable def box256 : List (Fin 29) := [5,9,10,14,17,19,24]
private noncomputable def box257 : List (Fin 29) := [5,7,9,14,18,21,24]
private noncomputable def box258 : List (Fin 29) := [5,7,12,14,18,20,23]
private noncomputable def box259 : List (Fin 29) := [4,7,10,14,17,22,24]
private noncomputable def box260 : List (Fin 29) := [1,7,13,16,18,20,28]
private noncomputable def box261 : List (Fin 29) := [5,8,11,14,16,20,24]
private noncomputable def box262 : List (Fin 29) := [2,7,9,16,18,22,26]
private noncomputable def box263 : List (Fin 29) := [2,6,10,12,18,20,28]
private noncomputable def box264 : List (Fin 29) := [3,8,10,15,18,20,25]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(696,box170),(812,box247),(174,box16),(696,box77),(145,box248),(174,box249),(29,box250),(58,box251),(174,box252),(145,box253),(145,box254),(29,box255),(58,box256),(29,box257),(29,box258),(116,box259),(116,box260),(232,box261),(174,box262),(29,box263),(145,box264)] [] 1015
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box265 : List (Fin 29) := [1,8,10,12,17,24,27]
private noncomputable def box266 : List (Fin 29) := [2,7,13,15,17,18,27]
private noncomputable def box267 : List (Fin 29) := [4,8,11,14,15,22,23]
private noncomputable def box268 : List (Fin 29) := [6,9,11,15,16,20,21]
private noncomputable def box269 : List (Fin 29) := [7,8,13,14,16,18,22]
private noncomputable def box270 : List (Fin 29) := [1,5,13,14,19,20,28]
private noncomputable def box271 : List (Fin 29) := [1,5,13,15,17,20,28]
private noncomputable def box272 : List (Fin 29) := [3,5,10,12,15,23,26]
private noncomputable def box273 : List (Fin 29) := [2,6,8,16,19,22,26]
private noncomputable def box274 : List (Fin 29) := [2,6,8,11,18,23,27]
private noncomputable def box275 : List (Fin 29) := [3,8,10,13,18,21,24]
private noncomputable def box276 : List (Fin 29) := [4,7,10,14,18,19,24]
private noncomputable def box277 : List (Fin 29) := [3,8,9,14,18,20,25]
private noncomputable def box278 : List (Fin 29) := [3,7,10,14,17,20,25]
private noncomputable def box279 : List (Fin 29) := [1,7,14,18,20,22,24]
private noncomputable def box280 : List (Fin 29) := [1,7,10,16,21,23,25]
private noncomputable def box281 : List (Fin 29) := [1,7,13,16,21,23,24]
private noncomputable def box282 : List (Fin 29) := [1,6,11,16,21,23,25]
private noncomputable def box283 : List (Fin 29) := [1,8,12,18,20,23,24]
private noncomputable def box284 : List (Fin 29) := [2,4,8,12,17,22,28]
private noncomputable def box285 : List (Fin 29) := [2,5,12,15,19,21,26]
private noncomputable def box286 : List (Fin 29) := [2,5,9,13,19,21,27]
private noncomputable def box287 : List (Fin 29) := [2,5,11,12,16,19,28]
private noncomputable def box288 : List (Fin 29) := [2,5,9,12,15,21,28]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(24476,box265),(32248,box266),(149611,box77),(11513,box267),(36888,box268),(17197,box269),(40455,box270),(7308,box271),(77372,box272),(138243,box170),(63394,box273),(16530,box274),(44370,box275),(46922,box276),(22098,box277),(72616,box278),(33176,box279),(22098,box280),(63597,box281),(21431,box282),(75313,box283),(12963,box284),(8845,box285),(64989,box286),(63249,box287),(25636,box288)] [] 287854
private theorem checked43 : leaf43.checkCount tally 6 376740 mask41 pos41 neg30 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq41 checked43
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg30 := SignCertificate.splitExcludes box247 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg30 := SignCertificate.splitExcludes box229 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg30 := SignCertificate.splitExcludes box212 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg30 := SignCertificate.splitExcludes box203 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg30 := SignCertificate.splitExcludes box188 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.splitExcludes box171 (by decide) ok33 ok32
private noncomputable def box289 : List (Fin 29) := [2,5,9,10,14,18,28]
private noncomputable def pos44 := box289 :: pos30
private noncomputable def neg44 := box289 :: neg13
private noncomputable def mask44 : Nat := unionDigits% 29 1 1 mask16 [3,5,8,10,15,20,23] [1,8,12,15,18,19,21] [2,7,10,15,17,19,21] [1,5,11,15,16,19,25] [0,1,4,13,16,26,28] [2,6,8,13,16,20,25] [0,3,9,11,17,26,28] [2,5,9,10,14,18,28]
private theorem cached44 : fullMask 1 box289 ||| mask30 = mask44 := by decide +kernel
private theorem eq44 : fullUnion 1 pos44 = mask44 := (congrArg (fun a => fullMask 1 box289 ||| a) eq30).trans cached44
private noncomputable def box290 : List (Fin 29) := [4,8,11,15,19,21,23]
private noncomputable def box291 : List (Fin 29) := [1,7,12,17,20,23,26]
private noncomputable def box292 : List (Fin 29) := [3,8,11,15,17,21,25]
private noncomputable def box293 : List (Fin 29) := [1,8,13,15,19,24,26]
private noncomputable def box294 : List (Fin 29) := [1,8,14,16,20,22,26]
private noncomputable def box295 : List (Fin 29) := [3,7,11,16,19,21,24]
private noncomputable def box296 : List (Fin 29) := [3,6,11,16,19,22,24]
private noncomputable def box297 : List (Fin 29) := [4,8,12,15,17,20,24]
private noncomputable def box298 : List (Fin 29) := [5,8,12,15,16,19,25]
private noncomputable def box299 : List (Fin 29) := [3,8,13,16,19,21,23]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(58,box16),(29,box290),(203,box289),(145,box291),(145,box77),(29,box292),(29,box293),(29,box294),(58,box295),(29,box296),(29,box297),(29,box298),(29,box299)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask30 pos30 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos30 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq30 checked45
private noncomputable def box300 : List (Fin 29) := [1,4,11,13,19,22,25]
private noncomputable def pos46 := box300 :: pos44
private noncomputable def neg46 := box300 :: neg13
private noncomputable def mask46 := fullMask 1 box300 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box300 ||| a) eq44
private noncomputable def box301 : List (Fin 29) := [6,7,10,12,16,20,26]
private noncomputable def box302 : List (Fin 29) := [5,7,9,12,18,20,26]
private noncomputable def box303 : List (Fin 29) := [3,6,8,16,17,23,26]
private noncomputable def box304 : List (Fin 29) := [2,5,8,15,17,23,28]
private noncomputable def box305 : List (Fin 29) := [3,7,8,15,17,21,27]
private noncomputable def box306 : List (Fin 29) := [2,8,13,14,17,20,27]
private noncomputable def box307 : List (Fin 29) := [1,6,9,16,18,23,28]
private noncomputable def box308 : List (Fin 29) := [4,6,9,15,16,20,27]
private noncomputable def box309 : List (Fin 29) := [6,8,9,14,16,19,26]
private noncomputable def box310 : List (Fin 29) := [2,9,12,16,18,20,26]
private noncomputable def box311 : List (Fin 29) := [5,7,9,16,17,20,25]
private noncomputable def box312 : List (Fin 29) := [5,7,10,16,17,20,24]
private noncomputable def box313 : List (Fin 29) := [2,7,12,15,18,21,26]
private noncomputable def box314 : List (Fin 29) := [2,7,9,12,16,23,28]
private noncomputable def box315 : List (Fin 29) := [2,6,8,14,18,22,28]
private noncomputable def box316 : List (Fin 29) := [2,6,9,12,16,24,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(87,box17),(319,box16),(29,box301),(174,box302),(377,box300),(58,box303),(203,box304),(29,box305),(29,box306),(29,box307),(29,box308),(58,box309),(29,box310),(29,box311),(58,box312),(58,box313),(29,box314),(29,box315),(29,box316)] [] 406
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box317 : List (Fin 29) := [3,4,6,13,15,20,26]
private noncomputable def pos48 := box317 :: pos46
private noncomputable def neg48 := box317 :: neg13
private noncomputable def mask48 := fullMask 1 box317 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box317 ||| a) eq46
private noncomputable def box318 : List (Fin 29) := [1,6,7,15,19,25,28]
private noncomputable def box319 : List (Fin 29) := [2,7,10,17,18,23,25]
private noncomputable def box320 : List (Fin 29) := [1,7,9,11,21,24,28]
private noncomputable def box321 : List (Fin 29) := [6,8,10,12,16,20,25]
private noncomputable def box322 : List (Fin 29) := [1,6,11,12,17,25,28]
private noncomputable def box323 : List (Fin 29) := [2,8,11,17,19,22,24]
private noncomputable def box324 : List (Fin 29) := [2,8,12,14,17,24,25]
private noncomputable def box325 : List (Fin 29) := [2,6,8,12,19,24,27]
private noncomputable def box326 : List (Fin 29) := [2,9,12,16,19,21,24]
private noncomputable def box327 : List (Fin 29) := [5,8,9,12,16,22,25]
private noncomputable def box328 : List (Fin 29) := [1,8,10,17,19,22,27]
private noncomputable def box329 : List (Fin 29) := [1,8,9,14,18,23,28]
private noncomputable def box330 : List (Fin 29) := [2,8,9,16,17,20,28]
private noncomputable def box331 : List (Fin 29) := [1,8,10,13,16,24,28]
private noncomputable def box332 : List (Fin 29) := [1,7,10,14,17,23,28]
private noncomputable def box333 : List (Fin 29) := [1,7,9,17,18,24,27]
private noncomputable def box334 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box335 : List (Fin 29) := [2,8,11,16,17,21,26]
private noncomputable def box336 : List (Fin 29) := [1,8,11,16,20,21,27]
private noncomputable def box337 : List (Fin 29) := [1,8,12,15,18,22,27]
private noncomputable def box338 : List (Fin 29) := [1,8,12,16,18,24,26]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(87,box318),(25897,box17),(40861,box317),(14964,box77),(4814,box16),(14790,box319),(9831,box320),(1711,box321),(3393,box322),(145,box323),(1102,box324),(1537,box325),(24824,box326),(9628,box327),(19082,box328),(1102,box329),(87,box330),(1595,box331),(3683,box332),(203,box333),(203,box334),(3190,box335),(3016,box336),(1856,box337),(1624,box338)] [] 45675
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box339 : List (Fin 29) := [1,2,10,15,16,24,28]
private noncomputable def pos50 := box339 :: pos48
private noncomputable def neg50 := box339 :: neg13
private noncomputable def mask50 := fullMask 1 box339 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box339 ||| a) eq48
private noncomputable def box340 : List (Fin 29) := [4,7,9,14,18,19,26]
private noncomputable def box341 : List (Fin 29) := [6,7,9,13,17,19,26]
private noncomputable def box342 : List (Fin 29) := [3,5,8,12,19,21,28]
private noncomputable def box343 : List (Fin 29) := [3,5,11,16,19,20,26]
private noncomputable def box344 : List (Fin 29) := [5,8,12,16,17,20,22]
private noncomputable def box345 : List (Fin 29) := [3,8,11,15,19,21,23]
private noncomputable def box346 : List (Fin 29) := [3,8,9,13,17,21,26]
private noncomputable def box347 : List (Fin 29) := [1,9,12,17,20,21,26]
private noncomputable def box348 : List (Fin 29) := [4,5,9,12,18,23,26]
private noncomputable def box349 : List (Fin 29) := [2,5,7,12,20,23,28]
private noncomputable def box350 : List (Fin 29) := [5,7,8,12,18,21,26]
private noncomputable def box351 : List (Fin 29) := [7,9,11,12,17,20,23]
private noncomputable def box352 : List (Fin 29) := [2,8,9,12,20,23,26]
private noncomputable def box353 : List (Fin 29) := [2,6,11,12,20,23,26]
private noncomputable def box354 : List (Fin 29) := [3,7,11,12,18,22,25]
private noncomputable def box355 : List (Fin 29) := [5,7,11,14,18,20,23]
private noncomputable def box356 : List (Fin 29) := [5,8,11,14,18,19,23]
private noncomputable def box357 : List (Fin 29) := [3,7,9,14,19,21,25]
private noncomputable def box358 : List (Fin 29) := [3,7,12,14,18,20,25]
private noncomputable def box359 : List (Fin 29) := [4,6,9,12,17,20,27]
private noncomputable def box360 : List (Fin 29) := [3,6,9,12,18,21,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(232,box16),(174,box17),(1421,box77),(1595,box339),(261,box340),(203,box341),(29,box342),(232,box343),(348,box344),(464,box345),(203,box346),(232,box347),(87,box348),(29,box349),(261,box350),(203,box351),(174,box352),(29,box353),(58,box354),(319,box355),(348,box356),(290,box357),(203,box358),(58,box359),(116,box360)] [] 1827
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box361 : List (Fin 29) := [1,6,10,11,16,23,28]
private noncomputable def pos52 := box361 :: pos50
private noncomputable def neg52 := box361 :: neg13
private noncomputable def mask52 := fullMask 1 box361 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box361 ||| a) eq50
private noncomputable def box362 : List (Fin 29) := [2,9,12,14,17,20,26]
private noncomputable def box363 : List (Fin 29) := [1,5,8,15,18,24,28]
private noncomputable def box364 : List (Fin 29) := [2,5,13,15,18,21,26]
private noncomputable def box365 : List (Fin 29) := [2,5,9,16,18,23,26]
private noncomputable def box366 : List (Fin 29) := [2,5,8,12,17,23,28]
private noncomputable def box367 : List (Fin 29) := [4,7,8,13,18,20,26]
private noncomputable def box368 : List (Fin 29) := [5,7,9,12,17,19,26]
private noncomputable def box369 : List (Fin 29) := [5,8,11,13,17,19,23]
private noncomputable def box370 : List (Fin 29) := [1,5,9,17,19,22,28]
private noncomputable def box371 : List (Fin 29) := [3,7,9,15,17,21,25]
private noncomputable def box372 : List (Fin 29) := [3,7,11,16,17,20,24]
private noncomputable def box373 : List (Fin 29) := [3,7,12,16,18,20,23]
private noncomputable def box374 : List (Fin 29) := [3,7,9,13,19,21,25]
private noncomputable def box375 : List (Fin 29) := [3,8,12,14,18,19,24]
private noncomputable def box376 : List (Fin 29) := [2,5,10,15,19,22,26]
private noncomputable def box377 : List (Fin 29) := [4,8,9,13,16,19,26]
private noncomputable def box378 : List (Fin 29) := [2,7,12,15,18,22,24]
private noncomputable def box379 : List (Fin 29) := [1,7,14,16,19,21,26]
private noncomputable def box380 : List (Fin 29) := [2,7,11,15,19,21,25]
private noncomputable def box381 : List (Fin 29) := [4,8,12,15,17,20,22]
private noncomputable def box382 : List (Fin 29) := [4,7,9,11,18,20,26]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(667,box362),(812,box361),(1044,box77),(783,box16),(696,box363),(58,box364),(261,box365),(203,box366),(29,box367),(29,box368),(232,box369),(116,box370),(29,box371),(145,box372),(319,box373),(377,box374),(174,box375),(232,box376),(87,box377),(29,box378),(203,box379),(377,box380),(406,box381),(261,box382)] [] 1827
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box383 : List (Fin 29) := [1,7,9,16,19,24,25]
private noncomputable def box384 : List (Fin 29) := [1,7,9,15,21,22,26]
private noncomputable def box385 : List (Fin 29) := [2,6,8,13,17,23,26]
private noncomputable def box386 : List (Fin 29) := [2,4,5,16,18,25,27]
private noncomputable def box387 : List (Fin 29) := [3,4,5,17,20,24,26]
private noncomputable def box388 : List (Fin 29) := [3,4,5,14,19,24,27]
private noncomputable def box389 : List (Fin 29) := [7,10,11,14,16,19,20]
private noncomputable def box390 : List (Fin 29) := [7,9,13,14,16,18,20]
private noncomputable def box391 : List (Fin 29) := [2,4,8,12,15,25,28]
private noncomputable def box392 : List (Fin 29) := [1,3,12,16,20,21,28]
private noncomputable def box393 : List (Fin 29) := [2,3,10,15,18,22,27]
private noncomputable def box394 : List (Fin 29) := [2,5,11,16,18,21,24]
private noncomputable def box395 : List (Fin 29) := [3,7,10,11,17,21,24]
private noncomputable def box396 : List (Fin 29) := [5,7,10,11,15,19,24]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(2233,box383),(4118,box384),(5713,box385),(2610,box386),(1537,box387),(1160,box388),(3915,box389),(290,box390),(696,box391),(5365,box77),(5017,box392),(1885,box393),(464,box394),(1421,box395),(4669,box396),(5655,box17),(348,box16)] [] 11368
private theorem checked54 : leaf54.checkCount tally 6 376740 mask52 pos52 neg13 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq52 checked54
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg13 := SignCertificate.splitExcludes box361 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg13 := SignCertificate.splitExcludes box339 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg13 := SignCertificate.splitExcludes box317 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg13 := SignCertificate.splitExcludes box300 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos30 neg13 := SignCertificate.splitExcludes box289 (by decide) ok46 ok45
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg13 := SignCertificate.splitExcludes box170 (by decide) ok44 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg13 := SignCertificate.splitExcludes box165 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg13 := SignCertificate.splitExcludes box143 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg13 := SignCertificate.splitExcludes box126 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg13 := SignCertificate.splitExcludes box118 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg13 := SignCertificate.splitExcludes box103 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg13 := SignCertificate.splitExcludes box96 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg13 := SignCertificate.splitExcludes box91 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.splitExcludes box78 (by decide) ok16 ok15
private noncomputable def box397 : List (Fin 29) := [1,5,8,11,15,17,28]
private noncomputable def pos55 := box397 :: pos13
private noncomputable def neg55 := box397 :: neg0
private noncomputable def mask55 : Nat := unionDigits% 29 1 1 seedMask [2,7,9,13,16,18,20] [1,2,5,9,18,22,28] [1,7,9,12,18,20,25] [1,4,7,9,16,23,25] [1,3,7,15,16,21,26] [1,3,7,12,19,22,26] [0,4,6,13,22,25,27] [1,5,8,11,15,17,28]
private theorem cached55 : fullMask 1 box397 ||| mask13 = mask55 := by decide +kernel
private theorem eq55 : fullUnion 1 pos55 = mask55 := (congrArg (fun a => fullMask 1 box397 ||| a) eq13).trans cached55
private noncomputable def box398 : List (Fin 29) := [5,6,12,13,18,22,25]
private noncomputable def box399 : List (Fin 29) := [4,7,12,14,19,20,25]
private noncomputable def box400 : List (Fin 29) := [4,7,12,18,19,22,23]
private noncomputable def box401 : List (Fin 29) := [2,7,13,16,19,23,25]
private noncomputable def box402 : List (Fin 29) := [4,6,9,12,20,23,26]
private noncomputable def box403 : List (Fin 29) := [4,6,9,16,20,22,25]
private noncomputable def box404 : List (Fin 29) := [5,7,9,13,17,22,26]
private noncomputable def box405 : List (Fin 29) := [6,8,9,16,19,20,25]
private noncomputable def box406 : List (Fin 29) := [4,6,12,15,17,20,26]
private noncomputable def box407 : List (Fin 29) := [2,6,12,16,20,22,26]
private noncomputable def box408 : List (Fin 29) := [4,8,9,13,17,22,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(812,box16),(812,box397),(29,box398),(116,box399),(116,box400),(522,box401),(174,box402),(116,box403),(58,box404),(29,box405),(87,box406),(290,box407),(203,box408)] [] 812
private theorem checked56 : leaf56.checkCount tally 6 376740 mask13 pos13 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos13 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq13 checked56
private noncomputable def box409 : List (Fin 29) := [1,2,9,12,16,22,28]
private noncomputable def pos57 := box409 :: pos55
private noncomputable def neg57 := box409 :: neg0
private noncomputable def mask57 := fullMask 1 box409 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box409 ||| a) eq55
private noncomputable def box410 : List (Fin 29) := [6,7,13,17,19,20,23]
private noncomputable def box411 : List (Fin 29) := [4,6,10,15,17,23,25]
private noncomputable def box412 : List (Fin 29) := [4,6,8,14,19,23,26]
private noncomputable def box413 : List (Fin 29) := [5,7,12,13,18,20,25]
private noncomputable def box414 : List (Fin 29) := [5,7,8,13,18,23,26]
private noncomputable def box415 : List (Fin 29) := [4,6,11,16,17,20,26]
private noncomputable def box416 : List (Fin 29) := [4,7,11,15,18,19,26]
private noncomputable def box417 : List (Fin 29) := [5,8,11,15,17,20,24]
private noncomputable def box418 : List (Fin 29) := [4,8,10,15,18,20,25]
private noncomputable def box419 : List (Fin 29) := [5,6,11,16,19,20,25]
private noncomputable def box420 : List (Fin 29) := [5,6,8,17,19,23,25]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(203,box16),(203,box409),(29,box410),(29,box411),(58,box412),(58,box413),(58,box414),(29,box415),(58,box416),(29,box417),(29,box418),(29,box419),(29,box420)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box421 : List (Fin 29) := [2,6,7,13,16,20,25]
private noncomputable def pos59 := box421 :: pos57
private noncomputable def neg59 := box421 :: neg0
private noncomputable def mask59 := fullMask 1 box421 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box421 ||| a) eq57
private noncomputable def box422 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box423 : List (Fin 29) := [7,10,12,16,17,19,23]
private noncomputable def box424 : List (Fin 29) := [4,5,9,16,19,22,26]
private noncomputable def box425 : List (Fin 29) := [4,8,11,14,17,19,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(203,box16),(232,box421),(116,box422),(174,box17),(29,box97),(29,box423),(29,box424),(29,box425)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box426 : List (Fin 29) := [1,2,6,13,17,24,27]
private noncomputable def pos61 := box426 :: pos59
private noncomputable def neg61 := box426 :: neg0
private noncomputable def mask61 := fullMask 1 box426 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box426 ||| a) eq59
private noncomputable def box427 : List (Fin 29) := [4,7,8,16,19,21,26]
private noncomputable def box428 : List (Fin 29) := [5,8,9,12,19,22,25]
private noncomputable def box429 : List (Fin 29) := [4,7,12,15,19,22,23]
private noncomputable def box430 : List (Fin 29) := [4,9,10,17,20,21,23]
private noncomputable def box431 : List (Fin 29) := [4,8,12,14,20,21,23]
private noncomputable def box432 : List (Fin 29) := [3,8,10,15,18,20,26]
private noncomputable def box433 : List (Fin 29) := [3,7,10,16,19,20,26]
private noncomputable def box434 : List (Fin 29) := [4,7,10,14,18,21,25]
private noncomputable def box435 : List (Fin 29) := [4,10,11,15,16,20,25]
private noncomputable def box436 : List (Fin 29) := [4,7,9,15,19,21,25]
private noncomputable def box437 : List (Fin 29) := [4,9,11,12,15,22,26]
private noncomputable def box438 : List (Fin 29) := [3,8,10,14,16,22,26]
private noncomputable def box439 : List (Fin 29) := [3,7,8,16,20,22,26]
private noncomputable def box440 : List (Fin 29) := [7,9,12,16,18,20,22]
private noncomputable def box441 : List (Fin 29) := [3,8,11,12,18,22,26]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(1131,box16),(232,box427),(3654,box426),(1131,box428),(58,box429),(87,box430),(986,box431),(2523,box17),(261,box432),(1218,box433),(203,box434),(174,box435),(1015,box436),(899,box437),(580,box438),(406,box439),(522,box440),(58,box441)] [] 3654
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box442 : List (Fin 29) := [4,7,8,12,13,19,22]
private noncomputable def pos63 := box442 :: pos61
private noncomputable def neg63 := box442 :: neg0
private noncomputable def mask63 := fullMask 1 box442 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box442 ||| a) eq61
private noncomputable def box443 : List (Fin 29) := [2,6,11,17,18,23,26]
private noncomputable def box444 : List (Fin 29) := [2,6,11,15,17,23,27]
private noncomputable def box445 : List (Fin 29) := [1,5,9,16,20,25,28]
private noncomputable def box446 : List (Fin 29) := [2,6,12,16,17,25,26]
private noncomputable def box447 : List (Fin 29) := [1,6,14,17,20,25,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(116,box443),(29,box444),(203,box16),(232,box442),(145,box445),(58,box17),(58,box446),(29,box447)] [(29,box77)] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box448 : List (Fin 29) := [2,5,7,9,12,19,28]
private noncomputable def pos65 := box448 :: pos63
private noncomputable def neg65 := box448 :: neg0
private noncomputable def mask65 := fullMask 1 box448 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box448 ||| a) eq63
private noncomputable def box449 : List (Fin 29) := [6,8,10,15,17,22,23]
private noncomputable def box450 : List (Fin 29) := [4,8,11,14,17,20,25]
private noncomputable def box451 : List (Fin 29) := [1,8,13,16,20,23,26]
private noncomputable def box452 : List (Fin 29) := [1,6,12,17,20,25,26]
private noncomputable def box453 : List (Fin 29) := [1,13,16,17,18,22,26]
private noncomputable def box454 : List (Fin 29) := [4,6,8,16,17,23,26]
private noncomputable def box455 : List (Fin 29) := [4,6,11,13,18,22,25]
private noncomputable def box456 : List (Fin 29) := [4,8,13,16,18,20,23]
private noncomputable def box457 : List (Fin 29) := [1,9,14,17,20,23,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(203,box16),(203,box448),(29,box449),(29,box450),(87,box451),(29,box452),(58,box453),(29,box454),(116,box455),(29,box456),(29,box457)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box458 : List (Fin 29) := [1,8,11,15,17,18,23]
private noncomputable def pos67 := box458 :: pos65
private noncomputable def neg67 := box458 :: neg0
private noncomputable def mask67 := fullMask 1 box458 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box458 ||| a) eq65
private noncomputable def box459 : List (Fin 29) := [2,5,12,15,16,26,27]
private noncomputable def box460 : List (Fin 29) := [3,4,7,15,19,24,28]
private noncomputable def box461 : List (Fin 29) := [2,4,7,14,20,26,28]
private noncomputable def box462 : List (Fin 29) := [4,6,9,13,16,24,26]
private noncomputable def box463 : List (Fin 29) := [6,7,11,12,16,22,25]
private noncomputable def box464 : List (Fin 29) := [2,6,9,13,19,22,28]
private noncomputable def box465 : List (Fin 29) := [5,7,10,13,16,20,26]
private noncomputable def box466 : List (Fin 29) := [4,5,10,12,16,22,28]
private noncomputable def box467 : List (Fin 29) := [2,5,12,16,20,22,26]
private noncomputable def box468 : List (Fin 29) := [2,5,7,13,20,25,28]
private noncomputable def box469 : List (Fin 29) := [4,6,9,16,19,21,25]
private noncomputable def box470 : List (Fin 29) := [4,6,9,12,19,22,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(29,box459),(986,box16),(1044,box458),(29,box460),(116,box461),(87,box462),(29,box463),(174,box464),(29,box17),(232,box465),(58,box466),(58,box467),(609,box468),(232,box469),(493,box470)] [] 1015
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box471 : List (Fin 29) := [1,4,11,13,17,22,25]
private noncomputable def pos69 := box471 :: pos67
private noncomputable def neg69 := box471 :: neg0
private noncomputable def mask69 := fullMask 1 box471 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box471 ||| a) eq67
private noncomputable def box472 : List (Fin 29) := [3,7,9,12,19,20,28]
private noncomputable def box473 : List (Fin 29) := [2,5,8,13,19,24,28]
private noncomputable def box474 : List (Fin 29) := [3,7,9,12,16,21,28]
private noncomputable def box475 : List (Fin 29) := [5,8,9,14,16,20,26]
private noncomputable def box476 : List (Fin 29) := [6,7,8,15,19,20,26]
private noncomputable def box477 : List (Fin 29) := [2,6,9,15,19,21,28]
private noncomputable def box478 : List (Fin 29) := [2,7,9,15,18,24,26]
private noncomputable def box479 : List (Fin 29) := [3,7,9,14,18,20,27]
private noncomputable def box480 : List (Fin 29) := [2,6,7,14,20,23,28]
private noncomputable def box481 : List (Fin 29) := [2,6,8,16,19,23,27]
private noncomputable def box482 : List (Fin 29) := [3,6,9,15,19,21,26]
private noncomputable def box483 : List (Fin 29) := [3,6,10,16,19,20,26]
private noncomputable def box484 : List (Fin 29) := [2,7,8,10,19,26,28]
private noncomputable def box485 : List (Fin 29) := [5,8,10,12,16,20,26]
private noncomputable def box486 : List (Fin 29) := [3,7,8,10,19,23,28]
private noncomputable def box487 : List (Fin 29) := [5,7,9,15,18,21,24]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(1885,box16),(3654,box471),(464,box472),(58,box473),(348,box474),(145,box475),(580,box476),(1769,box17),(638,box477),(1102,box478),(174,box479),(174,box480),(1595,box481),(174,box482),(493,box483),(87,box484),(1073,box485),(116,box486),(609,box487)] [] 3654
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box488 : List (Fin 29) := [1,2,6,16,19,23,28]
private noncomputable def pos71 := box488 :: pos69
private noncomputable def neg71 := box488 :: neg0
private noncomputable def mask71 : Nat := unionDigits% 29 1 1 mask55 [1,2,9,12,16,22,28] [2,6,7,13,16,20,25] [1,2,6,13,17,24,27] [4,7,8,12,13,19,22] [2,5,7,9,12,19,28] [1,8,11,15,17,18,23] [1,4,11,13,17,22,25] [1,2,6,16,19,23,28]
private theorem cached71 : fullMask 1 box488 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box488 ||| a) eq69).trans cached71
private noncomputable def box489 : List (Fin 29) := [4,8,12,14,17,18,26]
private noncomputable def box490 : List (Fin 29) := [4,7,10,13,15,22,26]
private noncomputable def box491 : List (Fin 29) := [6,9,11,15,18,20,22]
private noncomputable def box492 : List (Fin 29) := [5,6,9,12,18,21,26]
private noncomputable def box493 : List (Fin 29) := [5,7,9,13,17,22,25]
private noncomputable def box494 : List (Fin 29) := [5,8,10,12,18,20,25]
private noncomputable def box495 : List (Fin 29) := [5,9,11,13,15,20,25]
private noncomputable def box496 : List (Fin 29) := [7,8,9,14,15,20,26]
private noncomputable def box497 : List (Fin 29) := [4,6,9,15,18,20,26]
private noncomputable def box498 : List (Fin 29) := [4,8,11,13,17,20,25]
private noncomputable def box499 : List (Fin 29) := [5,8,12,15,18,21,22]
private noncomputable def box500 : List (Fin 29) := [3,7,10,12,17,22,26]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(116,box489),(406,box16),(58,box490),(29,box491),(406,box488),(145,box492),(87,box493),(58,box494),(87,box495),(29,box496),(29,box497),(174,box498),(29,box499),(29,box500)] [] 406
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box501 : List (Fin 29) := [1,2,4,12,20,26,28]
private noncomputable def pos73 := box501 :: pos71
private noncomputable def neg73 := box501 :: neg0
private noncomputable def mask73 := fullMask 1 box501 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box501 ||| a) eq71
private noncomputable def box502 : List (Fin 29) := [4,7,9,13,17,22,25]
private noncomputable def box503 : List (Fin 29) := [5,6,9,13,17,23,25]
private noncomputable def box504 : List (Fin 29) := [5,7,9,13,16,22,25]
private noncomputable def box505 : List (Fin 29) := [3,6,9,15,18,23,25]
private noncomputable def box506 : List (Fin 29) := [5,8,12,15,18,19,23]
private noncomputable def box507 : List (Fin 29) := [6,8,13,17,18,19,22]
private noncomputable def box508 : List (Fin 29) := [7,8,13,15,16,19,23]
private noncomputable def box509 : List (Fin 29) := [6,9,11,15,17,18,24]
private noncomputable def box510 : List (Fin 29) := [5,9,11,16,17,19,23]
private noncomputable def box511 : List (Fin 29) := [1,8,13,16,18,22,27]
private noncomputable def box512 : List (Fin 29) := [6,7,8,14,17,22,25]
private noncomputable def box513 : List (Fin 29) := [6,7,8,13,18,22,25]
private noncomputable def box514 : List (Fin 29) := [5,8,11,14,17,20,23]
private noncomputable def box515 : List (Fin 29) := [7,8,11,13,17,18,25]
private noncomputable def box516 : List (Fin 29) := [6,8,11,15,18,21,22]
private noncomputable def box517 : List (Fin 29) := [6,7,11,14,16,19,25]
private noncomputable def box518 : List (Fin 29) := [2,7,10,15,18,22,26]
private noncomputable def box519 : List (Fin 29) := [6,8,9,14,18,22,23]
private noncomputable def box520 : List (Fin 29) := [5,6,13,15,17,22,23]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(2349,box16),(2349,box501),(87,box502),(58,box503),(638,box504),(87,box17),(87,box505),(406,box506),(319,box507),(58,box508),(87,box509),(986,box510),(87,box511),(203,box512),(261,box513),(87,box514),(435,box515),(87,box516),(667,box517),(87,box518),(493,box519),(174,box520)] [] 2436
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box521 : List (Fin 29) := [2,4,8,16,17,20,26]
private noncomputable def pos75 := box521 :: pos73
private noncomputable def neg75 := box521 :: neg0
private noncomputable def mask75 := fullMask 1 box521 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box521 ||| a) eq73
private noncomputable def box522 : List (Fin 29) := [1,6,9,13,19,25,28]
private noncomputable def box523 : List (Fin 29) := [1,6,9,15,20,23,28]
private noncomputable def box524 : List (Fin 29) := [5,9,12,13,18,19,23]
private noncomputable def box525 : List (Fin 29) := [5,7,12,13,17,21,23]
private noncomputable def box526 : List (Fin 29) := [1,6,12,15,19,23,27]
private noncomputable def box527 : List (Fin 29) := [7,9,11,12,16,22,23]
private noncomputable def box528 : List (Fin 29) := [5,7,9,14,15,22,25]
private noncomputable def box529 : List (Fin 29) := [4,8,10,13,15,22,25]
private noncomputable def box530 : List (Fin 29) := [6,7,11,13,19,20,23]
private noncomputable def box531 : List (Fin 29) := [3,7,12,13,16,22,25]
private noncomputable def box532 : List (Fin 29) := [2,7,11,13,19,22,26]
private noncomputable def box533 : List (Fin 29) := [3,7,10,12,19,22,25]
private noncomputable def box534 : List (Fin 29) := [6,7,11,13,15,22,24]
private noncomputable def box535 : List (Fin 29) := [1,7,9,13,19,24,28]
private noncomputable def box536 : List (Fin 29) := [5,7,10,12,15,22,25]
private noncomputable def box537 : List (Fin 29) := [1,7,11,15,18,22,28]
private noncomputable def box538 : List (Fin 29) := [5,6,9,12,18,22,25]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(1131,box522),(261,box523),(2668,box16),(3074,box521),(609,box524),(174,box525),(1102,box17),(580,box526),(145,box527),(203,box528),(174,box529),(377,box530),(29,box531),(174,box532),(87,box533),(464,box354),(290,box534),(290,box535),(551,box536),(464,box537),(609,box538)] [] 3248
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box539 : List (Fin 29) := [1,5,7,9,18,24,28]
private noncomputable def pos77 := box539 :: pos75
private noncomputable def neg77 := box539 :: neg0
private noncomputable def mask77 := fullMask 1 box539 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box539 ||| a) eq75
private noncomputable def box540 : List (Fin 29) := [2,6,12,15,17,22,26]
private noncomputable def box541 : List (Fin 29) := [4,6,10,13,16,20,26]
private noncomputable def box542 : List (Fin 29) := [2,8,11,15,17,21,26]
private noncomputable def box543 : List (Fin 29) := [2,8,12,13,18,21,26]
private noncomputable def box544 : List (Fin 29) := [1,6,13,15,19,22,27]
private noncomputable def box545 : List (Fin 29) := [4,8,13,14,17,19,23]
private noncomputable def box546 : List (Fin 29) := [4,8,12,15,17,19,23]
private noncomputable def box547 : List (Fin 29) := [2,6,10,16,20,22,25]
private noncomputable def box548 : List (Fin 29) := [2,9,12,16,20,22,23]
private noncomputable def box549 : List (Fin 29) := [3,8,10,13,16,20,26]
private noncomputable def box550 : List (Fin 29) := [2,7,11,13,18,22,26]
private noncomputable def box551 : List (Fin 29) := [2,8,12,17,20,22,23]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(348,box539),(348,box16),(58,box17),(87,box540),(145,box541),(29,box542),(29,box543),(58,box544),(58,box545),(203,box546),(116,box547),(58,box548),(58,box549),(58,box550),(29,box551)] [] 406
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box552 : List (Fin 29) := [1,7,12,15,16,19,28]
private noncomputable def pos79 := box552 :: pos77
private noncomputable def neg79 := box552 :: neg0
private noncomputable def mask79 := fullMask 1 box552 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box552 ||| a) eq77
private noncomputable def box553 : List (Fin 29) := [2,4,11,16,20,22,26]
private noncomputable def box554 : List (Fin 29) := [4,6,9,11,17,22,25]
private noncomputable def box555 : List (Fin 29) := [1,5,9,16,20,24,27]
private noncomputable def box556 : List (Fin 29) := [1,5,9,13,20,24,28]
private noncomputable def box557 : List (Fin 29) := [3,8,10,14,17,20,24]
private noncomputable def box558 : List (Fin 29) := [2,6,8,13,16,23,28]
private noncomputable def box559 : List (Fin 29) := [2,6,8,15,19,23,26]
private noncomputable def box560 : List (Fin 29) := [4,6,8,13,18,20,26]
private noncomputable def box561 : List (Fin 29) := [4,5,8,14,18,22,25]
private noncomputable def box562 : List (Fin 29) := [2,5,8,13,20,23,27]
private noncomputable def box563 : List (Fin 29) := [2,5,10,13,19,23,26]
private noncomputable def box564 : List (Fin 29) := [4,7,10,13,18,20,23]
private noncomputable def box565 : List (Fin 29) := [2,7,9,15,20,22,25]
private noncomputable def box566 : List (Fin 29) := [3,5,9,13,18,21,26]
private noncomputable def box567 : List (Fin 29) := [2,6,9,12,20,23,26]
private noncomputable def box568 : List (Fin 29) := [2,8,9,17,20,21,25]
private noncomputable def box569 : List (Fin 29) := [2,5,9,17,19,22,26]
private noncomputable def box570 : List (Fin 29) := [2,6,11,14,18,23,25]
private noncomputable def box571 : List (Fin 29) := [5,6,8,11,18,22,25]
private noncomputable def box572 : List (Fin 29) := [2,8,11,15,17,23,24]
private noncomputable def box573 : List (Fin 29) := [1,5,12,17,20,23,26]
private noncomputable def box574 : List (Fin 29) := [4,6,8,12,18,22,25]
private noncomputable def box575 : List (Fin 29) := [2,8,11,13,17,23,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(2639,box553),(10324,box554),(2668,box555),(1102,box556),(4205,box17),(25027,box16),(174,box557),(2958,box558),(1247,box559),(20967,box552),(8497,box560),(1566,box561),(1537,box562),(290,box563),(3741,box564),(2900,box565),(4031,box566),(1305,box567),(174,box568),(6728,box569),(2117,box570),(2610,box571),(261,box572),(4495,box573),(2465,box574),(7076,box575)] [] 29232
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box576 : List (Fin 29) := [1,6,9,17,21,22,25]
private noncomputable def box577 : List (Fin 29) := [1,6,9,14,18,25,26]
private noncomputable def box578 : List (Fin 29) := [2,5,9,12,19,20,28]
private noncomputable def box579 : List (Fin 29) := [2,5,9,13,16,23,26]
private noncomputable def box580 : List (Fin 29) := [0,6,11,17,20,22,28]
private noncomputable def box581 : List (Fin 29) := [0,6,12,15,22,25,26]
private noncomputable def box582 : List (Fin 29) := [0,6,12,17,19,22,28]
private noncomputable def box583 : List (Fin 29) := [0,6,8,14,23,24,28]
private noncomputable def box584 : List (Fin 29) := [3,4,10,14,18,20,25]
private noncomputable def box585 : List (Fin 29) := [2,4,13,15,18,21,25]
private noncomputable def box586 : List (Fin 29) := [3,4,13,14,18,19,25]
private noncomputable def box587 : List (Fin 29) := [2,4,14,16,18,21,24]
private noncomputable def box588 : List (Fin 29) := [4,7,8,11,16,17,27]
private noncomputable def box589 : List (Fin 29) := [5,7,8,11,12,19,28]
private noncomputable def box590 : List (Fin 29) := [1,8,13,14,19,20,27]
private noncomputable def box591 : List (Fin 29) := [1,11,13,15,19,21,23]
private noncomputable def box592 : List (Fin 29) := [1,5,13,16,20,23,24]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(696,box576),(261,box577),(116,box578),(725,box579),(435,box580),(58,box581),(29,box582),(58,box583),(493,box584),(203,box585),(87,box586),(377,box587),(261,box588),(783,box589),(319,box590),(87,box591),(58,box592),(841,box16)] [] 1421
private theorem checked81 : leaf81.checkCount tally 6 376740 mask79 pos79 neg0 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq79 checked81
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box552 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box539 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box521 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box501 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box488 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box471 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box458 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box448 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box442 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box426 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box421 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box409 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box397 (by decide) ok57 ok56
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box77 (by decide) ok55 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box69 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box61 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box48 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box39 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box27 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok3 ok2
private noncomputable def box593 : List (Fin 29) := [1,5,9,13,17,20,25]
private noncomputable def pos82 := box593 :: pos0
private noncomputable def neg82 := box593 :: seedNeg
private noncomputable def mask82 := fullMask 1 box593 ||| mask0
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box593 ||| a) eq0
private noncomputable def box594 : List (Fin 29) := [4,7,8,12,18,22,28]
private noncomputable def box595 : List (Fin 29) := [4,7,11,15,16,19,28]
private noncomputable def box596 : List (Fin 29) := [6,8,11,15,19,22,23]
private noncomputable def box597 : List (Fin 29) := [2,7,12,15,16,22,28]
private noncomputable def box598 : List (Fin 29) := [4,7,8,15,18,23,26]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(203,box16),(377,box593),(116,box594),(58,box595),(29,box596),(29,box597),(29,box598)] [] 203
private theorem checked83 : leaf83.checkCount tally 6 376740 mask0 pos0 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos0 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq0 checked83
private noncomputable def box599 : List (Fin 29) := [0,4,5,16,21,25,27]
private noncomputable def pos84 := box599 :: pos82
private noncomputable def neg84 := box599 :: seedNeg
private noncomputable def mask84 := fullMask 1 box599 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box599 ||| a) eq82
private noncomputable def box600 : List (Fin 29) := [1,7,9,12,14,22,24]
private noncomputable def pos85 := box600 :: pos82
private noncomputable def neg85 := box600 :: neg84
private noncomputable def mask85 := fullMask 1 box600 ||| mask82
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box600 ||| a) eq82
private noncomputable def box601 : List (Fin 29) := [3,6,11,15,17,20,28]
private noncomputable def box602 : List (Fin 29) := [3,6,10,14,19,20,28]
private noncomputable def box603 : List (Fin 29) := [2,11,14,17,18,19,28]
private noncomputable def box604 : List (Fin 29) := [6,8,14,16,19,20,23]
private noncomputable def box605 : List (Fin 29) := [2,6,13,15,19,23,26]
private noncomputable def box606 : List (Fin 29) := [3,8,11,16,18,20,26]
private noncomputable def box607 : List (Fin 29) := [3,10,11,13,18,19,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(203,box599),(348,box600),(116,box601),(29,box602),(29,box603),(29,box604),(29,box605),(29,box606),(29,box607)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask82 pos82 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos82 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq82 checked86
private noncomputable def box608 : List (Fin 29) := [1,8,11,14,17,19,23]
private noncomputable def pos87 := box608 :: pos85
private noncomputable def neg87 := box608 :: neg84
private noncomputable def mask87 := fullMask 1 box608 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box608 ||| a) eq85
private noncomputable def box609 : List (Fin 29) := [2,7,10,13,17,25,27]
private noncomputable def box610 : List (Fin 29) := [2,7,10,12,21,22,28]
private noncomputable def box611 : List (Fin 29) := [5,9,10,12,16,20,27]
private noncomputable def box612 : List (Fin 29) := [3,6,11,12,15,24,28]
private noncomputable def box613 : List (Fin 29) := [3,7,10,13,18,20,28]
private noncomputable def box614 : List (Fin 29) := [2,6,7,13,20,26,28]
private noncomputable def box615 : List (Fin 29) := [3,6,9,10,20,24,28]
private noncomputable def box616 : List (Fin 29) := [3,7,9,13,15,24,28]
private noncomputable def box617 : List (Fin 29) := [4,6,10,13,18,22,26]
private noncomputable def box618 : List (Fin 29) := [5,7,9,12,18,22,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(174,box609),(87,box610),(4553,box599),(29,box611),(8294,box608),(1189,box612),(638,box613),(2001,box614),(116,box615),(783,box616),(2552,box16),(1682,box617),(1595,box618)] [(261,box0),(1566,box17)] 5278
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box619 : List (Fin 29) := [2,8,11,13,15,19,20]
private noncomputable def pos89 := box619 :: pos87
private noncomputable def neg89 := box619 :: neg84
private noncomputable def mask89 := fullMask 1 box619 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box619 ||| a) eq87
private noncomputable def box620 : List (Fin 29) := [1,6,12,18,21,22,28]
private noncomputable def box621 : List (Fin 29) := [4,8,9,12,17,23,26]
private noncomputable def box622 : List (Fin 29) := [6,7,10,15,17,23,24]
private noncomputable def box623 : List (Fin 29) := [6,7,10,11,17,23,26]
private noncomputable def box624 : List (Fin 29) := [5,6,10,12,18,22,26]
private noncomputable def box625 : List (Fin 29) := [1,7,11,17,18,24,28]
private noncomputable def box626 : List (Fin 29) := [3,7,9,14,18,23,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(29,box620),(116,box16),(203,box619),(58,box621),(203,box599),(29,box622),(29,box623),(29,box624),(58,box625),(87,box626)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box627 : List (Fin 29) := [4,5,8,11,13,18,23]
private noncomputable def pos91 := box627 :: pos89
private noncomputable def neg91 := box627 :: neg84
private noncomputable def mask91 := fullMask 1 box627 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box627 ||| a) eq89
private noncomputable def box628 : List (Fin 29) := [2,9,13,16,17,22,26]
private noncomputable def box629 : List (Fin 29) := [1,7,9,15,19,25,28]
private noncomputable def box630 : List (Fin 29) := [2,7,11,16,19,22,26]
private noncomputable def box631 : List (Fin 29) := [2,7,12,16,17,24,26]
private noncomputable def box632 : List (Fin 29) := [1,9,12,16,20,25,26]
private noncomputable def box633 : List (Fin 29) := [2,7,12,15,19,20,28]
private noncomputable def box634 : List (Fin 29) := [1,6,14,16,20,22,28]
private noncomputable def box635 : List (Fin 29) := [2,6,9,17,19,25,26]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(203,box16),(232,box627),(29,box628),(58,box629),(58,box630),(29,box631),(58,box632),(58,box633),(29,box599),(87,box634),(29,box635)] [(29,box17)] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box636 : List (Fin 29) := [2,6,9,12,17,20,23]
private noncomputable def pos93 := box636 :: pos91
private noncomputable def neg93 := box636 :: neg84
private noncomputable def mask93 := fullMask 1 box636 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box636 ||| a) eq91
private noncomputable def box637 : List (Fin 29) := [3,6,9,15,17,24,26]
private noncomputable def box638 : List (Fin 29) := [5,8,10,15,17,19,26]
private noncomputable def box639 : List (Fin 29) := [6,8,11,14,16,19,26]
private noncomputable def box640 : List (Fin 29) := [4,8,11,14,15,22,26]
private noncomputable def box641 : List (Fin 29) := [1,4,12,15,19,26,28]
private noncomputable def box642 : List (Fin 29) := [1,8,13,15,19,22,28]
private noncomputable def box643 : List (Fin 29) := [1,8,11,13,18,25,28]
private noncomputable def box644 : List (Fin 29) := [1,8,10,12,19,26,28]
private noncomputable def box645 : List (Fin 29) := [1,7,10,14,18,25,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(29,box637),(203,box16),(580,box636),(87,box638),(290,box599),(116,box639),(58,box640),(87,box641),(87,box642),(29,box643),(29,box644),(87,box645)] [] 406
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box646 : List (Fin 29) := [1,2,6,9,16,24,28]
private noncomputable def pos95 := box646 :: pos93
private noncomputable def neg95 := box646 :: neg84
private noncomputable def mask95 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,18,23,28] [1,5,9,13,17,20,25] [1,7,9,12,14,22,24] [1,8,11,14,17,19,23] [2,8,11,13,15,19,20] [4,5,8,11,13,18,23] [2,6,9,12,17,20,23] [1,2,6,9,16,24,28]
private theorem cached95 : fullMask 1 box646 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box646 ||| a) eq93).trans cached95
private noncomputable def box647 : List (Fin 29) := [5,8,12,14,19,22,23]
private noncomputable def box648 : List (Fin 29) := [4,8,13,15,19,22,23]
private noncomputable def box649 : List (Fin 29) := [4,10,11,12,19,20,26]
private noncomputable def box650 : List (Fin 29) := [5,7,11,14,18,19,26]
private noncomputable def box651 : List (Fin 29) := [5,7,10,13,18,20,26]
private noncomputable def box652 : List (Fin 29) := [3,8,11,13,18,21,26]
private noncomputable def box653 : List (Fin 29) := [7,9,12,15,18,20,23]
private noncomputable def box654 : List (Fin 29) := [7,11,12,15,17,20,23]
private noncomputable def box655 : List (Fin 29) := [7,12,13,16,18,20,22]
private noncomputable def box656 : List (Fin 29) := [3,8,12,15,17,20,26]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(116,box16),(203,box646),(29,box647),(87,box648),(29,box649),(87,box599),(58,box650),(29,box651),(58,box652),(29,box653),(58,box654),(29,box655),(29,box656)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def pos97 := box69 :: pos95
private noncomputable def neg97 := box69 :: neg84
private noncomputable def mask97 := fullMask 1 box69 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box69 ||| a) eq95
private noncomputable def box657 : List (Fin 29) := [2,6,10,13,18,22,28]
private noncomputable def box658 : List (Fin 29) := [5,10,13,16,17,20,23]
private noncomputable def box659 : List (Fin 29) := [2,6,9,14,17,23,28]
private noncomputable def box660 : List (Fin 29) := [2,8,11,14,18,20,28]
private noncomputable def box661 : List (Fin 29) := [6,9,11,13,16,20,25]
private noncomputable def box662 : List (Fin 29) := [8,9,12,15,17,18,25]
private noncomputable def box663 : List (Fin 29) := [8,10,13,15,16,18,25]
private noncomputable def box664 : List (Fin 29) := [2,8,11,12,17,22,28]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(116,box16),(203,box69),(87,box155),(29,box657),(29,box658),(116,box659),(87,box599),(29,box660),(58,box661),(29,box662),(29,box663),(29,box664)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box665 : List (Fin 29) := [5,7,11,12,14,17,19]
private noncomputable def pos99 := box665 :: pos97
private noncomputable def neg99 := box665 :: neg84
private noncomputable def mask99 := fullMask 1 box665 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box665 ||| a) eq97
private noncomputable def box666 : List (Fin 29) := [2,4,13,18,20,23,26]
private noncomputable def box667 : List (Fin 29) := [1,9,11,18,20,23,26]
private noncomputable def box668 : List (Fin 29) := [1,3,9,18,21,26,28]
private noncomputable def box669 : List (Fin 29) := [2,7,9,13,17,23,28]
private noncomputable def box670 : List (Fin 29) := [1,6,8,18,22,23,28]
private noncomputable def box671 : List (Fin 29) := [2,6,10,15,19,23,26]
private noncomputable def box672 : List (Fin 29) := [2,8,13,15,18,23,25]
private noncomputable def box673 : List (Fin 29) := [2,6,9,15,20,24,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(174,box16),(232,box665),(29,box666),(174,box599),(58,box667),(29,box668),(87,box669),(29,box451),(29,box670),(29,box671),(29,box672),(29,box673)] [(87,box17)] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box674 : List (Fin 29) := [4,6,8,12,16,19,22]
private noncomputable def pos101 := box674 :: pos99
private noncomputable def neg101 := box674 :: neg84
private noncomputable def mask101 := fullMask 1 box674 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box674 ||| a) eq99
private noncomputable def box675 : List (Fin 29) := [1,2,13,17,25,26,28]
private noncomputable def box676 : List (Fin 29) := [1,9,13,15,20,23,26]
private noncomputable def box677 : List (Fin 29) := [2,7,10,17,18,22,26]
private noncomputable def box678 : List (Fin 29) := [2,6,10,14,18,25,26]
private noncomputable def box679 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box680 : List (Fin 29) := [1,5,8,15,20,25,28]
private noncomputable def box681 : List (Fin 29) := [1,5,10,15,18,25,28]
private noncomputable def box682 : List (Fin 29) := [2,7,11,14,18,20,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(203,box16),(290,box674),(58,box675),(29,box676),(58,box677),(29,box678),(29,box679),(58,box680),(58,box681),(29,box682)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box683 : List (Fin 29) := [0,1,7,13,19,25,28]
private noncomputable def pos103 := box683 :: pos101
private noncomputable def neg103 := box683 :: neg84
private noncomputable def mask103 := fullMask 1 box683 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box683 ||| a) eq101
private noncomputable def box684 : List (Fin 29) := [5,8,11,14,18,20,24]
private noncomputable def box685 : List (Fin 29) := [2,4,10,14,20,23,27]
private noncomputable def box686 : List (Fin 29) := [3,9,11,13,15,22,26]
private noncomputable def box687 : List (Fin 29) := [3,9,11,15,17,23,24]
private noncomputable def box688 : List (Fin 29) := [2,7,11,16,17,22,26]
private noncomputable def box689 : List (Fin 29) := [2,6,10,15,17,22,27]
private noncomputable def box690 : List (Fin 29) := [4,6,11,12,17,22,26]
private noncomputable def box691 : List (Fin 29) := [3,6,9,11,18,21,28]
private noncomputable def box692 : List (Fin 29) := [4,8,12,16,18,21,23]
private noncomputable def box693 : List (Fin 29) := [3,6,9,16,18,21,26]
private noncomputable def box694 : List (Fin 29) := [4,6,10,12,16,21,27]
private noncomputable def box695 : List (Fin 29) := [3,5,10,12,17,23,27]
private noncomputable def box696 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box697 : List (Fin 29) := [2,5,10,16,21,22,26]
private noncomputable def box698 : List (Fin 29) := [2,5,10,14,21,23,26]
private noncomputable def box699 : List (Fin 29) := [2,5,9,15,21,23,26]
private noncomputable def box700 : List (Fin 29) := [3,5,9,14,16,23,27]
private noncomputable def box701 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box702 : List (Fin 29) := [3,6,11,15,18,20,26]
private noncomputable def box703 : List (Fin 29) := [4,9,12,15,17,20,24]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(4698,box683),(2175,box684),(203,box685),(145,box686),(377,box687),(464,box688),(725,box689),(1276,box690),(493,box691),(1972,box692),(203,box693),(29,box694),(638,box695),(928,box16),(1276,box696),(377,box697),(87,box698),(174,box699),(1218,box700),(522,box701),(261,box702),(783,box703)] [(435,box0),(928,box17)] 4263
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box704 : List (Fin 29) := [2,7,9,11,13,20,26]
private noncomputable def pos105 := box704 :: pos103
private noncomputable def neg105 := box704 :: neg84
private noncomputable def mask105 := fullMask 1 box704 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box704 ||| a) eq103
private noncomputable def box705 : List (Fin 29) := [3,6,12,15,17,22,25]
private noncomputable def box706 : List (Fin 29) := [1,5,10,17,19,23,28]
private noncomputable def box707 : List (Fin 29) := [6,8,12,15,17,19,24]
private noncomputable def box708 : List (Fin 29) := [1,6,13,15,18,22,28]
private noncomputable def box709 : List (Fin 29) := [4,7,12,16,18,22,23]
private noncomputable def box710 : List (Fin 29) := [3,8,11,14,18,22,24]
private noncomputable def box711 : List (Fin 29) := [4,6,8,16,18,23,25]
private noncomputable def box712 : List (Fin 29) := [4,8,12,15,17,19,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(116,box16),(203,box704),(29,box705),(87,box599),(116,box706),(29,box707),(87,box708),(29,box709),(58,box710),(58,box711),(29,box712)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box713 : List (Fin 29) := [2,5,8,11,14,19,28]
private noncomputable def pos107 := box713 :: pos105
private noncomputable def neg107 := box713 :: neg84
private noncomputable def mask107 := fullMask 1 box713 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box713 ||| a) eq105
private noncomputable def box714 : List (Fin 29) := [4,9,12,13,18,20,24]
private noncomputable def box715 : List (Fin 29) := [1,10,13,16,18,22,26]
private noncomputable def box716 : List (Fin 29) := [1,9,13,17,20,22,25]
private noncomputable def box717 : List (Fin 29) := [3,6,10,12,18,23,26]
private noncomputable def box718 : List (Fin 29) := [3,7,12,15,17,22,24]
private noncomputable def box719 : List (Fin 29) := [4,7,9,15,17,20,26]
private noncomputable def box720 : List (Fin 29) := [1,9,13,15,18,23,26]
private noncomputable def box721 : List (Fin 29) := [1,7,12,15,20,23,26]
private noncomputable def box722 : List (Fin 29) := [6,9,10,13,18,22,23]
private noncomputable def box723 : List (Fin 29) := [4,7,10,13,18,23,24]
private noncomputable def box724 : List (Fin 29) := [3,6,9,16,18,22,25]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(203,box713),(116,box599),(87,box16),(29,box714),(29,box715),(58,box716),(29,box717),(58,box718),(29,box719),(29,box720),(87,box721),(29,box722),(29,box723),(29,box724)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box725 : List (Fin 29) := [6,9,10,13,15,18,20]
private noncomputable def pos109 := box725 :: pos107
private noncomputable def neg109 := box725 :: neg84
private noncomputable def mask109 := fullMask 1 box725 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box725 ||| a) eq107
private noncomputable def box726 : List (Fin 29) := [3,7,8,12,18,23,26]
private noncomputable def box727 : List (Fin 29) := [2,7,10,12,16,22,28]
private noncomputable def box728 : List (Fin 29) := [2,7,12,14,17,23,25]
private noncomputable def box729 : List (Fin 29) := [1,4,8,14,22,24,28]
private noncomputable def box730 : List (Fin 29) := [1,8,11,17,19,22,26]
private noncomputable def box731 : List (Fin 29) := [1,3,12,16,19,24,28]
private noncomputable def box732 : List (Fin 29) := [1,6,7,17,19,24,28]
private noncomputable def box733 : List (Fin 29) := [2,5,7,14,20,22,28]
private noncomputable def box734 : List (Fin 29) := [2,5,7,15,19,22,28]
private noncomputable def box735 : List (Fin 29) := [1,3,9,12,23,26,28]
private noncomputable def box736 : List (Fin 29) := [2,4,9,12,20,23,28]
private noncomputable def box737 : List (Fin 29) := [1,3,8,13,22,26,28]
private noncomputable def box738 : List (Fin 29) := [2,5,8,17,19,23,26]
private noncomputable def box739 : List (Fin 29) := [2,7,10,12,19,23,26]
private noncomputable def box740 : List (Fin 29) := [2,6,11,15,17,22,26]
private noncomputable def box741 : List (Fin 29) := [3,5,7,11,17,24,28]
private noncomputable def box742 : List (Fin 29) := [2,7,9,12,19,24,26]
private noncomputable def box743 : List (Fin 29) := [3,5,7,12,19,22,28]
private noncomputable def box744 : List (Fin 29) := [1,3,8,16,23,24,28]
private noncomputable def box745 : List (Fin 29) := [2,7,9,17,19,22,25]
private noncomputable def box746 : List (Fin 29) := [1,7,8,11,20,25,28]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(13166,box725),(10092,box599),(2146,box726),(377,box727),(4205,box728),(3190,box729),(4669,box730),(5220,box16),(3422,box731),(174,box732),(1392,box733),(174,box734),(203,box735),(725,box736),(841,box737),(1653,box738),(3596,box739),(667,box740),(290,box741),(232,box742),(406,box743),(1479,box744),(986,box745),(29,box746)] [(1305,box0)] 14007
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box747 : List (Fin 29) := [2,6,12,13,18,20,25]
private noncomputable def pos111 := box747 :: pos109
private noncomputable def neg111 := box747 :: neg84
private noncomputable def mask111 : Nat := unionDigits% 29 1 1 mask95 [1,3,7,12,19,22,26] [5,7,11,12,14,17,19] [4,6,8,12,16,19,22] [0,1,7,13,19,25,28] [2,7,9,11,13,20,26] [2,5,8,11,14,19,28] [6,9,10,13,15,18,20] [2,6,12,13,18,20,25]
private theorem cached111 : fullMask 1 box747 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box747 ||| a) eq109).trans cached111
private noncomputable def box748 : List (Fin 29) := [1,7,8,12,19,24,28]
private noncomputable def box749 : List (Fin 29) := [1,8,11,13,17,22,28]
private noncomputable def box750 : List (Fin 29) := [2,6,8,13,17,22,28]
private noncomputable def box751 : List (Fin 29) := [1,6,10,16,19,23,26]
private noncomputable def box752 : List (Fin 29) := [4,7,9,16,18,22,23]
private noncomputable def box753 : List (Fin 29) := [1,7,10,15,18,21,28]
private noncomputable def box754 : List (Fin 29) := [1,6,9,15,19,22,28]
private noncomputable def box755 : List (Fin 29) := [3,7,9,15,17,18,28]
private noncomputable def box756 : List (Fin 29) := [2,7,9,11,18,22,28]
private noncomputable def box757 : List (Fin 29) := [4,7,9,11,17,19,28]
private noncomputable def box758 : List (Fin 29) := [1,5,9,14,19,23,28]
private noncomputable def box759 : List (Fin 29) := [2,5,11,15,17,22,26]
private noncomputable def box760 : List (Fin 29) := [3,8,9,11,17,22,26]
private noncomputable def box761 : List (Fin 29) := [3,6,9,12,16,23,26]
private noncomputable def box762 : List (Fin 29) := [4,8,9,15,16,19,26]
private noncomputable def box763 : List (Fin 29) := [4,6,8,13,15,23,26]
private noncomputable def box764 : List (Fin 29) := [1,5,11,15,17,23,28]
private noncomputable def box765 : List (Fin 29) := [5,7,11,16,17,20,23]
private noncomputable def box766 : List (Fin 29) := [4,7,13,15,17,20,23]
private noncomputable def box767 : List (Fin 29) := [4,7,8,11,15,21,28]
private noncomputable def box768 : List (Fin 29) := [4,7,11,13,15,20,26]
private noncomputable def box769 : List (Fin 29) := [1,7,11,14,16,23,28]
private noncomputable def box770 : List (Fin 29) := [5,7,11,14,16,20,24]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(1218,box748),(1247,box599),(3219,box16),(319,box749),(29,box750),(3219,box747),(754,box751),(667,box752),(493,box753),(145,box754),(29,box755),(58,box756),(232,box757),(1102,box758),(1160,box759),(1189,box760),(29,box761),(1015,box762),(290,box763),(319,box764),(609,box765),(580,box766),(406,box767),(29,box768),(116,box769),(29,box770)] [] 4466
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box771 : List (Fin 29) := [1,7,9,13,19,22,27]
private noncomputable def box772 : List (Fin 29) := [1,7,8,17,20,23,25]
private noncomputable def box773 : List (Fin 29) := [1,7,10,13,19,23,26]
private noncomputable def box774 : List (Fin 29) := [2,6,10,14,19,23,24]
private noncomputable def box775 : List (Fin 29) := [7,10,11,14,17,18,22]
private noncomputable def box776 : List (Fin 29) := [0,6,11,17,20,23,28]
private noncomputable def box777 : List (Fin 29) := [0,6,12,15,19,26,27]
private noncomputable def box778 : List (Fin 29) := [0,6,12,16,21,25,26]
private noncomputable def box779 : List (Fin 29) := [3,4,8,15,19,22,25]
private noncomputable def box780 : List (Fin 29) := [3,4,11,13,16,22,26]
private noncomputable def box781 : List (Fin 29) := [2,3,13,16,20,21,26]
private noncomputable def box782 : List (Fin 29) := [2,5,8,11,18,25,26]
private noncomputable def box783 : List (Fin 29) := [2,3,9,12,17,24,28]
private noncomputable def box784 : List (Fin 29) := [4,6,8,11,16,19,28]
private noncomputable def box785 : List (Fin 29) := [4,7,8,12,16,20,26]
private noncomputable def box786 : List (Fin 29) := [4,6,9,14,16,20,25]
private noncomputable def box787 : List (Fin 29) := [5,7,11,12,14,20,25]
private noncomputable def box788 : List (Fin 29) := [1,2,12,18,19,23,28]
private noncomputable def box789 : List (Fin 29) := [2,4,11,15,17,22,26]
private noncomputable def box790 : List (Fin 29) := [1,4,9,13,18,23,28]
private noncomputable def box791 : List (Fin 29) := [2,4,13,15,18,22,25]
private noncomputable def box792 : List (Fin 29) := [2,5,8,12,15,23,28]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(37990,box771),(21373,box772),(7221,box773),(24621,box774),(29464,box775),(6612,box776),(435,box777),(31378,box778),(7569,box779),(10005,box780),(7047,box781),(551,box782),(113622,box16),(13804,box783),(41963,box784),(62408,box785),(47038,box786),(7569,box787),(32248,box788),(33002,box789),(53215,box790),(36569,box791),(4205,box792)] [] 152047
private theorem checked113 : leaf113.checkCount tally 6 376740 mask111 pos111 neg84 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq111 checked113
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg84 := SignCertificate.splitExcludes box747 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg84 := SignCertificate.splitExcludes box725 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg84 := SignCertificate.splitExcludes box713 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg84 := SignCertificate.splitExcludes box704 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg84 := SignCertificate.splitExcludes box683 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg84 := SignCertificate.splitExcludes box674 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg84 := SignCertificate.splitExcludes box665 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg84 := SignCertificate.splitExcludes box69 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg84 := SignCertificate.splitExcludes box646 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg84 := SignCertificate.splitExcludes box636 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg84 := SignCertificate.splitExcludes box627 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg84 := SignCertificate.splitExcludes box619 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg84 := SignCertificate.splitExcludes box608 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.splitExcludes box600 (by decide) ok87 ok86
private noncomputable def box793 : List (Fin 29) := [1,5,8,11,15,18,28]
private noncomputable def pos114 := box793 :: pos84
private noncomputable def neg114 := box793 :: seedNeg
private noncomputable def mask114 := fullMask 1 box793 ||| mask84
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box793 ||| a) eq84
private noncomputable def box794 : List (Fin 29) := [4,6,12,14,19,20,26]
private noncomputable def box795 : List (Fin 29) := [2,7,12,17,19,23,25]
private noncomputable def box796 : List (Fin 29) := [4,7,13,18,20,21,23]
private noncomputable def box797 : List (Fin 29) := [4,7,9,13,17,22,26]
private noncomputable def box798 : List (Fin 29) := [2,6,11,16,19,23,26]
private noncomputable def box799 : List (Fin 29) := [4,6,11,16,17,22,25]
private noncomputable def box800 : List (Fin 29) := [6,8,13,15,19,20,23]
private noncomputable def box801 : List (Fin 29) := [2,9,12,13,20,22,26]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(1015,box16),(1015,box793),(174,box794),(551,box795),(29,box796),(377,box797),(290,box798),(29,box398),(87,box799),(348,box403),(116,box800),(174,box801)] [] 1015
private theorem checked115 : leaf115.checkCount tally 6 376740 mask84 pos84 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos84 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq84 checked115
private noncomputable def box802 : List (Fin 29) := [1,4,6,13,17,20,28]
private noncomputable def pos116 := box802 :: pos114
private noncomputable def neg116 := box802 :: seedNeg
private noncomputable def mask116 := fullMask 1 box802 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box802 ||| a) eq114
private noncomputable def box803 : List (Fin 29) := [2,8,9,16,19,23,26]
private noncomputable def box804 : List (Fin 29) := [2,7,12,16,19,23,25]
private noncomputable def box805 : List (Fin 29) := [2,8,12,16,19,22,25]
private noncomputable def box806 : List (Fin 29) := [7,9,11,15,16,19,25]
private noncomputable def box807 : List (Fin 29) := [5,9,11,14,18,22,23]
private noncomputable def box808 : List (Fin 29) := [2,8,11,15,18,22,26]
private noncomputable def box809 : List (Fin 29) := [5,7,10,12,18,22,25]
private noncomputable def box810 : List (Fin 29) := [3,7,9,15,19,23,25]
private noncomputable def box811 : List (Fin 29) := [5,7,9,12,16,23,26]
private noncomputable def box812 : List (Fin 29) := [5,8,12,14,18,19,25]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box16),(203,box802),(58,box803),(29,box804),(29,box805),(29,box806),(29,box807),(87,box808),(58,box809),(29,box810),(58,box811),(29,box812)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box813 : List (Fin 29) := [1,4,5,12,16,22,28]
private noncomputable def pos118 := box813 :: pos116
private noncomputable def neg118 := box813 :: seedNeg
private noncomputable def mask118 := fullMask 1 box813 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box813 ||| a) eq116
private noncomputable def box814 : List (Fin 29) := [2,8,9,15,18,25,26]
private noncomputable def box815 : List (Fin 29) := [2,7,9,17,19,23,26]
private noncomputable def box816 : List (Fin 29) := [6,8,11,14,17,19,25]
private noncomputable def box817 : List (Fin 29) := [6,8,11,16,18,20,23]
private noncomputable def box818 : List (Fin 29) := [2,9,13,17,19,20,26]
private noncomputable def box819 : List (Fin 29) := [6,8,12,13,18,19,25]
private noncomputable def box820 : List (Fin 29) := [6,7,11,13,18,20,25]
private noncomputable def box821 : List (Fin 29) := [8,9,11,15,17,20,23]
private noncomputable def box822 : List (Fin 29) := [2,7,11,14,18,23,26]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(203,box16),(203,box813),(29,box814),(58,box815),(58,box816),(29,box817),(29,box818),(58,box819),(58,box820),(58,box199),(29,box821),(29,box822)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box823 : List (Fin 29) := [4,7,9,11,15,16,19]
private noncomputable def pos120 := box823 :: pos118
private noncomputable def neg120 := box823 :: seedNeg
private noncomputable def mask120 := fullMask 1 box823 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box823 ||| a) eq118
private noncomputable def box824 : List (Fin 29) := [2,6,13,16,18,22,26]
private noncomputable def box825 : List (Fin 29) := [2,6,12,16,20,23,25]
private noncomputable def box826 : List (Fin 29) := [1,6,11,13,21,25,28]
private noncomputable def box827 : List (Fin 29) := [2,5,8,12,21,25,28]
private noncomputable def box828 : List (Fin 29) := [1,8,13,17,20,23,26]
private noncomputable def box829 : List (Fin 29) := [1,5,13,19,23,25,26]
private noncomputable def box830 : List (Fin 29) := [2,5,10,13,20,23,28]
private noncomputable def box831 : List (Fin 29) := [1,6,8,17,21,25,28]
private noncomputable def box832 : List (Fin 29) := [1,5,8,18,21,26,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(145,box824),(116,box825),(406,box16),(464,box823),(29,box826),(58,box827),(58,box828),(87,box829),(87,box830),(116,box831),(116,box832)] [] 406
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box833 : List (Fin 29) := [2,5,7,9,17,22,23]
private noncomputable def pos122 := box833 :: pos120
private noncomputable def neg122 := box833 :: seedNeg
private noncomputable def mask122 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,18,23,28] [1,5,9,13,17,20,25] [0,4,5,16,21,25,27] [1,5,8,11,15,18,28] [1,4,6,13,17,20,28] [1,4,5,12,16,22,28] [4,7,9,11,15,16,19] [2,5,7,9,17,22,23]
private theorem cached122 : fullMask 1 box833 ||| mask120 = mask122 := by decide +kernel
private theorem eq122 : fullUnion 1 pos122 = mask122 := (congrArg (fun a => fullMask 1 box833 ||| a) eq120).trans cached122
private noncomputable def box834 : List (Fin 29) := [1,6,12,16,18,24,28]
private noncomputable def box835 : List (Fin 29) := [1,6,13,15,18,24,28]
private noncomputable def box836 : List (Fin 29) := [1,6,13,16,17,25,28]
private noncomputable def box837 : List (Fin 29) := [4,8,12,14,16,19,26]
private noncomputable def box838 : List (Fin 29) := [1,8,13,18,19,23,26]
private noncomputable def box839 : List (Fin 29) := [5,8,10,13,16,20,26]
private noncomputable def box840 : List (Fin 29) := [1,9,12,16,20,21,28]
private noncomputable def box841 : List (Fin 29) := [4,8,11,13,18,20,25]
private noncomputable def box842 : List (Fin 29) := [0,10,15,18,20,25,28]
private noncomputable def box843 : List (Fin 29) := [1,8,13,15,20,24,26]
private noncomputable def box844 : List (Fin 29) := [1,6,11,13,19,26,28]
private noncomputable def box845 : List (Fin 29) := [2,10,12,15,17,20,27]
private noncomputable def box846 : List (Fin 29) := [4,10,12,13,15,20,26]
private noncomputable def box847 : List (Fin 29) := [1,8,11,16,20,23,27]
private noncomputable def box848 : List (Fin 29) := [1,7,12,16,20,22,28]
private noncomputable def box849 : List (Fin 29) := [1,8,11,15,19,23,28]
private noncomputable def box850 : List (Fin 29) := [1,6,11,15,18,25,28]
private noncomputable def box851 : List (Fin 29) := [2,6,13,16,18,20,28]
private noncomputable def box852 : List (Fin 29) := [3,6,11,16,19,20,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(1914,box834),(2088,box835),(87,box836),(9802,box16),(9802,box833),(4669,box837),(232,box838),(290,box839),(754,box840),(3857,box841),(754,box842),(522,box843),(2059,box844),(667,box845),(1247,box209),(87,box846),(87,box847),(754,box848),(435,box849),(464,box298),(1624,box850),(87,box851),(1450,box852)] [] 10556
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box853 : List (Fin 29) := [1,5,11,15,18,20,23]
private noncomputable def pos124 := box853 :: pos122
private noncomputable def neg124 := box853 :: seedNeg
private noncomputable def mask124 := fullMask 1 box853 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box853 ||| a) eq122
private noncomputable def box854 : List (Fin 29) := [2,7,8,13,17,25,28]
private noncomputable def box855 : List (Fin 29) := [4,7,8,15,17,22,26]
private noncomputable def box856 : List (Fin 29) := [4,6,9,12,17,22,27]
private noncomputable def box857 : List (Fin 29) := [2,7,9,13,19,22,28]
private noncomputable def box858 : List (Fin 29) := [3,7,9,13,16,25,26]
private noncomputable def box859 : List (Fin 29) := [4,9,12,13,16,19,26]
private noncomputable def box860 : List (Fin 29) := [5,6,9,13,17,22,26]
private noncomputable def box861 : List (Fin 29) := [2,6,8,12,19,25,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(203,box16),(232,box853),(58,box854),(87,box855),(29,box856),(29,box857),(29,box858),(58,box859),(29,box860),(87,box861)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box862 : List (Fin 29) := [4,5,7,9,13,18,26]
private noncomputable def pos126 := box862 :: pos124
private noncomputable def neg126 := box862 :: seedNeg
private noncomputable def mask126 := fullMask 1 box862 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box862 ||| a) eq124
private noncomputable def box863 : List (Fin 29) := [1,6,13,16,20,22,28]
private noncomputable def box864 : List (Fin 29) := [1,8,11,16,19,22,28]
private noncomputable def box865 : List (Fin 29) := [1,7,12,15,20,22,28]
private noncomputable def box866 : List (Fin 29) := [2,6,11,16,17,21,28]
private noncomputable def box867 : List (Fin 29) := [2,6,11,16,20,23,25]
private noncomputable def box868 : List (Fin 29) := [2,7,12,15,17,20,28]
private noncomputable def box869 : List (Fin 29) := [2,6,12,16,19,23,25]
private noncomputable def box870 : List (Fin 29) := [1,6,11,17,19,23,28]
private noncomputable def box871 : List (Fin 29) := [6,8,12,15,17,20,23]
private noncomputable def box872 : List (Fin 29) := [2,7,11,17,19,22,25]
private noncomputable def box873 : List (Fin 29) := [1,10,14,17,20,23,25]
private noncomputable def box874 : List (Fin 29) := [2,9,13,16,17,22,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(406,box16),(406,box862),(58,box863),(87,box864),(116,box865),(29,box866),(29,box867),(58,box868),(174,box869),(58,box870),(58,box871),(87,box872),(87,box873),(29,box874)] [] 406
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box875 : List (Fin 29) := [1,2,7,11,18,25,28]
private noncomputable def pos128 := box875 :: pos126
private noncomputable def neg128 := box875 :: seedNeg
private noncomputable def mask128 := fullMask 1 box875 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box875 ||| a) eq126
private noncomputable def box876 : List (Fin 29) := [5,7,9,12,16,22,26]
private noncomputable def box877 : List (Fin 29) := [5,9,13,15,19,20,22]
private noncomputable def box878 : List (Fin 29) := [4,6,13,16,19,22,23]
private noncomputable def box879 : List (Fin 29) := [5,8,12,15,17,20,23]
private noncomputable def box880 : List (Fin 29) := [5,6,9,15,18,20,26]
private noncomputable def box881 : List (Fin 29) := [4,6,9,13,17,22,26]
private noncomputable def box882 : List (Fin 29) := [4,7,12,15,16,19,26]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(203,box16),(203,box875),(29,box876),(58,box877),(58,box878),(116,box879),(29,box880),(87,box881),(58,box882)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box883 : List (Fin 29) := [4,6,8,13,15,19,22]
private noncomputable def pos130 := box883 :: pos128
private noncomputable def neg130 := box883 :: seedNeg
private noncomputable def mask130 := fullMask 1 box883 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box883 ||| a) eq128
private noncomputable def box884 : List (Fin 29) := [2,5,10,12,18,24,28]
private noncomputable def box885 : List (Fin 29) := [2,9,10,18,19,20,26]
private noncomputable def box886 : List (Fin 29) := [2,5,11,17,18,23,26]
private noncomputable def box887 : List (Fin 29) := [2,5,12,15,18,23,26]
private noncomputable def box888 : List (Fin 29) := [1,7,9,15,18,25,28]
private noncomputable def box889 : List (Fin 29) := [1,9,12,17,20,23,25]
private noncomputable def box890 : List (Fin 29) := [1,7,11,17,20,23,26]
private noncomputable def box891 : List (Fin 29) := [1,7,11,16,19,25,26]
private noncomputable def box892 : List (Fin 29) := [2,7,10,15,17,20,28]
private noncomputable def box893 : List (Fin 29) := [2,5,9,12,17,26,28]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(203,box884),(609,box16),(696,box883),(29,box885),(58,box886),(116,box887),(203,box888),(145,box889),(203,box890),(58,box891),(58,box892),(145,box893)] [] 609
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box894 : List (Fin 29) := [1,4,11,13,17,22,26]
private noncomputable def pos132 := box894 :: pos130
private noncomputable def neg132 := box894 :: seedNeg
private noncomputable def mask132 := fullMask 1 box894 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box894 ||| a) eq130
private noncomputable def box895 : List (Fin 29) := [5,8,9,11,16,19,28]
private noncomputable def box896 : List (Fin 29) := [5,7,9,17,18,20,24]
private noncomputable def box897 : List (Fin 29) := [5,7,9,13,19,20,25]
private noncomputable def box898 : List (Fin 29) := [2,6,9,17,19,23,25]
private noncomputable def box899 : List (Fin 29) := [2,7,9,14,18,20,28]
private noncomputable def box900 : List (Fin 29) := [5,7,11,14,16,19,25]
private noncomputable def box901 : List (Fin 29) := [2,7,8,14,16,23,28]
private noncomputable def box902 : List (Fin 29) := [2,5,8,12,19,24,28]
private noncomputable def box903 : List (Fin 29) := [5,6,8,15,18,19,28]
private noncomputable def box904 : List (Fin 29) := [5,7,11,15,18,20,23]
private noncomputable def box905 : List (Fin 29) := [5,7,8,12,16,20,28]
private noncomputable def box906 : List (Fin 29) := [2,6,8,12,20,22,28]
private noncomputable def box907 : List (Fin 29) := [6,8,9,14,16,20,25]
private noncomputable def box908 : List (Fin 29) := [5,6,9,14,16,23,25]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(203,box895),(1827,box16),(1827,box894),(58,box896),(29,box897),(841,box898),(319,box899),(464,box900),(232,box901),(58,box902),(232,box903),(319,box904),(406,box905),(377,box906),(319,box907),(58,box908)] [] 1827
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box909 : List (Fin 29) := [1,7,11,15,18,20,25]
private noncomputable def pos134 := box909 :: pos132
private noncomputable def neg134 := box909 :: seedNeg
private noncomputable def mask134 := fullMask 1 box909 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box909 ||| a) eq132
private noncomputable def box910 : List (Fin 29) := [4,5,8,13,19,23,26]
private noncomputable def box911 : List (Fin 29) := [4,5,8,13,17,21,28]
private noncomputable def box912 : List (Fin 29) := [3,6,11,12,17,19,28]
private noncomputable def box913 : List (Fin 29) := [2,6,9,17,19,21,26]
private noncomputable def box914 : List (Fin 29) := [2,6,9,12,16,23,28]
private noncomputable def box915 : List (Fin 29) := [2,6,8,12,19,22,28]
private noncomputable def box916 : List (Fin 29) := [2,8,13,16,17,19,26]
private noncomputable def box917 : List (Fin 29) := [2,8,10,12,17,23,26]
private noncomputable def box918 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box919 : List (Fin 29) := [5,9,12,15,17,18,23]
private noncomputable def box920 : List (Fin 29) := [5,7,12,16,17,19,23]
private noncomputable def box921 : List (Fin 29) := [4,6,9,13,16,22,26]
private noncomputable def box922 : List (Fin 29) := [3,5,9,12,17,22,28]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(609,box16),(609,box909),(203,box910),(232,box911),(29,box912),(145,box913),(290,box914),(29,box915),(58,box916),(29,box917),(58,box918),(29,box919),(58,box920),(116,box921),(29,box922)] [] 609
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box923 : List (Fin 29) := [4,5,11,12,17,18,25]
private noncomputable def pos136 := box923 :: pos134
private noncomputable def neg136 := box923 :: seedNeg
private noncomputable def mask136 := fullMask 1 box923 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box923 ||| a) eq134
private noncomputable def box924 : List (Fin 29) := [1,7,13,16,20,23,25]
private noncomputable def box925 : List (Fin 29) := [2,6,8,14,16,22,28]
private noncomputable def box926 : List (Fin 29) := [2,7,9,12,15,22,28]
private noncomputable def box927 : List (Fin 29) := [2,6,9,13,19,22,26]
private noncomputable def box928 : List (Fin 29) := [1,7,8,16,19,23,28]
private noncomputable def box929 : List (Fin 29) := [1,8,13,15,19,20,28]
private noncomputable def box930 : List (Fin 29) := [1,6,12,16,20,23,26]
private noncomputable def box931 : List (Fin 29) := [3,6,9,14,18,20,26]
private noncomputable def box932 : List (Fin 29) := [5,8,11,14,15,20,23]
private noncomputable def box933 : List (Fin 29) := [2,7,9,15,17,22,26]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(203,box16),(29,box924),(174,box923),(29,box925),(29,box926),(116,box927),(116,box928),(29,box929),(29,box930),(29,box931),(29,box932),(29,box933)] [] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box934 : List (Fin 29) := [1,8,13,14,19,23,25]
private noncomputable def box935 : List (Fin 29) := [1,8,12,17,19,23,24]
private noncomputable def box936 : List (Fin 29) := [1,8,12,15,17,21,27]
private noncomputable def box937 : List (Fin 29) := [3,7,8,10,18,22,26]
private noncomputable def box938 : List (Fin 29) := [2,6,8,11,19,23,26]
private noncomputable def box939 : List (Fin 29) := [3,7,13,15,18,20,22]
private noncomputable def box940 : List (Fin 29) := [0,8,11,16,20,23,28]
private noncomputable def box941 : List (Fin 29) := [2,5,9,15,17,22,26]
private noncomputable def box942 : List (Fin 29) := [5,7,11,13,16,17,26]
private noncomputable def box943 : List (Fin 29) := [2,5,12,13,16,23,26]
private noncomputable def box944 : List (Fin 29) := [2,5,7,11,17,23,28]
private noncomputable def box945 : List (Fin 29) := [1,6,9,12,19,23,28]
private noncomputable def box946 : List (Fin 29) := [4,7,9,12,13,19,28]
private noncomputable def box947 : List (Fin 29) := [5,8,12,13,16,18,23]
private noncomputable def box948 : List (Fin 29) := [1,5,8,13,18,25,28]
private noncomputable def box949 : List (Fin 29) := [5,8,9,11,13,18,28]
private noncomputable def box950 : List (Fin 29) := [2,6,12,16,18,20,25]
private noncomputable def box951 : List (Fin 29) := [2,6,11,16,19,20,25]
private noncomputable def box952 : List (Fin 29) := [4,7,8,15,17,20,25]
private noncomputable def box953 : List (Fin 29) := [1,4,9,16,17,25,28]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(290,box934),(116,box935),(116,box936),(1131,box937),(203,box938),(1508,box939),(116,box940),(4350,box16),(1827,box941),(551,box942),(754,box943),(29,box944),(2610,box945),(58,box946),(348,box947),(638,box948),(319,box949),(464,box950),(1189,box951),(1189,box952),(696,box953)] [] 4466
private theorem checked138 : leaf138.checkCount tally 6 376740 mask136 pos136 seedNeg := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq136 checked138
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box923 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box909 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box894 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box883 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box875 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box862 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box853 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box833 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box823 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box813 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box802 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box793 (by decide) ok116 ok115
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box599 (by decide) ok114 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box593 (by decide) ok84 ok83
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok82 ok1

theorem region26 : SignCertificate.Excludes 28 6 [[0,9,12,18,19,20,25],[1,4,6,9,15,18,28],[2,5,8,12,15,18,25],[1,5,7,15,18,20,23],[0,7,9,14,18,22,27],[1,4,11,15,16,19,22],[4,6,8,9,12,17,20],[0,4,12,14,20,24,26],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
