import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [4,6,8,11,17,21,23]
private noncomputable def box1 : List (Fin 30) := [2,6,7,10,14,17,29]
private noncomputable def box2 : List (Fin 30) := [5,7,9,12,17,18,22]
private noncomputable def box3 : List (Fin 30) := [2,7,8,12,14,19,25]
private noncomputable def box4 : List (Fin 30) := [1,5,10,14,17,21,23]
private noncomputable def box5 : List (Fin 30) := [1,3,7,14,18,22,27]
private noncomputable def box6 : List (Fin 30) := [2,3,6,9,14,19,29]
private noncomputable def box7 : List (Fin 30) := [1,5,9,13,18,21,25]
private noncomputable def box8 : List (Fin 30) := [0,5,9,14,16,25,28]
private noncomputable def box9 : List (Fin 30) := [3,7,9,12,14,18,22]
private noncomputable def box10 : List (Fin 30) := [1,5,8,10,15,21,28]
private noncomputable def box11 : List (Fin 30) := [3,5,7,10,14,18,25]
private noncomputable def box12 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box13 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box14 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box15 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15]
private noncomputable def box16 : List (Fin 30) := [0,3,13,14,19,24,28]
private noncomputable def box17 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def seedNeg : List (List (Fin 30)) := [box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [3,5,7,10,14,18,25] [1,5,8,10,15,21,28] [3,7,9,12,14,18,22] [0,5,9,14,16,25,28] [1,5,9,13,18,21,25] [2,3,6,9,14,19,29] [1,3,7,14,18,22,27] [1,5,10,14,17,21,23] [2,7,8,12,14,19,25] [5,7,9,12,17,18,22] [2,6,7,10,14,17,29] [4,6,8,11,17,21,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box18 : List (Fin 30) := [0,3,10,17,19,23,27]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 30) := [1,2,5,12,16,24,29]
private noncomputable def pos1 := box19 :: seedPos
private noncomputable def neg1 := box19 :: neg0
private noncomputable def mask1 := fullMask 1 box19 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 30) := [6,7,12,15,20,22,26]
private noncomputable def box21 : List (Fin 30) := [7,8,11,14,21,22,26]
private noncomputable def box22 : List (Fin 30) := [6,8,11,15,19,22,26]
private noncomputable def box23 : List (Fin 30) := [6,7,9,13,19,25,28]
private noncomputable def box24 : List (Fin 30) := [7,8,9,13,20,23,28]
private noncomputable def box25 : List (Fin 30) := [3,7,9,14,20,25,28]
private noncomputable def box26 : List (Fin 30) := [6,8,13,15,21,22,25]
private noncomputable def box27 : List (Fin 30) := [4,7,9,15,18,25,28]
private noncomputable def box28 : List (Fin 30) := [6,8,10,13,18,23,28]
private noncomputable def box29 : List (Fin 30) := [6,8,13,14,18,23,26]
private noncomputable def box30 : List (Fin 30) := [4,7,10,15,18,23,28]
private noncomputable def box31 : List (Fin 30) := [7,8,13,16,18,21,26]
private noncomputable def box32 : List (Fin 30) := [7,10,12,15,18,21,26]
private noncomputable def box33 : List (Fin 30) := [5,9,11,14,18,21,28]
private noncomputable def box34 : List (Fin 30) := [4,9,10,15,21,23,26]
private noncomputable def box35 : List (Fin 30) := [4,8,11,14,20,22,27]
private noncomputable def box36 : List (Fin 30) := [4,9,12,15,19,22,26]
private noncomputable def box37 : List (Fin 30) := [4,8,12,15,20,22,26]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(2850,box18),(3780,box19),(450,box20),(330,box21),(150,box22),(450,box23),(30,box24),(930,box25),(930,box17),(1080,box26),(390,box27),(60,box28),(150,box29),(480,box30),(540,box31),(180,box32),(1440,box33),(210,box34),(930,box35),(330,box36),(510,box37)] [] 3780
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box38 : List (Fin 30) := [1,4,7,12,20,23,25]
private noncomputable def pos3 := box38 :: pos1
private noncomputable def neg3 := box38 :: neg0
private noncomputable def mask3 := fullMask 1 box38 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box38 ||| a) eq1
private noncomputable def box39 : List (Fin 30) := [2,8,14,17,18,21,29]
private noncomputable def box40 : List (Fin 30) := [5,9,13,14,16,22,28]
private noncomputable def box41 : List (Fin 30) := [6,8,13,14,16,22,28]
private noncomputable def box42 : List (Fin 30) := [6,9,11,15,16,22,28]
private noncomputable def box43 : List (Fin 30) := [2,6,11,14,18,26,29]
private noncomputable def box44 : List (Fin 30) := [4,5,9,15,18,26,29]
private noncomputable def box45 : List (Fin 30) := [5,9,11,15,16,21,29]
private noncomputable def box46 : List (Fin 30) := [2,8,10,15,21,22,29]
private noncomputable def box47 : List (Fin 30) := [5,8,10,13,18,22,29]
private noncomputable def box48 : List (Fin 30) := [6,9,10,15,18,22,27]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(360,box39),(900,box18),(1740,box38),(150,box40),(210,box41),(450,box42),(360,box16),(360,box43),(60,box44),(90,box33),(270,box45),(60,box46),(150,box47),(240,box48)] [] 1260
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box49 : List (Fin 30) := [2,7,8,9,18,21,27]
private noncomputable def pos5 := box49 :: pos3
private noncomputable def neg5 := box49 :: neg0
private noncomputable def mask5 := fullMask 1 box49 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box49 ||| a) eq3
private noncomputable def box50 : List (Fin 30) := [6,7,10,14,17,22,29]
private noncomputable def box51 : List (Fin 30) := [5,6,11,15,17,22,29]
private noncomputable def box52 : List (Fin 30) := [4,5,10,15,19,23,29]
private noncomputable def box53 : List (Fin 30) := [5,11,12,13,15,23,29]
private noncomputable def box54 : List (Fin 30) := [5,6,13,14,17,22,29]
private noncomputable def box55 : List (Fin 30) := [4,6,11,14,17,23,29]
private noncomputable def box56 : List (Fin 30) := [6,10,12,14,19,23,25]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(60,box18),(30,box50),(210,box49),(150,box16),(210,box17),(60,box51),(30,box52),(30,box53),(30,box54),(30,box55),(60,box56)] [] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box57 : List (Fin 30) := [5,8,11,13,14,18,22]
private noncomputable def pos7 := box57 :: pos5
private noncomputable def neg7 := box57 :: neg0
private noncomputable def mask7 := fullMask 1 box57 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box57 ||| a) eq5
private noncomputable def box58 : List (Fin 30) := [2,6,7,16,22,27,29]
private noncomputable def box59 : List (Fin 30) := [2,6,9,15,20,25,29]
private noncomputable def box60 : List (Fin 30) := [2,7,9,15,18,26,29]
private noncomputable def box61 : List (Fin 30) := [5,7,9,12,21,25,28]
private noncomputable def box62 : List (Fin 30) := [2,7,8,14,21,26,29]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(60,box58),(210,box18),(180,box57),(90,box59),(30,box60),(60,box16),(150,box17),(90,box61),(30,box62)] [] 210
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box63 : List (Fin 30) := [0,8,11,15,19,20,27]
private noncomputable def pos9 := box63 :: pos7
private noncomputable def neg9 := box63 :: neg0
private noncomputable def mask9 := fullMask 1 box63 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box63 ||| a) eq7
private noncomputable def box64 : List (Fin 30) := [4,6,9,13,15,18,26]
private noncomputable def pos10 := box64 :: pos7
private noncomputable def neg10 := box64 :: neg9
private noncomputable def mask10 := fullMask 1 box64 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box64 ||| a) eq7
private noncomputable def box65 : List (Fin 30) := [2,6,11,12,22,25,29]
private noncomputable def box66 : List (Fin 30) := [2,7,8,16,21,24,29]
private noncomputable def box67 : List (Fin 30) := [2,5,8,16,22,25,29]
private noncomputable def box68 : List (Fin 30) := [5,7,12,19,20,22,25]
private noncomputable def box69 : List (Fin 30) := [5,8,12,14,21,24,25]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(90,box63),(120,box65),(90,box16),(210,box18),(210,box64),(30,box17),(60,box66),(30,box67),(30,box68),(30,box69)] [] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box70 : List (Fin 30) := [2,5,7,9,15,25,29]
private noncomputable def pos12 := box70 :: pos10
private noncomputable def neg12 := box70 :: neg9
private noncomputable def mask12 := fullMask 1 box70 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box70 ||| a) eq10
private noncomputable def box71 : List (Fin 30) := [2,7,12,15,20,22,28]
private noncomputable def box72 : List (Fin 30) := [5,9,13,14,18,22,26]
private noncomputable def box73 : List (Fin 30) := [5,8,13,18,21,22,24]
private noncomputable def box74 : List (Fin 30) := [5,6,13,14,18,21,29]
private noncomputable def box75 : List (Fin 30) := [4,8,11,14,18,22,28]
private noncomputable def box76 : List (Fin 30) := [6,8,12,13,17,22,28]
private noncomputable def box77 : List (Fin 30) := [4,10,13,14,21,23,25]
private noncomputable def box78 : List (Fin 30) := [7,11,12,14,18,21,26]
private noncomputable def box79 : List (Fin 30) := [6,8,12,14,21,23,25]
private noncomputable def box80 : List (Fin 30) := [2,6,12,17,20,22,28]
private noncomputable def box81 : List (Fin 30) := [6,10,12,14,16,21,28]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(30,box71),(360,box18),(90,box72),(360,box70),(60,box73),(120,box63),(300,box17),(60,box16),(60,box74),(90,box75),(120,box76),(30,box77),(30,box78),(30,box79),(30,box80),(30,box81)] [] 420
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box82 : List (Fin 30) := [4,5,7,10,17,22,26]
private noncomputable def pos14 := box82 :: pos12
private noncomputable def neg14 := box82 :: neg9
private noncomputable def mask14 := fullMask 1 box82 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box82 ||| a) eq12
private noncomputable def box83 : List (Fin 30) := [2,6,12,16,19,24,27]
private noncomputable def box84 : List (Fin 30) := [3,9,12,13,16,23,29]
private noncomputable def box85 : List (Fin 30) := [1,7,12,15,18,25,29]
private noncomputable def box86 : List (Fin 30) := [2,8,14,16,21,24,25]
private noncomputable def box87 : List (Fin 30) := [2,6,10,16,20,22,29]
private noncomputable def box88 : List (Fin 30) := [2,5,8,15,23,25,29]
private noncomputable def box89 : List (Fin 30) := [2,5,11,13,21,25,29]
private noncomputable def box90 : List (Fin 30) := [2,6,9,17,18,25,29]
private noncomputable def box91 : List (Fin 30) := [1,8,12,16,18,23,29]
private noncomputable def box92 : List (Fin 30) := [2,7,12,15,18,23,28]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(210,box18),(1710,box82),(1050,box63),(300,box83),(180,box84),(1080,box16),(120,box85),(420,box86),(90,box87),(210,box88),(210,box89),(180,box90),(480,box91),(60,box92)] [] 1470
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box93 : List (Fin 30) := [1,4,11,14,18,21,25]
private noncomputable def pos16 := box93 :: pos14
private noncomputable def neg16 := box93 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,2,5,12,16,24,29] [1,4,7,12,20,23,25] [2,7,8,9,18,21,27] [5,8,11,13,14,18,22] [4,6,9,13,15,18,26] [2,5,7,9,15,25,29] [4,5,7,10,17,22,26] [1,4,11,14,18,21,25]
private theorem cached16 : fullMask 1 box93 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box93 ||| a) eq14).trans cached16
private noncomputable def box94 : List (Fin 30) := [6,8,11,12,17,24,28]
private noncomputable def box95 : List (Fin 30) := [5,8,11,15,16,22,28]
private noncomputable def box96 : List (Fin 30) := [2,8,9,16,19,24,28]
private noncomputable def box97 : List (Fin 30) := [5,7,9,13,16,26,29]
private noncomputable def box98 : List (Fin 30) := [3,6,7,13,22,27,29]
private noncomputable def box99 : List (Fin 30) := [3,6,7,16,22,24,29]
private noncomputable def box100 : List (Fin 30) := [2,6,8,15,22,26,28]
private noncomputable def box101 : List (Fin 30) := [2,7,10,13,23,24,28]
private noncomputable def box102 : List (Fin 30) := [5,7,8,13,23,24,28]
private noncomputable def box103 : List (Fin 30) := [6,8,10,12,16,24,29]
private noncomputable def box104 : List (Fin 30) := [6,7,10,15,17,22,28]
private noncomputable def box105 : List (Fin 30) := [4,7,8,13,22,23,29]
private noncomputable def box106 : List (Fin 30) := [2,6,9,13,21,25,29]
private noncomputable def box107 : List (Fin 30) := [5,6,9,13,17,26,29]
private noncomputable def box108 : List (Fin 30) := [2,6,9,14,21,24,29]
private noncomputable def box109 : List (Fin 30) := [4,6,9,13,20,23,29]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(2490,box18),(540,box94),(4890,box93),(120,box95),(1110,box96),(1590,box97),(300,box98),(480,box99),(360,box100),(780,box63),(300,box16),(330,box101),(330,box102),(270,box103),(480,box104),(60,box105),(240,box106),(60,box107),(210,box108),(360,box109)] [] 3570
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box110 : List (Fin 30) := [2,4,6,9,22,24,26]
private noncomputable def pos18 := box110 :: pos16
private noncomputable def neg18 := box110 :: neg9
private noncomputable def mask18 := fullMask 1 box110 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box110 ||| a) eq16
private noncomputable def box111 : List (Fin 30) := [5,9,13,14,18,23,25]
private noncomputable def box112 : List (Fin 30) := [3,7,12,15,17,21,29]
private noncomputable def box113 : List (Fin 30) := [4,7,12,15,17,20,29]
private noncomputable def box114 : List (Fin 30) := [1,7,11,16,18,25,29]
private noncomputable def box115 : List (Fin 30) := [1,7,12,16,18,24,29]
private noncomputable def box116 : List (Fin 30) := [5,7,11,14,18,20,29]
private noncomputable def box117 : List (Fin 30) := [3,8,12,14,17,21,29]
private noncomputable def box118 : List (Fin 30) := [5,9,12,14,16,21,28]
private noncomputable def box119 : List (Fin 30) := [5,8,12,13,16,23,28]
private noncomputable def box120 : List (Fin 30) := [1,10,13,16,18,23,28]
private noncomputable def box121 : List (Fin 30) := [5,7,13,16,17,21,27]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(90,box18),(60,box111),(210,box110),(150,box63),(30,box112),(30,box113),(30,box114),(60,box115),(30,box116),(30,box117),(60,box16),(30,box118),(30,box119),(30,box120),(30,box121)] [] 210
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box122 : List (Fin 30) := [2,6,8,12,17,22,28]
private noncomputable def pos20 := box122 :: pos18
private noncomputable def neg20 := box122 :: neg9
private noncomputable def mask20 := fullMask 1 box122 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box122 ||| a) eq18
private noncomputable def box123 : List (Fin 30) := [4,7,10,14,16,23,29]
private noncomputable def box124 : List (Fin 30) := [4,5,8,13,21,25,29]
private noncomputable def box125 : List (Fin 30) := [5,7,10,14,17,21,29]
private noncomputable def box126 : List (Fin 30) := [5,7,13,14,21,23,25]
private noncomputable def box127 : List (Fin 30) := [5,7,13,15,18,24,25]
private noncomputable def box128 : List (Fin 30) := [5,7,12,15,18,21,27]
private noncomputable def box129 : List (Fin 30) := [4,9,10,14,15,24,29]
private noncomputable def box130 : List (Fin 30) := [3,5,10,15,21,25,27]
private noncomputable def box131 : List (Fin 30) := [4,7,9,15,21,25,26]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(150,box123),(420,box18),(330,box63),(690,box17),(60,box124),(990,box122),(240,box16),(90,box125),(120,box126),(120,box127),(60,box128),(150,box129),(30,box130),(150,box131)] [] 840
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box132 : List (Fin 30) := [2,7,11,13,16,21,25]
private noncomputable def pos22 := box132 :: pos20
private noncomputable def neg22 := box132 :: neg9
private noncomputable def mask22 := fullMask 1 box132 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box132 ||| a) eq20
private noncomputable def box133 : List (Fin 30) := [1,5,8,15,21,28,29]
private noncomputable def box134 : List (Fin 30) := [5,6,8,12,23,26,28]
private noncomputable def box135 : List (Fin 30) := [4,6,10,12,21,24,28]
private noncomputable def box136 : List (Fin 30) := [1,5,9,14,23,26,29]
private noncomputable def box137 : List (Fin 30) := [4,6,9,13,18,24,29]
private noncomputable def box138 : List (Fin 30) := [5,6,9,15,18,22,29]
private noncomputable def box139 : List (Fin 30) := [1,6,9,15,23,26,28]
private noncomputable def box140 : List (Fin 30) := [3,5,8,14,22,26,28]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(570,box18),(720,box132),(60,box133),(270,box63),(60,box134),(60,box135),(150,box17),(120,box136),(210,box137),(240,box138),(60,box139),(150,box140),(30,box16)] [] 630
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box141 : List (Fin 30) := [5,6,8,12,14,21,29]
private noncomputable def pos24 := box141 :: pos22
private noncomputable def neg24 := box141 :: neg9
private noncomputable def mask24 := fullMask 1 box141 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box141 ||| a) eq22
private noncomputable def box142 : List (Fin 30) := [2,7,9,17,18,25,28]
private noncomputable def box143 : List (Fin 30) := [2,8,9,16,18,25,28]
private noncomputable def box144 : List (Fin 30) := [2,7,9,18,21,25,26]
private noncomputable def box145 : List (Fin 30) := [6,7,13,15,18,22,25]
private noncomputable def box146 : List (Fin 30) := [2,6,13,15,18,23,28]
private noncomputable def box147 : List (Fin 30) := [2,9,10,13,21,25,27]
private noncomputable def box148 : List (Fin 30) := [2,9,13,15,18,22,27]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(60,box16),(180,box17),(30,box63),(180,box18),(210,box141),(30,box142),(30,box143),(30,box144),(60,box145),(30,box146),(30,box147),(30,box148)] [] 210
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box149 : List (Fin 30) := [5,7,9,12,15,22,28]
private noncomputable def pos26 := box149 :: pos24
private noncomputable def neg26 := box149 :: neg9
private noncomputable def mask26 := fullMask 1 box149 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box149 ||| a) eq24
private noncomputable def box150 : List (Fin 30) := [2,4,11,17,18,23,29]
private noncomputable def box151 : List (Fin 30) := [6,8,12,14,18,21,25]
private noncomputable def box152 : List (Fin 30) := [2,8,13,14,18,25,26]
private noncomputable def box153 : List (Fin 30) := [1,6,9,13,21,25,29]
private noncomputable def box154 : List (Fin 30) := [2,7,8,13,18,27,29]
private noncomputable def box155 : List (Fin 30) := [1,4,8,16,21,25,29]
private noncomputable def box156 : List (Fin 30) := [2,4,8,16,20,24,29]
private noncomputable def box157 : List (Fin 30) := [2,6,10,14,20,22,29]
private noncomputable def box158 : List (Fin 30) := [2,6,12,14,20,22,28]
private noncomputable def box159 : List (Fin 30) := [2,5,6,14,22,27,29]
private noncomputable def box160 : List (Fin 30) := [2,6,7,14,21,25,29]
private noncomputable def box161 : List (Fin 30) := [2,6,10,13,17,26,29]
private noncomputable def box162 : List (Fin 30) := [1,6,11,16,18,25,28]
private noncomputable def box163 : List (Fin 30) := [2,9,12,14,18,20,29]
private noncomputable def box164 : List (Fin 30) := [2,6,10,15,18,23,29]
private noncomputable def box165 : List (Fin 30) := [2,5,8,14,21,24,29]
private noncomputable def box166 : List (Fin 30) := [2,9,13,16,18,21,26]
private noncomputable def box167 : List (Fin 30) := [2,7,12,16,18,22,27]
private noncomputable def box168 : List (Fin 30) := [2,5,8,13,20,26,29]
private noncomputable def box169 : List (Fin 30) := [2,8,11,15,18,22,28]
private noncomputable def box170 : List (Fin 30) := [2,4,10,15,18,25,29]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(180,box150),(3420,box17),(540,box16),(4080,box18),(3600,box149),(2340,box151),(210,box152),(690,box153),(120,box154),(480,box155),(180,box156),(150,box157),(150,box158),(30,box159),(510,box160),(360,box161),(30,box162),(210,box163),(360,box164),(480,box165),(120,box166),(390,box167),(510,box168),(300,box169),(360,box170)] [] 4620
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box171 : List (Fin 30) := [4,7,13,15,17,21,23]
private noncomputable def pos28 := box171 :: pos26
private noncomputable def neg28 := box171 :: neg9
private noncomputable def mask28 := fullMask 1 box171 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box171 ||| a) eq26
private noncomputable def box172 : List (Fin 30) := [1,4,8,16,21,25,28]
private noncomputable def box173 : List (Fin 30) := [6,7,10,14,18,22,26]
private noncomputable def box174 : List (Fin 30) := [3,6,7,13,21,25,28]
private noncomputable def box175 : List (Fin 30) := [1,5,9,12,22,25,29]
private noncomputable def box176 : List (Fin 30) := [1,5,8,12,21,26,29]
private noncomputable def box177 : List (Fin 30) := [2,6,12,14,18,24,27]
private noncomputable def box178 : List (Fin 30) := [2,5,9,16,18,24,28]
private noncomputable def box179 : List (Fin 30) := [1,6,10,16,18,24,28]
private noncomputable def box180 : List (Fin 30) := [2,5,10,15,18,24,28]
private noncomputable def box181 : List (Fin 30) := [3,5,10,14,16,25,29]
private noncomputable def box182 : List (Fin 30) := [2,5,8,13,22,25,28]
private noncomputable def box183 : List (Fin 30) := [4,6,11,14,18,22,27]
private noncomputable def box184 : List (Fin 30) := [2,6,9,16,21,22,27]
private noncomputable def box185 : List (Fin 30) := [3,6,9,14,21,22,28]
private noncomputable def box186 : List (Fin 30) := [3,6,11,16,18,22,26]
private noncomputable def box187 : List (Fin 30) := [3,6,9,12,20,24,28]
private noncomputable def box188 : List (Fin 30) := [2,7,9,12,18,25,29]
private noncomputable def box189 : List (Fin 30) := [4,7,12,14,16,22,28]
private noncomputable def box190 : List (Fin 30) := [3,9,12,15,18,20,25]
private noncomputable def box191 : List (Fin 30) := [6,9,11,14,16,21,26]
private noncomputable def box192 : List (Fin 30) := [2,6,9,14,20,22,29]
private noncomputable def box193 : List (Fin 30) := [3,6,9,14,18,24,28]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(570,box172),(2370,box16),(8220,box18),(2280,box173),(8370,box171),(210,box174),(6000,box63),(2940,box175),(4380,box176),(5910,box17),(1650,box177),(330,box178),(2790,box179),(1470,box180),(1830,box181),(5640,box182),(660,box183),(60,box184),(60,box185),(1080,box186),(1140,box187),(4650,box188),(1080,box189),(750,box190),(2940,box191),(2790,box192),(930,box193)] [] 16590
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box194 : List (Fin 30) := [1,7,8,14,17,24,29]
private noncomputable def box195 : List (Fin 30) := [1,6,8,16,21,22,27]
private noncomputable def box196 : List (Fin 30) := [2,7,11,13,17,23,27]
private noncomputable def box197 : List (Fin 30) := [0,3,5,18,21,26,29]
private noncomputable def box198 : List (Fin 30) := [1,4,5,14,23,26,28]
private noncomputable def box199 : List (Fin 30) := [6,9,10,15,16,20,25]
private noncomputable def box200 : List (Fin 30) := [5,9,11,13,16,20,26]
private noncomputable def box201 : List (Fin 30) := [2,6,12,16,19,20,26]
private noncomputable def box202 : List (Fin 30) := [4,6,14,15,19,20,25]
private noncomputable def box203 : List (Fin 30) := [3,4,9,11,20,24,28]
private noncomputable def box204 : List (Fin 30) := [2,4,9,12,18,24,29]
private noncomputable def box205 : List (Fin 30) := [1,4,10,11,22,23,29]
private noncomputable def box206 : List (Fin 30) := [3,4,12,18,20,22,24]
private noncomputable def box207 : List (Fin 30) := [0,7,10,13,19,25,28]
private noncomputable def box208 : List (Fin 30) := [0,5,12,14,19,24,28]
private noncomputable def box209 : List (Fin 30) := [0,9,12,15,18,22,27]
private noncomputable def box210 : List (Fin 30) := [0,10,12,15,19,21,27]
private noncomputable def box211 : List (Fin 30) := [0,8,10,15,19,22,28]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(1080,box194),(240,box195),(1320,box196),(510,box197),(840,box198),(1020,box199),(30,box200),(930,box201),(120,box202),(690,box203),(300,box204),(150,box205),(870,box206),(270,box207),(270,box208),(540,box209),(90,box210),(120,box63),(510,box211)] [] 2310
private theorem checked30 : leaf30.checkCount tally 6 475020 mask28 pos28 neg9 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq28 checked30
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg9 := SignCertificate.splitExcludes box171 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg9 := SignCertificate.splitExcludes box149 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg9 := SignCertificate.splitExcludes box141 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg9 := SignCertificate.splitExcludes box132 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg9 := SignCertificate.splitExcludes box122 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg9 := SignCertificate.splitExcludes box110 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg9 := SignCertificate.splitExcludes box93 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg9 := SignCertificate.splitExcludes box82 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg9 := SignCertificate.splitExcludes box70 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.splitExcludes box64 (by decide) ok12 ok11
private noncomputable def box212 : List (Fin 30) := [2,7,9,12,16,20,26]
private noncomputable def pos31 := box212 :: pos9
private noncomputable def neg31 := box212 :: neg0
private noncomputable def mask31 := fullMask 1 box212 ||| mask9
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box212 ||| a) eq9
private noncomputable def box213 : List (Fin 30) := [1,6,11,14,21,25,29]
private noncomputable def box214 : List (Fin 30) := [1,5,13,15,22,24,29]
private noncomputable def box215 : List (Fin 30) := [4,5,8,15,22,23,29]
private noncomputable def box216 : List (Fin 30) := [5,6,15,18,21,22,25]
private noncomputable def box217 : List (Fin 30) := [5,7,8,15,18,25,28]
private noncomputable def box218 : List (Fin 30) := [4,6,11,13,18,24,28]
private noncomputable def box219 : List (Fin 30) := [4,5,11,15,18,24,28]
private noncomputable def box220 : List (Fin 30) := [4,7,8,14,18,24,29]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(120,box213),(180,box18),(270,box212),(30,box214),(30,box215),(60,box216),(30,box217),(30,box218),(90,box16),(30,box219),(30,box220)] [] 210
private theorem checked32 : leaf32.checkCount tally 6 475020 mask9 pos9 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos9 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq9 checked32
private noncomputable def box221 : List (Fin 30) := [4,6,7,9,17,21,26]
private noncomputable def pos33 := box221 :: pos31
private noncomputable def neg33 := box221 :: neg0
private noncomputable def mask33 := fullMask 1 box221 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box221 ||| a) eq31
private noncomputable def box222 : List (Fin 30) := [2,9,12,14,18,22,29]
private noncomputable def box223 : List (Fin 30) := [5,8,11,15,20,23,25]
private noncomputable def box224 : List (Fin 30) := [1,8,10,13,22,25,29]
private noncomputable def box225 : List (Fin 30) := [1,8,12,16,21,23,28]
private noncomputable def box226 : List (Fin 30) := [2,9,12,15,16,24,29]
private noncomputable def box227 : List (Fin 30) := [2,7,12,14,18,23,29]
private noncomputable def box228 : List (Fin 30) := [2,8,13,14,21,22,28]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(60,box18),(210,box221),(150,box17),(90,box222),(60,box223),(150,box16),(30,box224),(30,box225),(30,box226),(60,box227),(30,box228)] [] 210
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box229 : List (Fin 30) := [1,2,6,12,19,25,28]
private noncomputable def pos35 := box229 :: pos33
private noncomputable def neg35 := box229 :: neg0
private noncomputable def mask35 : Nat := unionDigits% 30 1 1 seedMask [1,2,5,12,16,24,29] [1,4,7,12,20,23,25] [2,7,8,9,18,21,27] [5,8,11,13,14,18,22] [0,8,11,15,19,20,27] [2,7,9,12,16,20,26] [4,6,7,9,17,21,26] [1,2,6,12,19,25,28]
private theorem cached35 : fullMask 1 box229 ||| mask33 = mask35 := by decide +kernel
private theorem eq35 : fullUnion 1 pos35 = mask35 := (congrArg (fun a => fullMask 1 box229 ||| a) eq33).trans cached35
private noncomputable def box230 : List (Fin 30) := [5,8,13,17,20,22,24]
private noncomputable def box231 : List (Fin 30) := [5,9,12,15,21,23,24]
private noncomputable def box232 : List (Fin 30) := [7,9,12,15,20,22,24]
private noncomputable def box233 : List (Fin 30) := [4,8,10,15,16,22,29]
private noncomputable def box234 : List (Fin 30) := [4,7,13,15,18,23,26]
private noncomputable def box235 : List (Fin 30) := [7,9,13,14,18,21,26]
private noncomputable def box236 : List (Fin 30) := [5,7,14,15,18,22,26]
private noncomputable def box237 : List (Fin 30) := [5,8,10,14,17,21,29]
private noncomputable def box238 : List (Fin 30) := [5,7,13,15,18,21,27]
private noncomputable def box239 : List (Fin 30) := [3,7,9,14,17,24,29]
private noncomputable def box240 : List (Fin 30) := [5,8,9,13,16,24,29]
private noncomputable def box241 : List (Fin 30) := [5,8,11,14,18,22,27]
private noncomputable def box242 : List (Fin 30) := [5,8,11,14,16,21,29]
private noncomputable def box243 : List (Fin 30) := [3,7,11,15,18,21,29]
private noncomputable def box244 : List (Fin 30) := [5,9,12,15,17,22,26]
private noncomputable def box245 : List (Fin 30) := [5,8,9,15,18,21,29]
private noncomputable def box246 : List (Fin 30) := [4,7,9,13,20,22,29]
private noncomputable def box247 : List (Fin 30) := [5,7,9,15,17,22,29]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(3360,box229),(2250,box18),(120,box230),(420,box231),(420,box232),(1470,box17),(990,box233),(690,box234),(900,box235),(120,box236),(120,box237),(30,box238),(540,box239),(390,box240),(1170,box241),(510,box242),(300,box243),(180,box244),(150,box245),(210,box246),(150,box247)] [(90,box63)] 3360
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box248 : List (Fin 30) := [2,5,8,11,16,22,29]
private noncomputable def pos37 := box248 :: pos35
private noncomputable def neg37 := box248 :: neg0
private noncomputable def mask37 := fullMask 1 box248 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box248 ||| a) eq35
private noncomputable def box249 : List (Fin 30) := [5,9,12,15,18,21,26]
private noncomputable def box250 : List (Fin 30) := [6,9,13,15,18,21,25]
private noncomputable def box251 : List (Fin 30) := [5,7,10,12,18,24,28]
private noncomputable def box252 : List (Fin 30) := [7,9,12,14,18,22,25]
private noncomputable def box253 : List (Fin 30) := [6,7,12,15,18,21,27]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(180,box18),(210,box248),(60,box249),(180,box16),(90,box131),(60,box17),(30,box250),(30,box251),(30,box252),(30,box253)] [] 210
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box254 : List (Fin 30) := [5,7,8,9,15,22,29]
private noncomputable def pos39 := box254 :: pos37
private noncomputable def neg39 := box254 :: neg0
private noncomputable def mask39 := fullMask 1 box254 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box254 ||| a) eq37
private noncomputable def box255 : List (Fin 30) := [5,10,12,14,19,21,25]
private noncomputable def box256 : List (Fin 30) := [2,6,10,13,21,25,28]
private noncomputable def box257 : List (Fin 30) := [6,8,12,13,18,21,27]
private noncomputable def box258 : List (Fin 30) := [2,6,12,14,18,25,28]
private noncomputable def box259 : List (Fin 30) := [5,6,13,14,18,21,28]
private noncomputable def box260 : List (Fin 30) := [2,11,12,14,18,21,29]
private noncomputable def box261 : List (Fin 30) := [2,9,13,17,21,22,25]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(180,box18),(180,box254),(30,box255),(30,box16),(30,box256),(30,box257),(210,box17),(90,box258),(30,box92),(30,box259),(30,box260),(30,box261)] [] 210
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box262 : List (Fin 30) := [5,7,9,13,16,21,25]
private noncomputable def pos41 := box262 :: pos39
private noncomputable def neg41 := box262 :: neg0
private noncomputable def mask41 := fullMask 1 box262 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box262 ||| a) eq39
private noncomputable def box263 : List (Fin 30) := [2,6,8,14,22,25,28]
private noncomputable def box264 : List (Fin 30) := [4,8,12,14,15,22,29]
private noncomputable def box265 : List (Fin 30) := [1,4,12,13,22,26,29]
private noncomputable def box266 : List (Fin 30) := [2,6,9,12,20,26,29]
private noncomputable def box267 : List (Fin 30) := [2,7,8,12,20,27,29]
private noncomputable def box268 : List (Fin 30) := [1,6,10,15,20,26,28]
private noncomputable def box269 : List (Fin 30) := [2,9,12,14,20,21,28]
private noncomputable def box270 : List (Fin 30) := [2,8,12,14,19,22,28]
private noncomputable def box271 : List (Fin 30) := [2,5,8,12,21,28,29]
private noncomputable def box272 : List (Fin 30) := [2,7,12,14,20,22,28]
private noncomputable def box273 : List (Fin 30) := [2,6,12,15,18,22,29]
private noncomputable def box274 : List (Fin 30) := [1,5,8,14,22,27,29]
private noncomputable def box275 : List (Fin 30) := [2,8,11,14,18,23,28]
private noncomputable def box276 : List (Fin 30) := [1,8,12,14,18,24,29]
private noncomputable def box277 : List (Fin 30) := [1,6,8,14,22,26,29]
private noncomputable def box278 : List (Fin 30) := [4,7,9,12,20,24,28]
private noncomputable def box279 : List (Fin 30) := [4,8,12,15,18,20,27]
private noncomputable def box280 : List (Fin 30) := [4,8,11,14,15,24,28]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(150,box263),(1170,box18),(1110,box262),(30,box264),(60,box265),(90,box266),(30,box267),(180,box268),(690,box17),(30,box269),(90,box16),(60,box270),(120,box271),(90,box272),(600,box273),(30,box274),(90,box275),(60,box276),(240,box277),(30,box278),(60,box279),(390,box280)] [] 1260
private theorem checked42 : leaf42.checkCount tally 6 475020 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box281 : List (Fin 30) := [2,8,12,14,15,18,28]
private noncomputable def pos43 := box281 :: pos41
private noncomputable def neg43 := box281 :: neg0
private noncomputable def mask43 := fullMask 1 box281 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box281 ||| a) eq41
private noncomputable def box282 : List (Fin 30) := [5,7,9,13,18,23,28]
private noncomputable def box283 : List (Fin 30) := [6,7,9,14,18,22,28]
private noncomputable def box284 : List (Fin 30) := [3,7,9,13,18,25,28]
private noncomputable def box285 : List (Fin 30) := [6,7,9,15,21,24,25]
private noncomputable def box286 : List (Fin 30) := [5,7,8,13,21,22,29]
private noncomputable def box287 : List (Fin 30) := [6,7,9,11,17,25,29]
private noncomputable def box288 : List (Fin 30) := [2,6,7,13,22,25,29]
private noncomputable def box289 : List (Fin 30) := [1,4,9,16,20,25,29]
private noncomputable def box290 : List (Fin 30) := [1,6,9,14,20,25,29]
private noncomputable def box291 : List (Fin 30) := [5,6,9,15,21,22,27]
private noncomputable def box292 : List (Fin 30) := [5,6,9,13,19,22,29]
private noncomputable def box293 : List (Fin 30) := [5,7,12,14,20,22,25]
private noncomputable def box294 : List (Fin 30) := [3,6,9,13,21,25,27]
private noncomputable def box295 : List (Fin 30) := [4,6,9,10,21,25,29]
private noncomputable def box296 : List (Fin 30) := [1,5,10,13,21,25,29]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(840,box17),(750,box18),(90,box282),(30,box283),(60,box284),(120,box285),(660,box281),(180,box286),(60,box287),(180,box288),(30,box289),(30,box290),(60,box291),(270,box292),(120,box293),(30,box294),(60,box295),(30,box296)] [] 840
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box297 : List (Fin 30) := [1,5,11,13,20,24,26]
private noncomputable def pos45 := box297 :: pos43
private noncomputable def neg45 := box297 :: neg0
private noncomputable def mask45 := fullMask 1 box297 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box297 ||| a) eq43
private noncomputable def box298 : List (Fin 30) := [1,6,9,15,18,25,29]
private noncomputable def box299 : List (Fin 30) := [2,7,12,15,18,22,27]
private noncomputable def box300 : List (Fin 30) := [2,6,10,12,16,27,29]
private noncomputable def box301 : List (Fin 30) := [2,7,8,14,17,25,29]
private noncomputable def box302 : List (Fin 30) := [4,9,11,13,15,22,29]
private noncomputable def box303 : List (Fin 30) := [2,6,9,14,20,23,28]
private noncomputable def box304 : List (Fin 30) := [4,7,10,16,19,22,25]
private noncomputable def box305 : List (Fin 30) := [2,5,9,16,19,22,29]
private noncomputable def box306 : List (Fin 30) := [4,7,9,12,19,22,29]
private noncomputable def box307 : List (Fin 30) := [4,7,9,14,18,21,29]
private noncomputable def box308 : List (Fin 30) := [4,8,12,14,16,21,28]
private noncomputable def box309 : List (Fin 30) := [3,6,9,13,16,25,29]
private noncomputable def box310 : List (Fin 30) := [3,7,10,15,18,21,28]
private noncomputable def box311 : List (Fin 30) := [5,7,11,15,18,22,25]
private noncomputable def box312 : List (Fin 30) := [5,8,9,12,15,25,29]
private noncomputable def box313 : List (Fin 30) := [2,8,12,15,20,22,25]
private noncomputable def box314 : List (Fin 30) := [2,6,8,13,21,23,29]
private noncomputable def box315 : List (Fin 30) := [1,6,8,15,21,25,28]
private noncomputable def box316 : List (Fin 30) := [3,6,9,16,18,22,28]
private noncomputable def box317 : List (Fin 30) := [4,6,9,15,18,22,28]
private noncomputable def box318 : List (Fin 30) := [2,6,9,15,19,22,29]
private noncomputable def box319 : List (Fin 30) := [6,7,10,16,18,22,25]
private noncomputable def box320 : List (Fin 30) := [1,7,10,14,21,22,29]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(25290,box18),(7620,box17),(4950,box298),(8040,box299),(1320,box300),(9360,box301),(360,box302),(27030,box297),(5880,box303),(1470,box304),(1560,box305),(2400,box306),(3720,box307),(13650,box308),(2040,box309),(2430,box310),(3090,box311),(2970,box312),(2820,box313),(3480,box314),(2370,box315),(3150,box316),(5430,box317),(2190,box318),(1740,box16),(3840,box319),(300,box320)] [] 34650
private theorem checked46 : leaf46.checkCount tally 6 475020 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box321 : List (Fin 30) := [1,9,13,15,17,25,26]
private noncomputable def box322 : List (Fin 30) := [2,4,8,14,19,26,28]
private noncomputable def box323 : List (Fin 30) := [2,10,12,14,17,22,26]
private noncomputable def box324 : List (Fin 30) := [2,5,7,10,22,25,29]
private noncomputable def box325 : List (Fin 30) := [2,5,7,12,20,25,29]
private noncomputable def box326 : List (Fin 30) := [4,9,12,15,16,22,24]
private noncomputable def box327 : List (Fin 30) := [4,5,12,14,16,23,28]
private noncomputable def box328 : List (Fin 30) := [5,7,9,13,18,21,28]
private noncomputable def box329 : List (Fin 30) := [3,8,9,13,18,23,27]
private noncomputable def box330 : List (Fin 30) := [3,6,10,15,18,21,27]
private noncomputable def box331 : List (Fin 30) := [3,5,9,15,20,21,28]
private noncomputable def box332 : List (Fin 30) := [3,7,8,13,15,25,29]
private noncomputable def box333 : List (Fin 30) := [2,8,14,15,18,21,25]
private noncomputable def box334 : List (Fin 30) := [1,7,11,15,18,23,28]
private noncomputable def box335 : List (Fin 30) := [1,8,13,15,20,24,25]
private noncomputable def box336 : List (Fin 30) := [1,6,8,15,19,23,29]
private noncomputable def box337 : List (Fin 30) := [6,8,13,15,17,20,23]
private noncomputable def box338 : List (Fin 30) := [1,3,9,14,21,25,29]
private noncomputable def box339 : List (Fin 30) := [1,4,12,13,22,25,28]
private noncomputable def box340 : List (Fin 30) := [1,6,12,14,18,24,28]
private noncomputable def box341 : List (Fin 30) := [1,6,9,14,22,25,27]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(900,box321),(6480,box322),(20520,box323),(12390,box324),(8760,box325),(31170,box17),(8100,box326),(960,box327),(27870,box328),(1290,box329),(13080,box330),(1050,box331),(22920,box18),(6570,box332),(2880,box333),(1980,box334),(3390,box335),(17190,box336),(6690,box337),(6120,box338),(4320,box339),(8370,box340),(5700,box341)] [] 51030
private theorem checked47 : leaf47.checkCount tally 6 475020 mask45 pos45 neg0 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq45 checked47
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg0 := SignCertificate.splitExcludes box297 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg0 := SignCertificate.splitExcludes box281 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg0 := SignCertificate.splitExcludes box262 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg0 := SignCertificate.splitExcludes box254 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg0 := SignCertificate.splitExcludes box248 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg0 := SignCertificate.splitExcludes box229 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg0 := SignCertificate.splitExcludes box221 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box212 (by decide) ok33 ok32
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box63 (by decide) ok31 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box57 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box49 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box38 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box19 (by decide) ok3 ok2
private noncomputable def box342 : List (Fin 30) := [2,6,8,15,18,21,22]
private noncomputable def pos48 := box342 :: pos0
private noncomputable def neg48 := box342 :: seedNeg
private noncomputable def mask48 := fullMask 1 box342 ||| mask0
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box342 ||| a) eq0
private noncomputable def box343 : List (Fin 30) := [1,8,10,13,23,26,29]
private noncomputable def box344 : List (Fin 30) := [5,6,10,12,17,27,29]
private noncomputable def box345 : List (Fin 30) := [4,7,9,13,17,25,29]
private noncomputable def box346 : List (Fin 30) := [5,9,10,12,20,25,27]
private noncomputable def box347 : List (Fin 30) := [5,8,10,12,17,27,28]
private noncomputable def box348 : List (Fin 30) := [4,9,11,12,17,23,29]
private noncomputable def box349 : List (Fin 30) := [4,9,12,14,17,23,27]
private noncomputable def box350 : List (Fin 30) := [1,7,9,14,22,28,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(330,box16),(510,box342),(60,box343),(390,box17),(240,box344),(30,box345),(90,box346),(30,box347),(30,box348),(30,box349),(60,box350)] [] 420
private theorem checked49 : leaf49.checkCount tally 6 475020 mask0 pos0 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos0 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq0 checked49
private noncomputable def box351 : List (Fin 30) := [1,2,5,12,17,23,29]
private noncomputable def pos50 := box351 :: pos48
private noncomputable def neg50 := box351 :: seedNeg
private noncomputable def mask50 := fullMask 1 box351 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box351 ||| a) eq48
private noncomputable def box352 : List (Fin 30) := [5,8,11,15,19,22,26]
private noncomputable def box353 : List (Fin 30) := [6,8,9,16,21,22,27]
private noncomputable def box354 : List (Fin 30) := [4,7,11,16,19,21,28]
private noncomputable def box355 : List (Fin 30) := [4,7,10,15,19,22,28]
private noncomputable def box356 : List (Fin 30) := [6,8,13,14,18,21,27]
private noncomputable def box357 : List (Fin 30) := [4,7,10,14,19,25,27]
private noncomputable def box358 : List (Fin 30) := [6,9,10,15,20,21,27]
private noncomputable def box359 : List (Fin 30) := [3,8,10,18,21,22,27]
private noncomputable def box360 : List (Fin 30) := [6,8,10,18,19,22,26]
private noncomputable def box361 : List (Fin 30) := [3,8,9,13,20,25,28]
private noncomputable def box362 : List (Fin 30) := [3,7,9,16,21,25,27]
private noncomputable def box363 : List (Fin 30) := [3,7,10,14,18,25,28]
private noncomputable def box364 : List (Fin 30) := [7,9,13,15,18,22,25]
private noncomputable def box365 : List (Fin 30) := [3,8,9,16,18,25,28]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(210,box16),(630,box351),(180,box352),(90,box353),(30,box354),(90,box355),(150,box356),(90,box357),(180,box358),(420,box17),(60,box359),(30,box360),(90,box361),(60,box362),(180,box363),(180,box364),(30,box365)] [] 630
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box366 : List (Fin 30) := [0,7,12,15,18,21,26]
private noncomputable def pos52 := box366 :: pos50
private noncomputable def neg52 := box366 :: seedNeg
private noncomputable def mask52 := fullMask 1 box366 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box366 ||| a) eq50
private noncomputable def box367 : List (Fin 30) := [3,5,6,9,17,23,29]
private noncomputable def pos53 := box367 :: pos50
private noncomputable def neg53 := box367 :: neg52
private noncomputable def mask53 := fullMask 1 box367 ||| mask50
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box367 ||| a) eq50
private noncomputable def box368 : List (Fin 30) := [2,8,13,17,19,25,26]
private noncomputable def box369 : List (Fin 30) := [8,10,11,16,20,21,25]
private noncomputable def box370 : List (Fin 30) := [2,8,10,14,20,24,28]
private noncomputable def box371 : List (Fin 30) := [2,8,10,13,21,25,28]
private noncomputable def box372 : List (Fin 30) := [2,9,10,14,22,25,27]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(30,box368),(420,box367),(210,box16),(120,box369),(210,box17),(540,box366),(150,box370),(60,box371),(60,box372)] [] 420
private theorem checked54 : leaf54.checkCount tally 6 475020 mask50 pos50 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos50 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq50 checked54
private noncomputable def box373 : List (Fin 30) := [2,5,9,12,17,19,28]
private noncomputable def pos55 := box373 :: pos53
private noncomputable def neg55 := box373 :: neg52
private noncomputable def mask55 := fullMask 1 box373 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box373 ||| a) eq53
private noncomputable def box374 : List (Fin 30) := [6,8,10,14,18,22,27]
private noncomputable def box375 : List (Fin 30) := [7,8,10,15,21,23,25]
private noncomputable def box376 : List (Fin 30) := [3,5,8,14,22,25,29]
private noncomputable def box377 : List (Fin 30) := [1,8,10,13,23,25,29]
private noncomputable def box378 : List (Fin 30) := [3,6,8,19,23,25,27]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(30,box16),(30,box374),(300,box373),(150,box366),(210,box17),(60,box375),(60,box376),(30,box377),(30,box378)] [] 210
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box379 : List (Fin 30) := [2,3,6,8,20,25,29]
private noncomputable def pos57 := box379 :: pos55
private noncomputable def neg57 := box379 :: neg52
private noncomputable def mask57 := fullMask 1 box379 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box379 ||| a) eq55
private noncomputable def box380 : List (Fin 30) := [4,8,10,13,19,22,28]
private noncomputable def box381 : List (Fin 30) := [5,10,11,16,20,23,24]
private noncomputable def box382 : List (Fin 30) := [3,9,10,16,17,23,28]
private noncomputable def box383 : List (Fin 30) := [4,8,11,14,17,22,28]
private noncomputable def box384 : List (Fin 30) := [4,10,11,14,17,22,27]
private noncomputable def box385 : List (Fin 30) := [5,9,12,16,19,23,24]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(90,box16),(210,box379),(60,box17),(270,box366),(30,box380),(30,box381),(60,box382),(30,box383),(90,box384),(30,box385)] [] 210
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box386 : List (Fin 30) := [1,2,9,13,17,23,29]
private noncomputable def pos59 := box386 :: pos57
private noncomputable def neg59 := box386 :: neg52
private noncomputable def mask59 := fullMask 1 box386 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box386 ||| a) eq57
private noncomputable def box387 : List (Fin 30) := [4,6,12,14,18,22,28]
private noncomputable def box388 : List (Fin 30) := [5,8,11,15,19,22,25]
private noncomputable def box389 : List (Fin 30) := [6,8,10,12,19,22,28]
private noncomputable def box390 : List (Fin 30) := [5,6,8,15,20,24,28]
private noncomputable def box391 : List (Fin 30) := [5,7,10,16,19,22,26]
private noncomputable def box392 : List (Fin 30) := [3,7,10,14,19,25,27]
private noncomputable def box393 : List (Fin 30) := [3,6,10,16,20,22,28]
private noncomputable def box394 : List (Fin 30) := [3,5,10,17,21,24,27]
private noncomputable def box395 : List (Fin 30) := [5,6,8,14,21,24,28]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(60,box387),(210,box386),(150,box17),(120,box366),(60,box388),(30,box389),(30,box390),(30,box391),(90,box392),(30,box393),(30,box394),(60,box395)] [] 210
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box396 : List (Fin 30) := [2,4,6,10,20,24,29]
private noncomputable def pos61 := box396 :: pos59
private noncomputable def neg61 := box396 :: neg52
private noncomputable def mask61 : Nat := unionDigits% 30 1 1 seedMask [0,3,10,17,19,23,27] [2,6,8,15,18,21,22] [1,2,5,12,17,23,29] [3,5,6,9,17,23,29] [2,5,9,12,17,19,28] [2,3,6,8,20,25,29] [1,2,9,13,17,23,29] [2,4,6,10,20,24,29]
private theorem cached61 : fullMask 1 box396 ||| mask59 = mask61 := by decide +kernel
private theorem eq61 : fullUnion 1 pos61 = mask61 := (congrArg (fun a => fullMask 1 box396 ||| a) eq59).trans cached61
private noncomputable def box397 : List (Fin 30) := [6,8,9,14,17,23,28]
private noncomputable def box398 : List (Fin 30) := [3,5,11,16,22,23,27]
private noncomputable def box399 : List (Fin 30) := [5,9,11,15,17,23,25]
private noncomputable def box400 : List (Fin 30) := [3,9,11,16,17,22,27]
private noncomputable def box401 : List (Fin 30) := [4,9,11,14,16,23,27]
private noncomputable def box402 : List (Fin 30) := [4,7,9,14,19,23,28]
private noncomputable def box403 : List (Fin 30) := [5,8,9,13,20,22,28]
private noncomputable def box404 : List (Fin 30) := [3,8,11,15,17,23,27]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(120,box16),(210,box396),(30,box397),(270,box366),(30,box398),(60,box399),(30,box400),(30,box17),(30,box401),(30,box402),(30,box403),(30,box404)] [] 210
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box405 : List (Fin 30) := [4,6,8,11,17,20,27]
private noncomputable def pos63 := box405 :: pos61
private noncomputable def neg63 := box405 :: neg52
private noncomputable def mask63 := fullMask 1 box405 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box405 ||| a) eq61
private noncomputable def box406 : List (Fin 30) := [2,9,12,16,20,23,25]
private noncomputable def box407 : List (Fin 30) := [3,5,10,15,19,23,29]
private noncomputable def box408 : List (Fin 30) := [2,9,10,13,22,23,28]
private noncomputable def box409 : List (Fin 30) := [2,5,10,14,22,24,29]
private noncomputable def box410 : List (Fin 30) := [2,5,9,14,22,25,29]
private noncomputable def box411 : List (Fin 30) := [1,7,10,16,21,23,29]
private noncomputable def box412 : List (Fin 30) := [1,5,10,15,24,25,29]
private noncomputable def box413 : List (Fin 30) := [1,5,9,18,22,25,29]
private noncomputable def box414 : List (Fin 30) := [2,5,9,16,23,25,28]
private noncomputable def box415 : List (Fin 30) := [3,8,10,15,19,23,26]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(150,box16),(210,box405),(60,box406),(180,box366),(30,box407),(30,box408),(60,box409),(30,box410),(30,box411),(30,box412),(30,box413),(30,box414),(30,box415)] [] 210
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box416 : List (Fin 30) := [1,4,8,11,17,24,29]
private noncomputable def pos65 := box416 :: pos63
private noncomputable def neg65 := box416 :: neg52
private noncomputable def mask65 := fullMask 1 box416 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box416 ||| a) eq63
private noncomputable def box417 : List (Fin 30) := [2,6,9,17,21,25,27]
private noncomputable def box418 : List (Fin 30) := [3,6,14,15,18,22,27]
private noncomputable def box419 : List (Fin 30) := [2,7,10,16,20,23,27]
private noncomputable def box420 : List (Fin 30) := [6,8,10,13,19,22,26]
private noncomputable def box421 : List (Fin 30) := [5,8,10,14,21,22,25]
private noncomputable def box422 : List (Fin 30) := [3,6,10,13,21,23,28]
private noncomputable def box423 : List (Fin 30) := [2,6,13,15,19,23,27]
private noncomputable def box424 : List (Fin 30) := [5,9,13,15,20,22,23]
private noncomputable def box425 : List (Fin 30) := [5,9,12,16,20,22,23]
private noncomputable def box426 : List (Fin 30) := [2,6,12,15,20,22,28]
private noncomputable def box427 : List (Fin 30) := [4,5,13,16,19,22,27]
private noncomputable def box428 : List (Fin 30) := [4,8,9,15,20,22,27]
private noncomputable def box429 : List (Fin 30) := [3,5,10,16,20,25,27]
private noncomputable def box430 : List (Fin 30) := [3,5,9,16,20,24,28]
private noncomputable def box431 : List (Fin 30) := [3,8,10,15,20,22,26]
private noncomputable def box432 : List (Fin 30) := [3,5,9,14,20,26,28]
private noncomputable def box433 : List (Fin 30) := [5,6,10,14,19,23,27]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(690,box417),(180,box418),(2250,box16),(4830,box416),(1110,box419),(3960,box366),(240,box420),(750,box421),(630,box422),(810,box423),(810,box424),(30,box425),(840,box426),(90,box427),(270,box428),(240,box429),(900,box430),(420,box431),(210,box432),(1440,box433)] [] 4830
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box434 : List (Fin 30) := [1,3,6,11,15,28,29]
private noncomputable def pos67 := box434 :: pos65
private noncomputable def neg67 := box434 :: neg52
private noncomputable def mask67 := fullMask 1 box434 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box434 ||| a) eq65
private noncomputable def box435 : List (Fin 30) := [3,9,13,17,19,21,24]
private noncomputable def box436 : List (Fin 30) := [4,9,10,14,18,21,27]
private noncomputable def box437 : List (Fin 30) := [5,8,10,13,18,22,27]
private noncomputable def box438 : List (Fin 30) := [2,8,13,17,19,22,25]
private noncomputable def box439 : List (Fin 30) := [4,7,10,14,21,24,25]
private noncomputable def box440 : List (Fin 30) := [4,6,10,17,22,23,25]
private noncomputable def box441 : List (Fin 30) := [5,7,10,16,20,22,25]
private noncomputable def box442 : List (Fin 30) := [5,8,10,14,20,22,25]
private noncomputable def box443 : List (Fin 30) := [2,7,9,18,21,23,27]
private noncomputable def box444 : List (Fin 30) := [2,5,9,17,21,23,29]
private noncomputable def box445 : List (Fin 30) := [5,8,12,14,18,23,24]
private noncomputable def box446 : List (Fin 30) := [5,8,9,14,18,23,27]
private noncomputable def box447 : List (Fin 30) := [4,7,9,14,19,24,27]
private noncomputable def box448 : List (Fin 30) := [4,7,10,13,19,23,27]
private noncomputable def box449 : List (Fin 30) := [2,6,10,17,21,23,27]
private noncomputable def box450 : List (Fin 30) := [2,9,10,14,19,24,27]
private noncomputable def box451 : List (Fin 30) := [5,7,10,14,17,23,27]
private noncomputable def box452 : List (Fin 30) := [4,5,13,17,21,23,25]
private noncomputable def box453 : List (Fin 30) := [2,5,10,17,21,23,28]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(180,box435),(1920,box434),(1290,box17),(990,box366),(90,box436),(60,box437),(1170,box438),(60,box439),(30,box440),(30,box441),(780,box442),(270,box443),(180,box444),(240,box445),(450,box446),(180,box447),(420,box448),(150,box449),(150,box450),(150,box451),(30,box452),(180,box453)] [] 2100
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box454 : List (Fin 30) := [1,8,10,12,18,21,25]
private noncomputable def pos69 := box454 :: pos67
private noncomputable def neg69 := box454 :: neg52
private noncomputable def mask69 := fullMask 1 box454 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box454 ||| a) eq67
private noncomputable def box455 : List (Fin 30) := [2,5,12,18,19,22,28]
private noncomputable def box456 : List (Fin 30) := [5,7,9,15,20,22,26]
private noncomputable def box457 : List (Fin 30) := [3,6,9,13,17,27,29]
private noncomputable def box458 : List (Fin 30) := [3,7,9,15,17,23,29]
private noncomputable def box459 : List (Fin 30) := [4,6,9,15,17,23,29]
private noncomputable def box460 : List (Fin 30) := [4,6,9,15,20,22,28]
private noncomputable def box461 : List (Fin 30) := [2,6,14,17,18,22,27]
private noncomputable def box462 : List (Fin 30) := [2,5,14,15,20,22,28]
private noncomputable def box463 : List (Fin 30) := [2,6,13,16,17,23,28]
private noncomputable def box464 : List (Fin 30) := [3,5,11,16,19,23,27]
private noncomputable def box465 : List (Fin 30) := [2,4,7,17,23,26,29]
private noncomputable def box466 : List (Fin 30) := [2,5,7,15,21,27,29]
private noncomputable def box467 : List (Fin 30) := [5,7,9,14,17,23,28]
private noncomputable def box468 : List (Fin 30) := [2,7,11,14,19,23,27]
private noncomputable def box469 : List (Fin 30) := [2,6,13,15,17,22,29]
private noncomputable def box470 : List (Fin 30) := [2,6,7,14,22,26,29]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(90,box455),(570,box456),(1470,box16),(3570,box454),(2100,box17),(240,box366),(1020,box457),(60,box458),(660,box459),(570,box460),(180,box461),(330,box462),(420,box463),(1020,box464),(240,box465),(870,box466),(690,box467),(480,box468),(300,box469),(420,box470)] [] 3570
private theorem checked70 : leaf70.checkCount tally 6 475020 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box471 : List (Fin 30) := [4,7,11,13,15,17,23]
private noncomputable def pos71 := box471 :: pos69
private noncomputable def neg71 := box471 :: neg52
private noncomputable def mask71 := fullMask 1 box471 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box471 ||| a) eq69
private noncomputable def box472 : List (Fin 30) := [3,6,9,12,20,24,29]
private noncomputable def box473 : List (Fin 30) := [2,8,9,16,19,24,27]
private noncomputable def box474 : List (Fin 30) := [2,5,9,16,20,23,29]
private noncomputable def box475 : List (Fin 30) := [1,5,9,17,22,25,28]
private noncomputable def box476 : List (Fin 30) := [3,6,10,14,19,22,28]
private noncomputable def box477 : List (Fin 30) := [2,5,10,12,22,25,29]
private noncomputable def box478 : List (Fin 30) := [1,5,8,16,23,25,29]
private noncomputable def box479 : List (Fin 30) := [3,8,10,12,19,25,27]
private noncomputable def box480 : List (Fin 30) := [2,6,10,18,21,22,27]
private noncomputable def box481 : List (Fin 30) := [1,6,9,14,20,26,29]
private noncomputable def box482 : List (Fin 30) := [1,5,8,18,20,26,29]
private noncomputable def box483 : List (Fin 30) := [2,5,8,16,21,25,28]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(30,box472),(150,box471),(60,box17),(90,box366),(30,box473),(90,box16),(30,box474),(60,box475),(30,box476),(30,box477),(30,box478),(60,box479),(90,box480),(60,box481),(30,box482),(30,box483)] [] 210
private theorem checked72 : leaf72.checkCount tally 6 475020 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box484 : List (Fin 30) := [1,3,9,13,22,25,27]
private noncomputable def pos73 := box484 :: pos71
private noncomputable def neg73 := box484 :: neg52
private noncomputable def mask73 := fullMask 1 box484 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box484 ||| a) eq71
private noncomputable def box485 : List (Fin 30) := [5,6,9,16,19,20,29]
private noncomputable def box486 : List (Fin 30) := [2,6,10,14,18,23,29]
private noncomputable def box487 : List (Fin 30) := [2,5,10,17,19,23,28]
private noncomputable def box488 : List (Fin 30) := [4,8,11,14,17,19,29]
private noncomputable def box489 : List (Fin 30) := [6,8,11,15,17,22,24]
private noncomputable def box490 : List (Fin 30) := [4,8,12,16,18,21,24]
private noncomputable def box491 : List (Fin 30) := [2,6,8,14,20,24,29]
private noncomputable def box492 : List (Fin 30) := [5,8,10,12,16,23,28]
private noncomputable def box493 : List (Fin 30) := [4,5,8,16,20,23,28]
private noncomputable def box494 : List (Fin 30) := [5,8,11,12,17,20,29]
private noncomputable def box495 : List (Fin 30) := [4,7,11,15,16,21,28]
private noncomputable def box496 : List (Fin 30) := [3,6,10,14,17,24,28]
private noncomputable def box497 : List (Fin 30) := [5,7,9,14,17,22,28]
private noncomputable def box498 : List (Fin 30) := [5,6,10,16,19,23,25]
private noncomputable def box499 : List (Fin 30) := [4,6,10,13,19,23,27]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(30,box16),(300,box366),(150,box17),(30,box485),(360,box484),(90,box486),(180,box487),(90,box488),(30,box489),(30,box490),(150,box491),(30,box492),(30,box493),(60,box494),(90,box495),(30,box496),(30,box497),(60,box498),(30,box499)] [] 420
private theorem checked74 : leaf74.checkCount tally 6 475020 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box500 : List (Fin 30) := [3,5,8,15,20,23,28]
private noncomputable def box501 : List (Fin 30) := [3,6,10,12,19,23,28]
private noncomputable def box502 : List (Fin 30) := [3,6,10,14,17,24,27]
private noncomputable def box503 : List (Fin 30) := [2,5,9,14,18,25,29]
private noncomputable def box504 : List (Fin 30) := [2,6,10,14,19,24,27]
private noncomputable def box505 : List (Fin 30) := [2,6,10,16,19,22,27]
private noncomputable def box506 : List (Fin 30) := [2,5,8,17,19,23,29]
private noncomputable def box507 : List (Fin 30) := [2,6,8,13,19,25,29]
private noncomputable def box508 : List (Fin 30) := [3,6,9,13,19,25,27]
private noncomputable def box509 : List (Fin 30) := [2,5,9,15,21,23,28]
private noncomputable def box510 : List (Fin 30) := [2,7,12,14,17,22,27]
private noncomputable def box511 : List (Fin 30) := [2,8,11,14,17,22,27]
private noncomputable def box512 : List (Fin 30) := [4,7,10,14,18,23,25]
private noncomputable def box513 : List (Fin 30) := [2,5,10,14,20,22,29]
private noncomputable def box514 : List (Fin 30) := [1,5,8,16,21,25,29]
private noncomputable def box515 : List (Fin 30) := [3,7,10,13,17,22,28]
private noncomputable def box516 : List (Fin 30) := [3,9,10,13,17,22,27]
private noncomputable def box517 : List (Fin 30) := [1,5,9,15,20,25,29]
private noncomputable def box518 : List (Fin 30) := [4,8,9,12,17,23,28]
private noncomputable def box519 : List (Fin 30) := [5,8,11,13,17,22,25]
private noncomputable def box520 : List (Fin 30) := [3,8,9,14,17,22,28]
private noncomputable def box521 : List (Fin 30) := [1,6,8,14,22,25,29]
private noncomputable def box522 : List (Fin 30) := [4,6,9,14,18,23,27]
private noncomputable def box523 : List (Fin 30) := [3,5,9,14,18,23,29]
private noncomputable def box524 : List (Fin 30) := [2,6,9,14,18,23,29]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(1890,box16),(6090,box366),(60,box500),(2190,box501),(270,box502),(90,box503),(660,box504),(990,box505),(1350,box506),(1230,box507),(1140,box508),(6630,box17),(1530,box509),(120,box510),(1050,box511),(930,box512),(990,box513),(1830,box514),(2310,box515),(1110,box516),(1770,box517),(1050,box518),(1770,box519),(420,box520),(690,box521),(840,box522),(60,box523),(1440,box524)] [] 9450
private theorem checked75 : leaf75.checkCount tally 6 475020 mask73 pos73 neg52 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq73 checked75
private theorem ok73 : SignCertificate.Excludes 29 6 pos71 neg52 := SignCertificate.splitExcludes box484 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 29 6 pos69 neg52 := SignCertificate.splitExcludes box471 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg52 := SignCertificate.splitExcludes box454 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg52 := SignCertificate.splitExcludes box434 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg52 := SignCertificate.splitExcludes box416 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg52 := SignCertificate.splitExcludes box405 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg52 := SignCertificate.splitExcludes box396 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg52 := SignCertificate.splitExcludes box386 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg52 := SignCertificate.splitExcludes box379 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg52 := SignCertificate.splitExcludes box373 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.splitExcludes box367 (by decide) ok55 ok54
private noncomputable def box525 : List (Fin 30) := [0,3,8,14,20,24,29]
private noncomputable def pos76 := box525 :: pos52
private noncomputable def neg76 := box525 :: seedNeg
private noncomputable def mask76 := fullMask 1 box525 ||| mask52
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box525 ||| a) eq52
private noncomputable def box526 : List (Fin 30) := [1,5,11,15,17,21,26]
private noncomputable def pos77 := box526 :: pos52
private noncomputable def neg77 := box526 :: neg76
private noncomputable def mask77 := fullMask 1 box526 ||| mask52
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box526 ||| a) eq52
private noncomputable def box527 : List (Fin 30) := [4,7,10,13,19,23,28]
private noncomputable def box528 : List (Fin 30) := [4,7,9,13,21,25,27]
private noncomputable def box529 : List (Fin 30) := [2,6,10,16,19,25,28]
private noncomputable def box530 : List (Fin 30) := [4,9,10,18,21,23,25]
private noncomputable def box531 : List (Fin 30) := [4,8,10,13,18,25,27]
private noncomputable def box532 : List (Fin 30) := [6,7,9,13,19,23,28]
private noncomputable def box533 : List (Fin 30) := [4,7,9,12,20,25,28]
private noncomputable def box534 : List (Fin 30) := [8,9,10,16,19,23,25]
private noncomputable def box535 : List (Fin 30) := [2,7,9,12,21,25,29]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(180,box525),(360,box526),(90,box527),(30,box528),(30,box529),(30,box530),(30,box531),(30,box532),(30,box533),(30,box16),(30,box534),(30,box535)] [] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask52 pos52 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos52 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq52 checked78
private noncomputable def box536 : List (Fin 30) := [5,6,7,9,12,22,27]
private noncomputable def pos79 := box536 :: pos77
private noncomputable def neg79 := box536 :: neg76
private noncomputable def mask79 := fullMask 1 box536 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box536 ||| a) eq77
private noncomputable def box537 : List (Fin 30) := [2,8,12,17,21,23,26]
private noncomputable def box538 : List (Fin 30) := [2,6,12,16,18,23,29]
private noncomputable def box539 : List (Fin 30) := [1,10,13,17,18,23,29]
private noncomputable def box540 : List (Fin 30) := [5,10,14,16,18,21,25]
private noncomputable def box541 : List (Fin 30) := [4,10,15,16,19,21,25]
private noncomputable def box542 : List (Fin 30) := [2,11,12,17,19,21,28]
private noncomputable def box543 : List (Fin 30) := [2,8,13,15,19,21,29]
private noncomputable def box544 : List (Fin 30) := [2,7,14,16,19,21,29]
private noncomputable def box545 : List (Fin 30) := [2,11,15,17,20,23,25]
private noncomputable def box546 : List (Fin 30) := [2,10,13,18,21,23,25]
private noncomputable def box547 : List (Fin 30) := [2,8,10,17,19,23,28]
private noncomputable def box548 : List (Fin 30) := [3,9,10,15,18,21,29]
private noncomputable def box549 : List (Fin 30) := [2,8,16,17,18,23,27]
private noncomputable def box550 : List (Fin 30) := [2,8,13,17,18,22,28]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(2460,box536),(630,box525),(1380,box16),(210,box537),(2310,box17),(60,box538),(720,box539),(60,box540),(210,box541),(60,box542),(540,box543),(60,box544),(150,box545),(300,box546),(270,box547),(510,box548),(60,box549),(810,box550)] [] 2520
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box551 : List (Fin 30) := [1,6,9,10,14,23,28]
private noncomputable def pos81 := box551 :: pos79
private noncomputable def neg81 := box551 :: neg76
private noncomputable def mask81 := fullMask 1 box551 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box551 ||| a) eq79
private noncomputable def box552 : List (Fin 30) := [3,7,12,16,19,22,27]
private noncomputable def box553 : List (Fin 30) := [4,7,11,17,18,22,27]
private noncomputable def box554 : List (Fin 30) := [2,7,13,15,18,22,29]
private noncomputable def box555 : List (Fin 30) := [5,8,13,17,19,21,25]
private noncomputable def box556 : List (Fin 30) := [5,8,11,15,18,21,27]
private noncomputable def box557 : List (Fin 30) := [2,5,12,13,18,27,29]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(90,box525),(30,box16),(210,box551),(90,box552),(60,box553),(210,box17),(60,box554),(90,box555),(30,box556),(30,box557)] [] 210
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box558 : List (Fin 30) := [1,4,7,11,19,21,28]
private noncomputable def pos83 := box558 :: pos81
private noncomputable def neg83 := box558 :: neg76
private noncomputable def mask83 : Nat := unionDigits% 30 1 1 seedMask [0,3,10,17,19,23,27] [2,6,8,15,18,21,22] [1,2,5,12,17,23,29] [0,7,12,15,18,21,26] [1,5,11,15,17,21,26] [5,6,7,9,12,22,27] [1,6,9,10,14,23,28] [1,4,7,11,19,21,28]
private theorem cached83 : fullMask 1 box558 ||| mask81 = mask83 := by decide +kernel
private theorem eq83 : fullUnion 1 pos83 = mask83 := (congrArg (fun a => fullMask 1 box558 ||| a) eq81).trans cached83
private noncomputable def box559 : List (Fin 30) := [5,6,12,15,18,23,27]
private noncomputable def box560 : List (Fin 30) := [2,9,13,16,18,23,27]
private noncomputable def box561 : List (Fin 30) := [4,10,12,15,18,23,25]
private noncomputable def box562 : List (Fin 30) := [5,9,10,15,17,25,26]
private noncomputable def box563 : List (Fin 30) := [2,10,14,15,17,25,27]
private noncomputable def box564 : List (Fin 30) := [3,10,12,14,17,23,27]
private noncomputable def box565 : List (Fin 30) := [5,10,13,16,17,22,25]
private noncomputable def box566 : List (Fin 30) := [2,6,13,17,22,24,26]
private noncomputable def box567 : List (Fin 30) := [3,9,13,16,18,22,26]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(150,box525),(270,box558),(60,box559),(90,box560),(30,box561),(90,box562),(30,box563),(30,box564),(30,box565),(30,box566),(60,box17),(30,box567)] [] 210
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box568 : List (Fin 30) := [0,5,7,12,22,25,27]
private noncomputable def pos85 := box568 :: pos83
private noncomputable def neg85 := box568 :: neg76
private noncomputable def mask85 := fullMask 1 box568 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box568 ||| a) eq83
private noncomputable def box569 : List (Fin 30) := [2,3,8,13,18,21,29]
private noncomputable def pos86 := box569 :: pos83
private noncomputable def neg86 := box569 :: neg85
private noncomputable def mask86 := fullMask 1 box569 ||| mask83
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box569 ||| a) eq83
private noncomputable def box570 : List (Fin 30) := [6,9,12,15,17,19,28]
private noncomputable def box571 : List (Fin 30) := [6,8,10,15,17,22,27]
private noncomputable def box572 : List (Fin 30) := [1,10,14,17,19,23,28]
private noncomputable def box573 : List (Fin 30) := [7,11,15,16,19,22,23]
private noncomputable def box574 : List (Fin 30) := [6,9,10,14,19,22,26]
private noncomputable def box575 : List (Fin 30) := [5,9,10,15,20,23,25]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(210,box569),(180,box568),(180,box17),(30,box16),(90,box570),(60,box571),(30,box397),(30,box572),(30,box573),(30,box574),(30,box575)] [] 210
private theorem checked87 : leaf87.checkCount tally 6 475020 mask83 pos83 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos83 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq83 checked87
private noncomputable def box576 : List (Fin 30) := [2,4,9,16,17,23,26]
private noncomputable def pos88 := box576 :: pos86
private noncomputable def neg88 := box576 :: neg85
private noncomputable def mask88 := fullMask 1 box576 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box576 ||| a) eq86
private noncomputable def box577 : List (Fin 30) := [6,8,10,15,18,19,29]
private noncomputable def box578 : List (Fin 30) := [4,6,11,15,20,21,28]
private noncomputable def box579 : List (Fin 30) := [1,10,14,17,20,21,29]
private noncomputable def box580 : List (Fin 30) := [1,8,14,15,21,23,28]
private noncomputable def box581 : List (Fin 30) := [6,9,13,14,15,21,28]
private noncomputable def box582 : List (Fin 30) := [6,11,12,15,19,21,24]
private noncomputable def box583 : List (Fin 30) := [6,9,13,15,19,21,24]
private noncomputable def box584 : List (Fin 30) := [6,8,11,13,18,20,28]
private noncomputable def box585 : List (Fin 30) := [3,10,11,14,18,21,28]
private noncomputable def box586 : List (Fin 30) := [5,7,11,13,19,21,28]
private noncomputable def box587 : List (Fin 30) := [7,11,13,17,19,21,23]
private noncomputable def box588 : List (Fin 30) := [6,9,11,15,19,20,26]
private noncomputable def box589 : List (Fin 30) := [5,10,11,14,18,20,27]
private noncomputable def box590 : List (Fin 30) := [2,9,11,15,19,22,28]
private noncomputable def box591 : List (Fin 30) := [8,10,11,15,18,19,27]
private noncomputable def box592 : List (Fin 30) := [6,8,11,14,17,21,27]
private noncomputable def box593 : List (Fin 30) := [5,6,10,14,19,21,29]
private noncomputable def box594 : List (Fin 30) := [1,9,12,15,21,22,29]
private noncomputable def box595 : List (Fin 30) := [6,9,11,16,18,21,25]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(3180,box525),(4230,box568),(5550,box576),(840,box577),(120,box578),(180,box579),(60,box580),(390,box581),(120,box582),(360,box583),(2370,box16),(1110,box584),(120,box585),(1380,box586),(60,box587),(120,box588),(960,box589),(120,box590),(150,box591),(330,box592),(150,box593),(1320,box594),(1080,box595)] [] 5670
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box596 : List (Fin 30) := [4,8,11,15,17,20,23]
private noncomputable def pos90 := box596 :: pos88
private noncomputable def neg90 := box596 :: neg85
private noncomputable def mask90 := fullMask 1 box596 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box596 ||| a) eq88
private noncomputable def box597 : List (Fin 30) := [2,5,10,16,19,26,28]
private noncomputable def box598 : List (Fin 30) := [6,9,10,15,18,21,26]
private noncomputable def box599 : List (Fin 30) := [2,6,13,18,19,21,29]
private noncomputable def box600 : List (Fin 30) := [2,6,9,16,18,25,29]
private noncomputable def box601 : List (Fin 30) := [6,9,10,13,18,21,27]
private noncomputable def box602 : List (Fin 30) := [2,10,12,16,18,21,28]
private noncomputable def box603 : List (Fin 30) := [2,7,10,16,18,23,29]
private noncomputable def box604 : List (Fin 30) := [2,9,13,17,19,22,26]
private noncomputable def box605 : List (Fin 30) := [2,5,10,13,19,26,29]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(180,box525),(390,box596),(390,box568),(240,box16),(90,box597),(90,box598),(30,box599),(30,box17),(150,box600),(60,box601),(60,box602),(30,box603),(30,box604),(30,box605)] [] 420
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box606 : List (Fin 30) := [4,9,10,12,15,18,28]
private noncomputable def pos92 := box606 :: pos90
private noncomputable def neg92 := box606 :: neg85
private noncomputable def mask92 := fullMask 1 box606 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box606 ||| a) eq90
private noncomputable def box607 : List (Fin 30) := [1,5,9,18,21,23,29]
private noncomputable def box608 : List (Fin 30) := [2,6,14,16,19,22,27]
private noncomputable def box609 : List (Fin 30) := [2,6,10,15,21,23,27]
private noncomputable def box610 : List (Fin 30) := [2,6,13,18,20,22,26]
private noncomputable def box611 : List (Fin 30) := [3,9,13,16,17,22,26]
private noncomputable def box612 : List (Fin 30) := [3,6,15,16,19,23,25]
private noncomputable def box613 : List (Fin 30) := [1,6,13,16,21,23,27]
private noncomputable def box614 : List (Fin 30) := [2,6,11,16,19,22,28]
private noncomputable def box615 : List (Fin 30) := [2,8,11,17,19,23,26]
private noncomputable def box616 : List (Fin 30) := [2,7,10,14,17,23,29]
private noncomputable def box617 : List (Fin 30) := [5,6,9,14,18,21,29]
private noncomputable def box618 : List (Fin 30) := [5,7,11,15,19,21,26]
private noncomputable def box619 : List (Fin 30) := [3,6,9,17,19,23,27]
private noncomputable def box620 : List (Fin 30) := [6,7,11,16,18,21,26]
private noncomputable def box621 : List (Fin 30) := [2,7,13,16,17,21,29]
private noncomputable def box622 : List (Fin 30) := [2,6,14,18,20,23,25]
private noncomputable def box623 : List (Fin 30) := [6,10,14,16,19,21,23]
private noncomputable def box624 : List (Fin 30) := [2,6,9,15,20,23,28]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(150,box607),(9840,box17),(14670,box525),(1020,box16),(210,box608),(870,box609),(16440,box606),(3270,box610),(14370,box568),(150,box611),(2400,box612),(2790,box613),(3420,box614),(6840,box615),(930,box616),(870,box617),(1170,box618),(3180,box619),(150,box620),(4800,box621),(540,box622),(3180,box623),(540,box624)] [] 21420
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box625 : List (Fin 30) := [1,12,14,15,18,23,26]
private noncomputable def box626 : List (Fin 30) := [8,10,11,17,18,21,23]
private noncomputable def box627 : List (Fin 30) := [7,9,11,16,19,21,23]
private noncomputable def box628 : List (Fin 30) := [4,9,10,13,17,21,28]
private noncomputable def box629 : List (Fin 30) := [4,9,10,14,17,23,26]
private noncomputable def box630 : List (Fin 30) := [4,9,10,15,17,21,27]
private noncomputable def box631 : List (Fin 30) := [2,7,8,13,18,25,28]
private noncomputable def box632 : List (Fin 30) := [5,7,13,16,18,20,25]
private noncomputable def box633 : List (Fin 30) := [2,6,11,13,18,22,29]
private noncomputable def box634 : List (Fin 30) := [2,6,10,16,18,21,29]
private noncomputable def box635 : List (Fin 30) := [2,6,8,13,19,23,29]
private noncomputable def box636 : List (Fin 30) := [1,4,13,15,19,23,29]
private noncomputable def box637 : List (Fin 30) := [2,9,11,16,17,21,28]
private noncomputable def box638 : List (Fin 30) := [3,9,11,15,17,20,28]
private noncomputable def box639 : List (Fin 30) := [3,6,12,16,17,22,27]
private noncomputable def box640 : List (Fin 30) := [3,9,13,15,17,21,26]
private noncomputable def box641 : List (Fin 30) := [3,8,9,16,19,22,26]
private noncomputable def box642 : List (Fin 30) := [4,8,10,14,18,20,28]
private noncomputable def box643 : List (Fin 30) := [6,9,11,15,18,19,26]
private noncomputable def box644 : List (Fin 30) := [5,8,10,14,18,21,26]
private noncomputable def box645 : List (Fin 30) := [4,6,10,15,18,23,26]
private noncomputable def box646 : List (Fin 30) := [3,7,12,15,17,19,29]
private noncomputable def box647 : List (Fin 30) := [1,10,12,17,20,22,25]
private noncomputable def box648 : List (Fin 30) := [2,8,12,15,19,23,25]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(10470,box625),(300,box626),(10410,box627),(1560,box628),(540,box629),(28260,box630),(1410,box631),(53400,box525),(14490,box632),(34440,box17),(107550,box568),(8790,box633),(15240,box634),(48360,box635),(8070,box636),(61110,box637),(15840,box638),(49710,box16),(1740,box639),(5160,box640),(8010,box641),(7920,box642),(6660,box643),(15510,box644),(56760,box645),(3690,box646),(11460,box647),(2640,box648)] [] 137550
private theorem checked94 : leaf94.checkCount tally 6 475020 mask92 pos92 neg85 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq92 checked94
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg85 := SignCertificate.splitExcludes box606 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg85 := SignCertificate.splitExcludes box596 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg85 := SignCertificate.splitExcludes box576 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.splitExcludes box569 (by decide) ok88 ok87
private noncomputable def box649 : List (Fin 30) := [6,8,10,12,16,18,23]
private noncomputable def pos95 := box649 :: pos85
private noncomputable def neg95 := box649 :: neg76
private noncomputable def mask95 := fullMask 1 box649 ||| mask85
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box649 ||| a) eq85
private noncomputable def box650 : List (Fin 30) := [5,7,9,15,18,22,28]
private noncomputable def box651 : List (Fin 30) := [5,7,11,13,19,22,27]
private noncomputable def box652 : List (Fin 30) := [2,5,7,14,22,27,29]
private noncomputable def box653 : List (Fin 30) := [2,7,12,17,21,22,27]
private noncomputable def box654 : List (Fin 30) := [2,5,9,15,21,26,28]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(120,box525),(210,box649),(180,box17),(30,box650),(120,box16),(30,box651),(90,box652),(60,box653),(60,box654)] [] 210
private theorem checked96 : leaf96.checkCount tally 6 475020 mask85 pos85 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos85 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq85 checked96
private noncomputable def box655 : List (Fin 30) := [2,5,8,10,15,22,29]
private noncomputable def pos97 := box655 :: pos95
private noncomputable def neg97 := box655 :: neg76
private noncomputable def mask97 := fullMask 1 box655 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box655 ||| a) eq95
private noncomputable def box656 : List (Fin 30) := [5,7,12,13,18,22,27]
private noncomputable def box657 : List (Fin 30) := [6,7,9,17,20,21,27]
private noncomputable def box658 : List (Fin 30) := [3,7,9,18,21,23,26]
private noncomputable def box659 : List (Fin 30) := [1,9,17,18,19,23,27]
private noncomputable def box660 : List (Fin 30) := [1,8,11,17,21,23,28]
private noncomputable def box661 : List (Fin 30) := [5,9,11,12,18,23,27]
private noncomputable def box662 : List (Fin 30) := [5,7,12,16,18,23,25]
private noncomputable def box663 : List (Fin 30) := [6,9,12,14,17,23,25]
private noncomputable def box664 : List (Fin 30) := [4,7,11,17,18,21,27]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(30,box656),(210,box655),(180,box16),(180,box17),(60,box657),(30,box658),(30,box659),(30,box660),(30,box661),(30,box662),(30,box663),(60,box664)] [] 210
private theorem checked98 : leaf98.checkCount tally 6 475020 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box665 : List (Fin 30) := [1,6,9,12,19,23,27]
private noncomputable def pos99 := box665 :: pos97
private noncomputable def neg99 := box665 :: neg76
private noncomputable def mask99 := fullMask 1 box665 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box665 ||| a) eq97
private noncomputable def box666 : List (Fin 30) := [5,7,12,16,18,21,26]
private noncomputable def box667 : List (Fin 30) := [3,7,10,14,18,22,28]
private noncomputable def box668 : List (Fin 30) := [4,7,10,14,18,21,28]
private noncomputable def box669 : List (Fin 30) := [4,10,11,15,18,22,25]
private noncomputable def box670 : List (Fin 30) := [2,7,12,15,17,22,29]
private noncomputable def box671 : List (Fin 30) := [5,8,11,15,17,22,26]
private noncomputable def box672 : List (Fin 30) := [2,5,8,16,22,25,28]
private noncomputable def box673 : List (Fin 30) := [3,8,14,17,18,22,25]
private noncomputable def box674 : List (Fin 30) := [5,7,10,15,17,21,28]
private noncomputable def box675 : List (Fin 30) := [5,10,12,16,17,21,25]
private noncomputable def box676 : List (Fin 30) := [4,5,10,15,17,25,28]
private noncomputable def box677 : List (Fin 30) := [2,5,12,13,18,25,29]
private noncomputable def box678 : List (Fin 30) := [2,8,12,15,18,22,28]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(630,box665),(360,box525),(30,box666),(210,box667),(60,box668),(30,box669),(510,box17),(120,box670),(90,box671),(30,box672),(60,box673),(210,box674),(90,box675),(30,box676),(150,box677),(90,box678)] [] 630
private theorem checked100 : leaf100.checkCount tally 6 475020 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box679 : List (Fin 30) := [1,2,6,10,20,27,29]
private noncomputable def pos101 := box679 :: pos99
private noncomputable def neg101 := box679 :: neg76
private noncomputable def mask101 := fullMask 1 box679 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box679 ||| a) eq99
private noncomputable def box680 : List (Fin 30) := [7,10,12,16,18,22,23]
private noncomputable def box681 : List (Fin 30) := [3,7,12,15,17,22,27]
private noncomputable def box682 : List (Fin 30) := [5,8,9,15,19,22,26]
private noncomputable def box683 : List (Fin 30) := [5,8,9,15,16,22,28]
private noncomputable def box684 : List (Fin 30) := [5,9,12,15,16,21,26]
private noncomputable def box685 : List (Fin 30) := [5,8,11,14,17,22,26]
private noncomputable def box686 : List (Fin 30) := [4,8,12,16,17,22,25]
private noncomputable def box687 : List (Fin 30) := [4,8,12,15,17,21,26]
private noncomputable def box688 : List (Fin 30) := [5,7,12,16,17,21,26]
private noncomputable def box689 : List (Fin 30) := [5,9,11,13,18,23,25]
private noncomputable def box690 : List (Fin 30) := [5,9,11,15,18,21,25]
private noncomputable def box691 : List (Fin 30) := [1,7,14,17,19,23,28]
private noncomputable def box692 : List (Fin 30) := [7,9,14,17,18,21,23]
private noncomputable def box693 : List (Fin 30) := [2,8,11,15,17,23,28]
private noncomputable def box694 : List (Fin 30) := [5,6,12,15,18,22,26]
private noncomputable def box695 : List (Fin 30) := [5,7,9,13,18,22,28]
private noncomputable def box696 : List (Fin 30) := [4,7,12,15,18,23,25]
private noncomputable def box697 : List (Fin 30) := [2,7,11,15,18,23,28]
private noncomputable def box698 : List (Fin 30) := [3,7,9,16,21,23,26]
private noncomputable def box699 : List (Fin 30) := [3,8,11,15,19,23,25]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(90,box680),(90,box525),(2010,box679),(90,box681),(1200,box16),(180,box682),(120,box683),(90,box684),(300,box685),(630,box686),(270,box687),(270,box688),(810,box17),(300,box689),(150,box690),(90,box691),(420,box692),(30,box693),(90,box694),(600,box695),(390,box696),(60,box697),(90,box698),(630,box699)] [] 2100
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box700 : List (Fin 30) := [1,3,8,10,17,27,29]
private noncomputable def pos103 := box700 :: pos101
private noncomputable def neg103 := box700 :: neg76
private noncomputable def mask103 := fullMask 1 box700 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box700 ||| a) eq101
private noncomputable def box701 : List (Fin 30) := [4,7,12,15,16,23,26]
private noncomputable def box702 : List (Fin 30) := [4,7,12,13,18,22,26]
private noncomputable def box703 : List (Fin 30) := [6,7,13,14,18,21,25]
private noncomputable def box704 : List (Fin 30) := [1,8,15,18,22,23,25]
private noncomputable def box705 : List (Fin 30) := [2,9,12,16,19,22,25]
private noncomputable def box706 : List (Fin 30) := [2,6,11,15,19,22,28]
private noncomputable def box707 : List (Fin 30) := [2,6,10,15,19,23,28]
private noncomputable def box708 : List (Fin 30) := [2,7,11,15,18,22,28]
private noncomputable def box709 : List (Fin 30) := [5,9,12,15,18,21,24]
private noncomputable def box710 : List (Fin 30) := [2,6,12,14,21,23,27]
private noncomputable def box711 : List (Fin 30) := [2,7,12,14,17,23,28]
private noncomputable def box712 : List (Fin 30) := [4,5,9,13,18,23,29]
private noncomputable def box713 : List (Fin 30) := [2,7,9,14,20,23,28]
private noncomputable def box714 : List (Fin 30) := [2,6,9,15,18,23,29]
private noncomputable def box715 : List (Fin 30) := [5,7,9,14,18,23,26]
private noncomputable def box716 : List (Fin 30) := [2,5,13,16,21,22,27]
private noncomputable def box717 : List (Fin 30) := [1,5,12,18,21,23,28]
private noncomputable def box718 : List (Fin 30) := [5,6,12,15,19,22,25]
private noncomputable def box719 : List (Fin 30) := [2,9,13,14,19,22,26]
private noncomputable def box720 : List (Fin 30) := [4,10,13,15,20,22,23]
private noncomputable def box721 : List (Fin 30) := [2,9,13,15,19,23,25]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(19500,box700),(18690,box17),(300,box701),(120,box702),(5580,box703),(1380,box704),(3930,box705),(3810,box706),(600,box707),(600,box708),(1020,box709),(3210,box710),(2190,box16),(3600,box711),(180,box712),(2100,box713),(2220,box525),(1200,box714),(2820,box715),(7980,box328),(180,box716),(2220,box717),(8700,box718),(1380,box719),(3000,box720),(2490,box721)] [] 23100
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box722 : List (Fin 30) := [1,7,10,12,18,23,29]
private noncomputable def pos105 := box722 :: pos103
private noncomputable def neg105 := box722 :: neg76
private noncomputable def mask105 := fullMask 1 box722 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box722 ||| a) eq103
private noncomputable def box723 : List (Fin 30) := [4,7,9,15,17,22,27]
private noncomputable def box724 : List (Fin 30) := [4,6,9,16,18,22,27]
private noncomputable def box725 : List (Fin 30) := [2,6,13,15,19,22,27]
private noncomputable def box726 : List (Fin 30) := [2,8,12,17,19,22,25]
private noncomputable def box727 : List (Fin 30) := [2,5,9,15,21,25,27]
private noncomputable def box728 : List (Fin 30) := [5,6,9,14,18,21,28]
private noncomputable def box729 : List (Fin 30) := [5,7,10,13,16,21,28]
private noncomputable def box730 : List (Fin 30) := [5,8,11,13,17,21,26]
private noncomputable def box731 : List (Fin 30) := [3,6,9,15,17,23,28]
private noncomputable def box732 : List (Fin 30) := [2,6,10,14,19,23,28]
private noncomputable def box733 : List (Fin 30) := [5,7,10,12,18,22,27]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(150,box17),(90,box525),(60,box16),(120,box722),(30,box723),(30,box724),(60,box725),(60,box726),(60,box727),(30,box728),(30,box729),(60,box730),(60,box731),(30,box732),(30,box733)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box734 : List (Fin 30) := [1,10,13,18,19,21,25]
private noncomputable def box735 : List (Fin 30) := [1,10,13,16,18,22,26]
private noncomputable def box736 : List (Fin 30) := [2,4,10,15,21,24,26]
private noncomputable def box737 : List (Fin 30) := [6,7,11,15,19,21,23]
private noncomputable def box738 : List (Fin 30) := [5,9,11,15,18,20,23]
private noncomputable def box739 : List (Fin 30) := [1,8,9,13,21,25,28]
private noncomputable def box740 : List (Fin 30) := [1,7,9,16,21,24,27]
private noncomputable def box741 : List (Fin 30) := [4,5,9,12,18,22,29]
private noncomputable def box742 : List (Fin 30) := [4,6,12,15,17,18,28]
private noncomputable def box743 : List (Fin 30) := [2,5,9,16,19,23,27]
private noncomputable def box744 : List (Fin 30) := [2,6,10,11,19,26,28]
private noncomputable def box745 : List (Fin 30) := [2,9,11,14,17,22,26]
private noncomputable def box746 : List (Fin 30) := [2,7,11,14,17,23,27]
private noncomputable def box747 : List (Fin 30) := [4,6,12,13,17,21,26]
private noncomputable def box748 : List (Fin 30) := [4,6,10,12,15,25,27]
private noncomputable def box749 : List (Fin 30) := [5,6,11,12,17,23,26]
private noncomputable def box750 : List (Fin 30) := [5,6,10,12,17,22,27]
private noncomputable def box751 : List (Fin 30) := [4,6,11,13,18,22,25]
private noncomputable def box752 : List (Fin 30) := [1,8,11,17,19,22,27]
private noncomputable def box753 : List (Fin 30) := [1,4,13,17,21,22,28]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(810,box734),(3450,box735),(2280,box736),(1470,box737),(1290,box738),(270,box739),(4920,box740),(11730,box525),(3000,box16),(1290,box741),(1440,box742),(4650,box743),(2070,box744),(600,box745),(3420,box746),(2430,box747),(810,box748),(2190,box749),(3600,box750),(2220,box751),(1020,box752),(840,box753)] [] 13020
private theorem checked107 : leaf107.checkCount tally 6 475020 mask105 pos105 neg76 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg76 := SignCertificate.splitExcludes box722 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg76 := SignCertificate.splitExcludes box700 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg76 := SignCertificate.splitExcludes box679 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos97 neg76 := SignCertificate.splitExcludes box665 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg76 := SignCertificate.splitExcludes box655 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 29 6 pos85 neg76 := SignCertificate.splitExcludes box649 (by decide) ok97 ok96
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg76 := SignCertificate.splitExcludes box568 (by decide) ok95 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg76 := SignCertificate.splitExcludes box558 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg76 := SignCertificate.splitExcludes box551 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg76 := SignCertificate.splitExcludes box536 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos52 neg76 := SignCertificate.splitExcludes box526 (by decide) ok79 ok78
private noncomputable def box754 : List (Fin 30) := [5,7,9,10,18,21,23]
private noncomputable def pos108 := box754 :: pos76
private noncomputable def neg108 := box754 :: seedNeg
private noncomputable def mask108 := fullMask 1 box754 ||| mask76
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box754 ||| a) eq76
private noncomputable def box755 : List (Fin 30) := [6,8,13,15,16,21,27]
private noncomputable def box756 : List (Fin 30) := [2,5,11,15,17,27,29]
private noncomputable def box757 : List (Fin 30) := [2,6,8,14,19,27,29]
private noncomputable def box758 : List (Fin 30) := [2,6,8,15,21,27,28]
private noncomputable def box759 : List (Fin 30) := [2,6,8,12,22,27,29]
private noncomputable def box760 : List (Fin 30) := [2,8,12,15,17,22,29]
private noncomputable def leaf109 : SignCertificate.Tree 30 := .leaf [(180,box16),(30,box755),(240,box17),(210,box754),(60,box756),(30,box757),(30,box758),(30,box759),(90,box760)] [] 210
private theorem checked109 : leaf109.checkCount tally 6 475020 mask76 pos76 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 29 6 pos76 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf109 thresholdOK eq76 checked109
private noncomputable def box761 : List (Fin 30) := [1,6,7,10,18,22,29]
private noncomputable def pos110 := box761 :: pos108
private noncomputable def neg110 := box761 :: seedNeg
private noncomputable def mask110 := fullMask 1 box761 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box761 ||| a) eq108
private noncomputable def box762 : List (Fin 30) := [3,8,9,14,17,26,28]
private noncomputable def box763 : List (Fin 30) := [2,5,11,17,21,23,28]
private noncomputable def box764 : List (Fin 30) := [4,9,12,15,17,22,26]
private noncomputable def box765 : List (Fin 30) := [5,8,11,15,17,21,27]
private noncomputable def box766 : List (Fin 30) := [3,8,9,15,21,23,27]
private noncomputable def box767 : List (Fin 30) := [2,8,11,16,19,23,27]
private noncomputable def box768 : List (Fin 30) := [5,9,11,14,19,23,25]
private noncomputable def box769 : List (Fin 30) := [4,8,9,13,22,23,27]
private noncomputable def box770 : List (Fin 30) := [5,8,9,13,20,23,27]
private noncomputable def box771 : List (Fin 30) := [5,8,9,16,17,22,28]
private noncomputable def box772 : List (Fin 30) := [2,9,13,17,21,23,25]
private noncomputable def box773 : List (Fin 30) := [2,9,12,15,17,23,28]
private noncomputable def leaf111 : SignCertificate.Tree 30 := .leaf [(30,box762),(630,box16),(840,box761),(30,box763),(780,box17),(30,box764),(510,box765),(180,box766),(30,box767),(180,box768),(30,box769),(90,box770),(30,box771),(90,box772),(120,box773)] [] 840
private theorem checked111 : leaf111.checkCount tally 6 475020 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 29 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box774 : List (Fin 30) := [2,5,7,9,17,23,28]
private noncomputable def pos112 := box774 :: pos110
private noncomputable def neg112 := box774 :: seedNeg
private noncomputable def mask112 : Nat := unionDigits% 30 1 1 seedMask [0,3,10,17,19,23,27] [2,6,8,15,18,21,22] [1,2,5,12,17,23,29] [0,7,12,15,18,21,26] [0,3,8,14,20,24,29] [5,7,9,10,18,21,23] [1,6,7,10,18,22,29] [2,5,7,9,17,23,28]
private theorem cached112 : fullMask 1 box774 ||| mask110 = mask112 := by decide +kernel
private theorem eq112 : fullUnion 1 pos112 = mask112 := (congrArg (fun a => fullMask 1 box774 ||| a) eq110).trans cached112
private noncomputable def box775 : List (Fin 30) := [1,9,12,15,21,25,27]
private noncomputable def box776 : List (Fin 30) := [3,6,13,15,19,22,27]
private noncomputable def box777 : List (Fin 30) := [6,8,12,15,18,22,25]
private noncomputable def box778 : List (Fin 30) := [1,8,12,16,21,22,29]
private noncomputable def box779 : List (Fin 30) := [6,9,10,14,18,22,26]
private noncomputable def box780 : List (Fin 30) := [5,9,11,13,18,21,27]
private noncomputable def box781 : List (Fin 30) := [6,7,10,15,19,21,27]
private noncomputable def box782 : List (Fin 30) := [4,8,11,15,18,21,27]
private noncomputable def box783 : List (Fin 30) := [3,9,11,14,18,22,27]
private noncomputable def leaf113 : SignCertificate.Tree 30 := .leaf [(150,box16),(180,box17),(210,box774),(30,box775),(30,box776),(60,box777),(60,box778),(30,box779),(30,box780),(60,box781),(30,box782),(30,box783)] [] 210
private theorem checked113 : leaf113.checkCount tally 6 475020 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 29 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box784 : List (Fin 30) := [1,5,8,13,19,22,26]
private noncomputable def pos114 := box784 :: pos112
private noncomputable def neg114 := box784 :: seedNeg
private noncomputable def mask114 := fullMask 1 box784 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box784 ||| a) eq112
private noncomputable def box785 : List (Fin 30) := [3,7,11,12,17,24,29]
private noncomputable def box786 : List (Fin 30) := [7,8,12,15,18,21,25]
private noncomputable def box787 : List (Fin 30) := [4,6,9,12,18,25,29]
private noncomputable def box788 : List (Fin 30) := [4,10,12,16,18,21,25]
private noncomputable def box789 : List (Fin 30) := [2,8,10,16,17,23,29]
private noncomputable def box790 : List (Fin 30) := [2,9,12,13,17,23,29]
private noncomputable def box791 : List (Fin 30) := [6,7,12,15,18,23,25]
private noncomputable def box792 : List (Fin 30) := [2,7,10,16,18,24,28]
private noncomputable def box793 : List (Fin 30) := [5,7,10,12,18,23,28]
private noncomputable def box794 : List (Fin 30) := [2,9,10,15,17,25,28]
private noncomputable def box795 : List (Fin 30) := [3,6,10,15,18,22,29]
private noncomputable def box796 : List (Fin 30) := [3,7,11,15,17,21,29]
private noncomputable def leaf115 : SignCertificate.Tree 30 := .leaf [(240,box785),(420,box16),(1260,box17),(2400,box784),(150,box786),(210,box787),(210,box788),(90,box789),(120,box790),(120,box791),(360,box792),(210,box793),(390,box794),(420,box795),(600,box796)] [] 1680
private theorem checked115 : leaf115.checkCount tally 6 475020 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 29 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box797 : List (Fin 30) := [6,8,10,12,15,18,22]
private noncomputable def pos116 := box797 :: pos114
private noncomputable def neg116 := box797 :: seedNeg
private noncomputable def mask116 := fullMask 1 box797 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box797 ||| a) eq114
private noncomputable def box798 : List (Fin 30) := [2,7,9,14,23,26,27]
private noncomputable def box799 : List (Fin 30) := [2,7,9,14,18,25,29]
private noncomputable def box800 : List (Fin 30) := [2,7,10,14,19,23,29]
private noncomputable def box801 : List (Fin 30) := [2,5,9,18,23,25,27]
private noncomputable def box802 : List (Fin 30) := [2,5,8,16,19,27,29]
private noncomputable def box803 : List (Fin 30) := [4,5,9,15,21,23,28]
private noncomputable def box804 : List (Fin 30) := [2,6,9,16,20,23,29]
private noncomputable def box805 : List (Fin 30) := [1,6,9,14,21,27,29]
private noncomputable def box806 : List (Fin 30) := [1,7,9,14,23,25,29]
private noncomputable def box807 : List (Fin 30) := [4,5,9,13,22,23,29]
private noncomputable def box808 : List (Fin 30) := [3,7,9,16,20,23,27]
private noncomputable def box809 : List (Fin 30) := [2,5,9,17,23,26,27]
private noncomputable def box810 : List (Fin 30) := [2,4,9,13,22,27,29]
private noncomputable def box811 : List (Fin 30) := [1,5,9,19,23,26,28]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(60,box798),(30,box799),(30,box800),(1230,box16),(1440,box797),(90,box801),(1500,box17),(30,box802),(600,box466),(150,box803),(420,box804),(30,box805),(90,box806),(60,box807),(240,box808),(30,box809),(180,box810),(90,box811)] [] 1470
private theorem checked117 : leaf117.checkCount tally 6 475020 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box812 : List (Fin 30) := [1,3,12,15,17,22,25]
private noncomputable def pos118 := box812 :: pos116
private noncomputable def neg118 := box812 :: seedNeg
private noncomputable def mask118 := fullMask 1 box812 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box812 ||| a) eq116
private noncomputable def box813 : List (Fin 30) := [5,8,10,13,20,21,27]
private noncomputable def box814 : List (Fin 30) := [2,6,9,17,21,23,28]
private noncomputable def box815 : List (Fin 30) := [5,6,8,11,18,27,29]
private noncomputable def box816 : List (Fin 30) := [6,8,9,15,19,21,27]
private noncomputable def box817 : List (Fin 30) := [5,7,9,10,19,26,29]
private noncomputable def box818 : List (Fin 30) := [2,7,10,14,18,23,29]
private noncomputable def box819 : List (Fin 30) := [2,6,9,13,21,26,28]
private noncomputable def box820 : List (Fin 30) := [5,7,9,13,19,22,28]
private noncomputable def box821 : List (Fin 30) := [5,7,8,14,19,23,28]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(60,box16),(60,box813),(210,box812),(30,box814),(150,box17),(60,box815),(60,box816),(30,box817),(120,box818),(60,box819),(30,box820),(30,box821)] [] 210
private theorem checked119 : leaf119.checkCount tally 6 475020 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box822 : List (Fin 30) := [1,4,6,9,22,25,27]
private noncomputable def pos120 := box822 :: pos118
private noncomputable def neg120 := box822 :: seedNeg
private noncomputable def mask120 := fullMask 1 box822 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box822 ||| a) eq118
private noncomputable def box823 : List (Fin 30) := [3,6,12,16,18,20,29]
private noncomputable def box824 : List (Fin 30) := [5,8,11,16,19,21,25]
private noncomputable def box825 : List (Fin 30) := [8,10,13,16,18,22,23]
private noncomputable def box826 : List (Fin 30) := [8,10,14,17,18,21,23]
private noncomputable def box827 : List (Fin 30) := [8,11,13,17,18,21,23]
private noncomputable def box828 : List (Fin 30) := [1,9,11,17,18,23,29]
private noncomputable def box829 : List (Fin 30) := [5,10,11,16,17,20,26]
private noncomputable def box830 : List (Fin 30) := [2,9,10,16,18,21,29]
private noncomputable def box831 : List (Fin 30) := [3,8,11,15,18,23,26]
private noncomputable def box832 : List (Fin 30) := [2,8,12,16,19,23,26]
private noncomputable def box833 : List (Fin 30) := [5,7,10,15,18,21,27]
private noncomputable def box834 : List (Fin 30) := [5,7,12,13,18,20,28]
private noncomputable def box835 : List (Fin 30) := [4,7,10,13,17,21,29]
private noncomputable def box836 : List (Fin 30) := [7,10,13,16,20,21,23]
private noncomputable def box837 : List (Fin 30) := [3,7,10,15,19,21,28]
private noncomputable def box838 : List (Fin 30) := [7,11,12,17,20,21,23]
private noncomputable def box839 : List (Fin 30) := [2,8,12,14,18,21,29]
private noncomputable def box840 : List (Fin 30) := [2,8,12,15,17,21,29]
private noncomputable def box841 : List (Fin 30) := [5,10,11,13,16,19,29]
private noncomputable def box842 : List (Fin 30) := [5,10,12,15,19,20,25]
private noncomputable def box843 : List (Fin 30) := [5,7,10,14,17,20,29]
private noncomputable def box844 : List (Fin 30) := [3,7,12,15,18,23,26]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(180,box823),(6270,box16),(30,box824),(10320,box822),(180,box825),(690,box826),(930,box827),(180,box828),(780,box829),(4230,box17),(1320,box830),(1500,box831),(2460,box832),(180,box833),(1200,box834),(600,box835),(750,box836),(1020,box837),(270,box838),(600,box839),(4110,box840),(570,box841),(150,box842),(2940,box843),(1530,box844),(2010,box697)] [] 10500
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box845 : List (Fin 30) := [4,6,9,12,15,18,27]
private noncomputable def pos122 := box845 :: pos120
private noncomputable def neg122 := box845 :: seedNeg
private noncomputable def mask122 := fullMask 1 box845 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box845 ||| a) eq120
private noncomputable def box846 : List (Fin 30) := [1,6,8,17,22,25,29]
private noncomputable def box847 : List (Fin 30) := [2,5,8,18,22,23,29]
private noncomputable def box848 : List (Fin 30) := [3,6,8,15,21,23,28]
private noncomputable def box849 : List (Fin 30) := [1,7,10,15,22,23,29]
private noncomputable def box850 : List (Fin 30) := [3,8,10,14,20,23,26]
private noncomputable def box851 : List (Fin 30) := [2,8,12,16,21,23,25]
private noncomputable def box852 : List (Fin 30) := [2,8,14,17,20,22,25]
private noncomputable def box853 : List (Fin 30) := [2,7,10,13,21,23,28]
private noncomputable def box854 : List (Fin 30) := [2,8,10,13,19,22,29]
private noncomputable def box855 : List (Fin 30) := [3,8,9,11,21,23,29]
private noncomputable def box856 : List (Fin 30) := [2,7,10,16,19,21,29]
private noncomputable def box857 : List (Fin 30) := [2,7,10,17,21,22,27]
private noncomputable def box858 : List (Fin 30) := [3,7,10,14,17,21,29]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(390,box845),(60,box846),(270,box16),(390,box17),(60,box847),(60,box848),(120,box849),(30,box850),(30,box851),(90,box852),(90,box853),(60,box854),(30,box855),(60,box856),(30,box857),(30,box858)] [] 420
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box859 : List (Fin 30) := [3,6,8,13,15,21,27]
private noncomputable def pos124 := box859 :: pos122
private noncomputable def neg124 := box859 :: seedNeg
private noncomputable def mask124 := fullMask 1 box859 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box859 ||| a) eq122
private noncomputable def box860 : List (Fin 30) := [2,5,10,15,17,25,29]
private noncomputable def box861 : List (Fin 30) := [1,7,12,16,19,23,28]
private noncomputable def box862 : List (Fin 30) := [2,5,8,18,23,25,27]
private noncomputable def box863 : List (Fin 30) := [5,7,8,12,18,23,29]
private noncomputable def box864 : List (Fin 30) := [2,8,9,14,19,22,29]
private noncomputable def box865 : List (Fin 30) := [1,9,11,14,18,23,29]
private noncomputable def box866 : List (Fin 30) := [1,5,10,17,22,23,29]
private noncomputable def box867 : List (Fin 30) := [1,9,10,18,19,23,28]
private noncomputable def box868 : List (Fin 30) := [4,8,10,14,19,23,25]
private noncomputable def box869 : List (Fin 30) := [5,9,10,17,18,21,25]
private noncomputable def box870 : List (Fin 30) := [1,6,9,16,19,25,29]
private noncomputable def box871 : List (Fin 30) := [2,6,9,12,19,25,29]
private noncomputable def box872 : List (Fin 30) := [1,7,9,16,22,24,28]
private noncomputable def box873 : List (Fin 30) := [4,8,10,12,18,22,28]
private noncomputable def box874 : List (Fin 30) := [2,7,12,14,18,22,28]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(1920,box860),(1620,box861),(12180,box17),(810,box862),(450,box863),(11370,box859),(390,box864),(1590,box16),(690,box865),(4380,box866),(2040,box867),(2190,box868),(1290,box869),(1830,box870),(2520,box871),(30,box872),(360,box873),(6540,box874)] [] 12180
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box875 : List (Fin 30) := [1,3,5,10,20,27,29]
private noncomputable def pos126 := box875 :: pos124
private noncomputable def neg126 := box875 :: seedNeg
private noncomputable def mask126 := fullMask 1 box875 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box875 ||| a) eq124
private noncomputable def box876 : List (Fin 30) := [6,9,13,15,17,19,25]
private noncomputable def box877 : List (Fin 30) := [1,7,13,15,17,23,29]
private noncomputable def box878 : List (Fin 30) := [2,7,10,15,19,22,28]
private noncomputable def box879 : List (Fin 30) := [2,8,12,13,17,23,28]
private noncomputable def box880 : List (Fin 30) := [6,7,11,14,18,22,25]
private noncomputable def box881 : List (Fin 30) := [2,9,12,15,18,22,26]
private noncomputable def box882 : List (Fin 30) := [2,8,11,15,17,23,27]
private noncomputable def box883 : List (Fin 30) := [6,8,9,16,18,23,25]
private noncomputable def box884 : List (Fin 30) := [6,8,9,15,17,23,26]
private noncomputable def box885 : List (Fin 30) := [7,8,12,16,19,21,23]
private noncomputable def box886 : List (Fin 30) := [4,7,9,13,17,23,28]
private noncomputable def box887 : List (Fin 30) := [2,9,13,15,19,22,25]
private noncomputable def box888 : List (Fin 30) := [2,9,12,16,18,23,25]
private noncomputable def box889 : List (Fin 30) := [5,8,12,15,17,21,25]
private noncomputable def box890 : List (Fin 30) := [6,8,14,17,18,21,23]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(570,box17),(810,box875),(180,box876),(30,box877),(30,box878),(150,box879),(30,box708),(210,box880),(330,box874),(60,box881),(30,box882),(270,box16),(150,box883),(210,box884),(180,box885),(30,box886),(180,box887),(30,box888),(90,box889),(30,box890)] [] 840
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box891 : List (Fin 30) := [4,8,9,15,18,20,23]
private noncomputable def pos128 := box891 :: pos126
private noncomputable def neg128 := box891 :: seedNeg
private noncomputable def mask128 : Nat := unionDigits% 30 1 1 mask112 [1,5,8,13,19,22,26] [6,8,10,12,15,18,22] [1,3,12,15,17,22,25] [1,4,6,9,22,25,27] [4,6,9,12,15,18,27] [3,6,8,13,15,21,27] [1,3,5,10,20,27,29] [4,8,9,15,18,20,23]
private theorem cached128 : fullMask 1 box891 ||| mask126 = mask128 := by decide +kernel
private theorem eq128 : fullUnion 1 pos128 = mask128 := (congrArg (fun a => fullMask 1 box891 ||| a) eq126).trans cached128
private noncomputable def box892 : List (Fin 30) := [6,7,11,12,17,22,27]
private noncomputable def box893 : List (Fin 30) := [2,7,10,14,21,22,27]
private noncomputable def box894 : List (Fin 30) := [2,6,10,12,17,25,29]
private noncomputable def box895 : List (Fin 30) := [1,5,7,16,21,26,29]
private noncomputable def box896 : List (Fin 30) := [2,5,8,11,21,27,29]
private noncomputable def box897 : List (Fin 30) := [2,5,10,12,17,27,29]
private noncomputable def box898 : List (Fin 30) := [3,7,11,12,19,23,27]
private noncomputable def box899 : List (Fin 30) := [3,8,11,12,17,22,28]
private noncomputable def box900 : List (Fin 30) := [2,6,9,12,18,25,29]
private noncomputable def box901 : List (Fin 30) := [1,6,9,17,21,25,27]
private noncomputable def box902 : List (Fin 30) := [2,6,12,16,18,22,27]
private noncomputable def box903 : List (Fin 30) := [2,7,11,13,19,22,28]
private noncomputable def box904 : List (Fin 30) := [2,7,8,12,18,26,29]
private noncomputable def box905 : List (Fin 30) := [2,6,8,12,19,26,29]
private noncomputable def box906 : List (Fin 30) := [1,6,11,16,22,23,27]
private noncomputable def box907 : List (Fin 30) := [5,7,11,13,17,22,26]
private noncomputable def box908 : List (Fin 30) := [1,6,10,15,22,25,27]
private noncomputable def box909 : List (Fin 30) := [2,6,10,12,22,25,27]
private noncomputable def box910 : List (Fin 30) := [1,5,11,16,21,22,29]
private noncomputable def box911 : List (Fin 30) := [1,7,11,18,19,23,27]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(2400,box891),(2190,box16),(480,box892),(1500,box17),(540,box893),(990,box894),(930,box895),(30,box896),(450,box897),(150,box898),(90,box899),(60,box900),(270,box901),(180,box902),(150,box903),(30,box904),(180,box905),(120,box906),(90,box907),(330,box908),(120,box909),(300,box515),(60,box910),(60,box911)] [] 2730
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box912 : List (Fin 30) := [3,6,11,14,17,19,29]
private noncomputable def box913 : List (Fin 30) := [1,5,9,15,22,24,28]
private noncomputable def box914 : List (Fin 30) := [5,7,10,12,18,23,26]
private noncomputable def box915 : List (Fin 30) := [1,8,10,14,21,22,28]
private noncomputable def box916 : List (Fin 30) := [2,8,10,14,18,22,27]
private noncomputable def box917 : List (Fin 30) := [3,7,12,13,18,21,27]
private noncomputable def box918 : List (Fin 30) := [3,7,9,13,17,21,29]
private noncomputable def box919 : List (Fin 30) := [2,6,10,12,17,23,29]
private noncomputable def box920 : List (Fin 30) := [2,6,9,13,19,22,29]
private noncomputable def box921 : List (Fin 30) := [1,7,12,13,19,23,28]
private noncomputable def box922 : List (Fin 30) := [1,7,9,15,20,25,27]
private noncomputable def box923 : List (Fin 30) := [4,6,9,13,17,25,27]
private noncomputable def box924 : List (Fin 30) := [2,6,9,15,18,25,27]
private noncomputable def box925 : List (Fin 30) := [2,6,8,15,19,25,27]
private noncomputable def box926 : List (Fin 30) := [3,5,8,15,17,23,29]
private noncomputable def box927 : List (Fin 30) := [3,5,9,15,18,21,29]
private noncomputable def box928 : List (Fin 30) := [3,6,12,14,18,21,27]
private noncomputable def box929 : List (Fin 30) := [1,8,12,15,17,22,28]
private noncomputable def box930 : List (Fin 30) := [5,7,10,14,17,23,25]
private noncomputable def leaf130 : SignCertificate.Tree 30 := .leaf [(30,box912),(120,box913),(30,box914),(600,box17),(180,box915),(120,box916),(150,box917),(30,box918),(120,box919),(150,box920),(60,box16),(210,box921),(30,box922),(30,box923),(60,box924),(180,box925),(90,box926),(210,box927),(60,box928),(60,box929),(180,box930)] [] 630
private theorem checked130 : leaf130.checkCount tally 6 475020 mask128 pos128 seedNeg := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf130 thresholdOK eq128 checked130
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box891 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box875 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box859 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box845 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 seedNeg := SignCertificate.splitExcludes box822 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos116 seedNeg := SignCertificate.splitExcludes box812 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 29 6 pos114 seedNeg := SignCertificate.splitExcludes box797 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 29 6 pos112 seedNeg := SignCertificate.splitExcludes box784 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 29 6 pos110 seedNeg := SignCertificate.splitExcludes box774 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 29 6 pos108 seedNeg := SignCertificate.splitExcludes box761 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 29 6 pos76 seedNeg := SignCertificate.splitExcludes box754 (by decide) ok110 ok109
private theorem ok76 : SignCertificate.Excludes 29 6 pos52 seedNeg := SignCertificate.splitExcludes box525 (by decide) ok108 ok77
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 seedNeg := SignCertificate.splitExcludes box366 (by decide) ok76 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 seedNeg := SignCertificate.splitExcludes box351 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box342 (by decide) ok50 ok49
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok48 ok1

theorem region1 : SignCertificate.Excludes 29 6 [[4,6,8,11,17,21,23],[2,6,7,10,14,17,29],[5,7,9,12,17,18,22],[2,7,8,12,14,19,25],[1,5,10,14,17,21,23],[1,3,7,14,18,22,27],[2,3,6,9,14,19,29],[1,5,9,13,18,21,25],[0,5,9,14,16,25,28],[3,7,9,12,14,18,22],[1,5,8,10,15,21,28],[3,5,7,10,14,18,25],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,3,13,14,19,24,28],[0,4,11,16,20,24,26]] := ok0

end MMSConjecture.N30K7
