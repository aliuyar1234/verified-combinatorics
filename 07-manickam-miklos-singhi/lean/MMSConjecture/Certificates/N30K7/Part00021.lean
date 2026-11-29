import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [3,6,8,11,14,19,23]
private noncomputable def box1 : List (Fin 30) := [0,4,7,17,18,24,29]
private noncomputable def box2 : List (Fin 30) := [0,6,10,14,20,24,28]
private noncomputable def box3 : List (Fin 30) := [1,4,7,14,17,21,26]
private noncomputable def box4 : List (Fin 30) := [1,4,6,10,15,22,28]
private noncomputable def box5 : List (Fin 30) := [3,4,7,10,14,20,25]
private noncomputable def box6 : List (Fin 30) := [0,7,12,15,19,25,26]
private noncomputable def box7 : List (Fin 30) := [1,5,9,11,15,20,25]
private noncomputable def box8 : List (Fin 30) := [1,2,5,7,17,21,29]
private noncomputable def box9 : List (Fin 30) := [3,5,7,10,14,17,21]
private noncomputable def box10 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box11 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box12 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box13 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box14 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box15 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box16 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16]
private noncomputable def box17 : List (Fin 30) := [0,4,9,17,22,26,27]
private noncomputable def box18 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box17,box18]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [0,7,12,15,19,25,26] [3,4,7,10,14,20,25] [1,4,6,10,15,22,28] [1,4,7,14,17,21,26] [0,6,10,14,20,24,28] [0,4,7,17,18,24,29] [3,6,8,11,14,19,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box19 : List (Fin 30) := [0,3,7,12,24,26,28]
private noncomputable def pos0 := box19 :: seedPos
private noncomputable def neg0 := box19 :: seedNeg
private noncomputable def mask0 := fullMask 1 box19 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 30) := [4,6,10,15,17,19,21]
private noncomputable def pos1 := box20 :: seedPos
private noncomputable def neg1 := box20 :: neg0
private noncomputable def mask1 := fullMask 1 box20 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 30) := [1,8,11,14,22,25,29]
private noncomputable def box22 : List (Fin 30) := [2,8,11,14,22,24,27]
private noncomputable def box23 : List (Fin 30) := [2,9,11,13,20,22,29]
private noncomputable def box24 : List (Fin 30) := [2,5,9,14,22,25,29]
private noncomputable def box25 : List (Fin 30) := [2,5,10,14,20,25,29]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(210,box19),(270,box20),(30,box21),(30,box22),(30,box23),(90,box24),(180,box18),(60,box25)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box26 : List (Fin 30) := [0,10,14,15,19,20,25]
private noncomputable def pos3 := box26 :: pos1
private noncomputable def neg3 := box26 :: neg0
private noncomputable def mask3 := fullMask 1 box26 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box26 ||| a) eq1
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(30,box19),(30,box26)] [(30,box6),(30,box2)] 0
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box27 : List (Fin 30) := [2,5,9,11,19,21,25]
private noncomputable def pos5 := box27 :: pos3
private noncomputable def neg5 := box27 :: neg0
private noncomputable def mask5 := fullMask 1 box27 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box27 ||| a) eq3
private noncomputable def box28 : List (Fin 30) := [4,7,11,14,17,20,29]
private noncomputable def box29 : List (Fin 30) := [4,6,15,16,17,20,29]
private noncomputable def box30 : List (Fin 30) := [4,7,12,14,15,22,29]
private noncomputable def box31 : List (Fin 30) := [1,6,10,15,21,26,29]
private noncomputable def box32 : List (Fin 30) := [1,10,12,15,20,23,29]
private noncomputable def box33 : List (Fin 30) := [4,6,12,15,17,22,28]
private noncomputable def box34 : List (Fin 30) := [4,7,10,14,17,22,28]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(150,box19),(300,box27),(210,box18),(30,box28),(60,box29),(30,box30),(30,box31),(60,box32),(30,box33),(30,box34)] [(30,box6)] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box35 : List (Fin 30) := [1,7,11,15,17,20,25]
private noncomputable def pos7 := box35 :: pos5
private noncomputable def neg7 := box35 :: neg0
private noncomputable def mask7 := fullMask 1 box35 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box35 ||| a) eq5
private noncomputable def box36 : List (Fin 30) := [4,6,10,12,19,22,29]
private noncomputable def box37 : List (Fin 30) := [5,10,12,14,16,22,26]
private noncomputable def box38 : List (Fin 30) := [5,6,13,14,19,23,26]
private noncomputable def box39 : List (Fin 30) := [2,5,10,15,18,25,29]
private noncomputable def box40 : List (Fin 30) := [4,6,9,16,18,21,29]
private noncomputable def box41 : List (Fin 30) := [5,8,10,14,16,20,29]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(210,box19),(360,box35),(90,box36),(120,box18),(90,box17),(30,box37),(90,box38),(60,box39),(30,box40),(30,box41)] [(210,box6)] 210
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box42 : List (Fin 30) := [2,5,6,11,14,19,29]
private noncomputable def pos9 := box42 :: pos7
private noncomputable def neg9 := box42 :: neg0
private noncomputable def mask9 := fullMask 1 box42 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box42 ||| a) eq7
private noncomputable def box43 : List (Fin 30) := [4,9,14,17,18,21,25]
private noncomputable def box44 : List (Fin 30) := [4,10,13,15,20,21,25]
private noncomputable def box45 : List (Fin 30) := [3,10,13,16,19,22,25]
private noncomputable def box46 : List (Fin 30) := [3,10,15,17,20,21,25]
private noncomputable def box47 : List (Fin 30) := [7,9,10,17,21,22,24]
private noncomputable def box48 : List (Fin 30) := [4,8,10,19,21,22,25]
private noncomputable def box49 : List (Fin 30) := [4,9,13,14,20,22,25]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(210,box42),(150,box19),(30,box43),(60,box44),(210,box18),(60,box17),(30,box45),(30,box46),(60,box47),(30,box48),(30,box49)] [] 210
private theorem checked10 : leaf10.checkCount tally 6 475020 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box50 : List (Fin 30) := [1,2,9,15,18,21,29]
private noncomputable def pos11 := box50 :: pos9
private noncomputable def neg11 := box50 :: neg0
private noncomputable def mask11 := fullMask 1 box50 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box50 ||| a) eq9
private noncomputable def box51 : List (Fin 30) := [5,7,11,14,16,22,27]
private noncomputable def box52 : List (Fin 30) := [4,8,11,14,20,23,25]
private noncomputable def box53 : List (Fin 30) := [5,9,11,13,16,20,28]
private noncomputable def box54 : List (Fin 30) := [5,6,13,16,19,23,25]
private noncomputable def box55 : List (Fin 30) := [5,6,13,17,20,22,25]
private noncomputable def box56 : List (Fin 30) := [3,5,10,15,20,24,27]
private noncomputable def box57 : List (Fin 30) := [4,6,11,14,17,24,27]
private noncomputable def box58 : List (Fin 30) := [5,6,11,13,19,22,27]
private noncomputable def box59 : List (Fin 30) := [3,6,11,13,19,24,27]
private noncomputable def box60 : List (Fin 30) := [4,9,13,14,17,20,27]
private noncomputable def box61 : List (Fin 30) := [3,5,11,16,19,22,28]
private noncomputable def box62 : List (Fin 30) := [4,6,10,13,17,23,28]
private noncomputable def box63 : List (Fin 30) := [4,8,10,17,20,22,25]
private noncomputable def box64 : List (Fin 30) := [4,7,13,16,19,22,25]
private noncomputable def box65 : List (Fin 30) := [5,8,12,16,17,22,25]
private noncomputable def box66 : List (Fin 30) := [5,10,11,14,19,20,26]
private noncomputable def box67 : List (Fin 30) := [5,6,10,14,20,23,26]
private noncomputable def box68 : List (Fin 30) := [3,8,14,16,19,22,25]
private noncomputable def box69 : List (Fin 30) := [4,6,10,14,17,25,27]
private noncomputable def leaf12 : SignCertificate.Tree 30 := .leaf [(840,box19),(300,box51),(1260,box50),(240,box52),(30,box53),(60,box54),(180,box55),(420,box18),(30,box56),(120,box57),(30,box58),(270,box59),(30,box60),(30,box61),(360,box62),(330,box63),(120,box64),(180,box65),(240,box66),(180,box67),(90,box68),(60,box69)] [] 1260
private theorem checked12 : leaf12.checkCount tally 6 475020 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box70 : List (Fin 30) := [1,2,7,11,18,25,28]
private noncomputable def pos13 := box70 :: pos11
private noncomputable def neg13 := box70 :: neg0
private noncomputable def mask13 := fullMask 1 box70 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box70 ||| a) eq11
private noncomputable def box71 : List (Fin 30) := [4,5,10,16,19,21,29]
private noncomputable def box72 : List (Fin 30) := [4,8,9,16,17,22,27]
private noncomputable def box73 : List (Fin 30) := [4,9,13,14,17,21,26]
private noncomputable def box74 : List (Fin 30) := [4,6,9,13,16,23,29]
private noncomputable def box75 : List (Fin 30) := [4,9,12,15,20,22,24]
private noncomputable def box76 : List (Fin 30) := [4,8,14,15,20,22,24]
private noncomputable def box77 : List (Fin 30) := [5,6,12,16,20,21,26]
private noncomputable def box78 : List (Fin 30) := [3,5,14,16,20,23,26]
private noncomputable def box79 : List (Fin 30) := [3,6,13,16,20,22,26]
private noncomputable def box80 : List (Fin 30) := [3,5,9,15,20,22,29]
private noncomputable def box81 : List (Fin 30) := [4,5,10,13,19,22,29]
private noncomputable def box82 : List (Fin 30) := [4,6,10,14,17,24,27]
private noncomputable def box83 : List (Fin 30) := [5,9,12,16,19,21,24]
private noncomputable def box84 : List (Fin 30) := [4,6,10,14,21,23,26]
private noncomputable def box85 : List (Fin 30) := [6,10,14,15,17,21,24]
private noncomputable def box86 : List (Fin 30) := [5,10,12,15,19,21,24]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(1950,box19),(30,box71),(30,box72),(2430,box73),(8610,box70),(660,box74),(6330,box18),(30,box75),(300,box76),(330,box77),(210,box78),(1950,box79),(4500,box80),(1470,box81),(1920,box82),(330,box17),(630,box83),(1410,box84),(2340,box85),(1440,box86)] [] 8610
private theorem checked14 : leaf14.checkCount tally 6 475020 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box87 : List (Fin 30) := [5,8,10,13,15,19,21]
private noncomputable def pos15 := box87 :: pos13
private noncomputable def neg15 := box87 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 30 1 1 seedMask [4,6,10,15,17,19,21] [0,10,14,15,19,20,25] [2,5,9,11,19,21,25] [1,7,11,15,17,20,25] [2,5,6,11,14,19,29] [1,2,9,15,18,21,29] [1,2,7,11,18,25,28] [5,8,10,13,15,19,21]
private theorem cached15 : fullMask 1 box87 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box87 ||| a) eq13).trans cached15
private noncomputable def box88 : List (Fin 30) := [2,6,11,15,17,23,29]
private noncomputable def box89 : List (Fin 30) := [1,6,9,17,20,25,29]
private noncomputable def box90 : List (Fin 30) := [2,4,9,17,20,24,29]
private noncomputable def box91 : List (Fin 30) := [2,4,14,17,20,25,27]
private noncomputable def box92 : List (Fin 30) := [1,6,13,16,20,23,29]
private noncomputable def box93 : List (Fin 30) := [1,4,10,18,21,25,29]
private noncomputable def box94 : List (Fin 30) := [2,6,16,20,22,23,25]
private noncomputable def box95 : List (Fin 30) := [2,7,17,18,20,23,25]
private noncomputable def box96 : List (Fin 30) := [2,6,14,17,18,23,27]
private noncomputable def box97 : List (Fin 30) := [2,9,14,16,20,23,25]
private noncomputable def box98 : List (Fin 30) := [2,3,11,18,23,25,28]
private noncomputable def box99 : List (Fin 30) := [2,6,10,18,20,23,27]
private noncomputable def box100 : List (Fin 30) := [2,4,11,16,18,25,29]
private noncomputable def leaf16 : SignCertificate.Tree 30 := .leaf [(660,box88),(540,box89),(5190,box19),(6750,box87),(1650,box17),(120,box90),(660,box91),(1110,box92),(1950,box93),(150,box94),(540,box95),(1080,box96),(900,box97),(540,box18),(60,box98),(210,box99),(870,box100)] [(480,box6)] 5250
private theorem checked16 : leaf16.checkCount tally 6 475020 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 29 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box101 : List (Fin 30) := [0,1,5,12,24,26,28]
private noncomputable def pos17 := box101 :: pos15
private noncomputable def neg17 := box101 :: neg0
private noncomputable def mask17 := fullMask 1 box101 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box101 ||| a) eq15
private noncomputable def box102 : List (Fin 30) := [3,8,10,14,17,20,29]
private noncomputable def box103 : List (Fin 30) := [4,8,13,15,16,20,27]
private noncomputable def box104 : List (Fin 30) := [3,7,10,14,19,23,26]
private noncomputable def box105 : List (Fin 30) := [3,7,9,16,18,22,27]
private noncomputable def box106 : List (Fin 30) := [3,7,10,15,20,22,26]
private noncomputable def box107 : List (Fin 30) := [4,7,11,15,19,22,25]
private noncomputable def box108 : List (Fin 30) := [4,7,14,17,18,21,25]
private noncomputable def box109 : List (Fin 30) := [4,7,13,15,20,21,25]
private noncomputable def box110 : List (Fin 30) := [4,6,10,14,18,22,27]
private noncomputable def box111 : List (Fin 30) := [6,10,13,15,19,21,23]
private noncomputable def box112 : List (Fin 30) := [2,9,13,17,19,23,25]
private noncomputable def box113 : List (Fin 30) := [5,9,13,14,19,20,25]
private noncomputable def box114 : List (Fin 30) := [6,9,11,15,17,21,25]
private noncomputable def box115 : List (Fin 30) := [3,9,11,14,17,21,27]
private noncomputable def box116 : List (Fin 30) := [2,7,13,16,18,20,29]
private noncomputable def box117 : List (Fin 30) := [2,8,10,15,19,23,27]
private noncomputable def box118 : List (Fin 30) := [2,6,9,16,19,22,29]
private noncomputable def box119 : List (Fin 30) := [2,6,10,16,20,21,29]
private noncomputable def box120 : List (Fin 30) := [3,7,14,15,20,22,25]
private noncomputable def box121 : List (Fin 30) := [3,9,12,14,18,20,27]
private noncomputable def box122 : List (Fin 30) := [2,6,10,13,18,23,29]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(990,box101),(330,box102),(30,box103),(150,box104),(90,box105),(30,box106),(480,box107),(120,box108),(180,box109),(30,box110),(60,box111),(330,box18),(30,box112),(120,box113),(210,box114),(150,box115),(90,box116),(150,box117),(180,box118),(120,box119),(30,box120),(60,box121),(120,box122)] [(330,box6),(150,box2)] 840
private theorem checked18 : leaf18.checkCount tally 6 475020 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box123 : List (Fin 30) := [4,5,9,14,17,20,25]
private noncomputable def pos19 := box123 :: pos17
private noncomputable def neg19 := box123 :: neg0
private noncomputable def mask19 := fullMask 1 box123 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box123 ||| a) eq17
private noncomputable def box124 : List (Fin 30) := [2,6,12,15,21,22,27]
private noncomputable def box125 : List (Fin 30) := [2,8,11,13,19,21,29]
private noncomputable def box126 : List (Fin 30) := [1,9,11,16,19,22,29]
private noncomputable def box127 : List (Fin 30) := [1,8,11,15,21,22,29]
private noncomputable def box128 : List (Fin 30) := [2,6,13,15,21,23,26]
private noncomputable def box129 : List (Fin 30) := [2,6,11,14,18,22,29]
private noncomputable def box130 : List (Fin 30) := [2,6,10,14,19,23,28]
private noncomputable def box131 : List (Fin 30) := [2,7,10,15,19,23,27]
private noncomputable def box132 : List (Fin 30) := [3,7,11,14,19,22,26]
private noncomputable def box133 : List (Fin 30) := [2,7,10,18,19,22,27]
private noncomputable def box134 : List (Fin 30) := [1,10,15,19,21,22,26]
private noncomputable def box135 : List (Fin 30) := [1,6,12,15,19,24,29]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(780,box19),(1020,box123),(510,box18),(150,box124),(240,box125),(360,box126),(90,box127),(120,box128),(90,box129),(60,box130),(150,box131),(60,box132),(30,box133),(60,box134),(60,box135)] [(180,box6)] 840
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box136 : List (Fin 30) := [1,5,9,13,17,22,29]
private noncomputable def pos21 := box136 :: pos19
private noncomputable def neg21 := box136 :: neg0
private noncomputable def mask21 := fullMask 1 box136 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box136 ||| a) eq19
private noncomputable def box137 : List (Fin 30) := [4,7,10,15,19,20,27]
private noncomputable def box138 : List (Fin 30) := [4,6,11,14,18,21,27]
private noncomputable def box139 : List (Fin 30) := [4,6,11,16,19,21,26]
private noncomputable def box140 : List (Fin 30) := [2,6,11,16,20,23,26]
private noncomputable def box141 : List (Fin 30) := [2,6,11,15,18,23,27]
private noncomputable def box142 : List (Fin 30) := [2,10,14,18,19,21,25]
private noncomputable def box143 : List (Fin 30) := [2,8,11,15,21,24,25]
private noncomputable def box144 : List (Fin 30) := [2,6,13,15,19,21,28]
private noncomputable def box145 : List (Fin 30) := [3,8,12,16,20,21,25]
private noncomputable def box146 : List (Fin 30) := [3,8,10,15,20,23,25]
private noncomputable def box147 : List (Fin 30) := [4,6,10,15,20,24,25]
private noncomputable def box148 : List (Fin 30) := [4,8,10,14,19,23,25]
private noncomputable def box149 : List (Fin 30) := [2,6,11,13,17,24,28]
private noncomputable def box150 : List (Fin 30) := [4,7,10,14,17,20,28]
private noncomputable def box151 : List (Fin 30) := [3,8,11,13,16,21,28]
private noncomputable def box152 : List (Fin 30) := [2,4,11,14,19,25,28]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(360,box18),(690,box19),(330,box137),(120,box138),(150,box139),(210,box140),(240,box141),(1050,box136),(240,box142),(150,box143),(120,box144),(180,box145),(90,box146),(180,box147),(150,box148),(30,box149),(60,box150),(90,box151),(60,box152)] [] 1050
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box153 : List (Fin 30) := [2,5,10,15,19,23,25]
private noncomputable def pos23 := box153 :: pos21
private noncomputable def neg23 := box153 :: neg0
private noncomputable def mask23 := fullMask 1 box153 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box153 ||| a) eq21
private noncomputable def box154 : List (Fin 30) := [4,8,11,13,18,19,27]
private noncomputable def box155 : List (Fin 30) := [1,8,12,16,20,22,27]
private noncomputable def box156 : List (Fin 30) := [3,6,9,14,17,21,29]
private noncomputable def box157 : List (Fin 30) := [3,6,11,14,17,22,27]
private noncomputable def box158 : List (Fin 30) := [3,8,11,14,18,22,25]
private noncomputable def box159 : List (Fin 30) := [2,7,11,14,18,20,29]
private noncomputable def box160 : List (Fin 30) := [1,9,11,15,18,22,29]
private noncomputable def box161 : List (Fin 30) := [1,7,11,17,20,22,28]
private noncomputable def box162 : List (Fin 30) := [1,4,10,18,21,25,27]
private noncomputable def box163 : List (Fin 30) := [4,8,13,14,18,21,24]
private noncomputable def box164 : List (Fin 30) := [1,5,11,14,20,24,29]
private noncomputable def box165 : List (Fin 30) := [4,8,10,14,17,21,26]
private noncomputable def box166 : List (Fin 30) := [1,6,9,14,18,26,29]
private noncomputable def box167 : List (Fin 30) := [2,8,11,14,17,21,28]
private noncomputable def box168 : List (Fin 30) := [4,6,9,13,16,21,29]
private noncomputable def box169 : List (Fin 30) := [3,9,11,13,17,20,27]
private noncomputable def box170 : List (Fin 30) := [4,7,9,14,17,20,28]
private noncomputable def box171 : List (Fin 30) := [1,6,13,17,20,24,26]
private noncomputable def box172 : List (Fin 30) := [3,6,11,13,19,21,27]
private noncomputable def box173 : List (Fin 30) := [4,6,12,14,18,21,26]
private noncomputable def box174 : List (Fin 30) := [3,6,8,14,18,22,28]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(690,box19),(90,box154),(1080,box153),(360,box155),(210,box156),(60,box157),(120,box158),(120,box159),(180,box160),(420,box18),(330,box161),(60,box162),(30,box163),(180,box164),(120,box165),(30,box166),(60,box167),(540,box168),(30,box169),(120,box170),(150,box17),(120,box171),(90,box172),(150,box173),(60,box174)] [] 1260
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box175 : List (Fin 30) := [1,8,11,14,18,23,28]
private noncomputable def box176 : List (Fin 30) := [1,8,10,17,19,24,26]
private noncomputable def box177 : List (Fin 30) := [2,7,12,14,21,22,25]
private noncomputable def box178 : List (Fin 30) := [4,5,6,13,18,23,29]
private noncomputable def box179 : List (Fin 30) := [4,5,6,16,18,22,29]
private noncomputable def box180 : List (Fin 30) := [2,4,6,14,20,24,29]
private noncomputable def box181 : List (Fin 30) := [0,6,13,16,19,25,29]
private noncomputable def box182 : List (Fin 30) := [5,9,13,14,15,17,26]
private noncomputable def box183 : List (Fin 30) := [4,9,13,14,17,20,23]
private noncomputable def box184 : List (Fin 30) := [5,10,11,15,16,20,23]
private noncomputable def box185 : List (Fin 30) := [2,5,8,10,20,25,28]
private noncomputable def box186 : List (Fin 30) := [2,7,11,15,18,20,27]
private noncomputable def box187 : List (Fin 30) := [1,7,10,16,19,21,29]
private noncomputable def box188 : List (Fin 30) := [2,7,11,13,18,21,27]
private noncomputable def box189 : List (Fin 30) := [2,7,9,11,19,21,29]
private noncomputable def box190 : List (Fin 30) := [2,7,10,13,19,21,27]
private noncomputable def box191 : List (Fin 30) := [2,7,10,16,17,21,27]
private noncomputable def box192 : List (Fin 30) := [2,6,9,17,19,21,27]
private noncomputable def box193 : List (Fin 30) := [1,3,11,15,19,25,29]
private noncomputable def box194 : List (Fin 30) := [1,6,14,15,17,25,27]
private noncomputable def box195 : List (Fin 30) := [1,5,9,14,22,25,27]
private noncomputable def box196 : List (Fin 30) := [1,10,14,17,19,21,25]
private noncomputable def box197 : List (Fin 30) := [1,4,14,18,22,24,25]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(360,box175),(210,box176),(900,box177),(1050,box178),(1680,box179),(60,box180),(450,box181),(240,box182),(2130,box183),(1920,box184),(270,box185),(180,box17),(4830,box19),(1080,box186),(1050,box187),(930,box188),(540,box189),(390,box190),(360,box191),(930,box192),(630,box193),(150,box194),(1440,box195),(1260,box196),(360,box197)] [] 5460
private theorem checked25 : leaf25.checkCount tally 6 475020 mask23 pos23 neg0 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq23 checked25
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg0 := SignCertificate.splitExcludes box153 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg0 := SignCertificate.splitExcludes box136 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg0 := SignCertificate.splitExcludes box123 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos15 neg0 := SignCertificate.splitExcludes box101 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 29 6 pos13 neg0 := SignCertificate.splitExcludes box87 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 29 6 pos11 neg0 := SignCertificate.splitExcludes box70 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box50 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box42 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box35 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box27 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box26 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box20 (by decide) ok3 ok2
private noncomputable def box198 : List (Fin 30) := [2,5,10,12,16,20,24]
private noncomputable def pos26 := box198 :: pos0
private noncomputable def neg26 := box198 :: seedNeg
private noncomputable def mask26 := fullMask 1 box198 ||| mask0
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box198 ||| a) eq0
private noncomputable def box199 : List (Fin 30) := [1,7,12,14,22,25,29]
private noncomputable def box200 : List (Fin 30) := [4,7,8,14,18,23,29]
private noncomputable def box201 : List (Fin 30) := [1,8,11,15,19,26,29]
private noncomputable def box202 : List (Fin 30) := [1,7,11,15,21,25,29]
private noncomputable def box203 : List (Fin 30) := [3,6,8,15,19,27,28]
private noncomputable def box204 : List (Fin 30) := [1,7,13,15,22,27,28]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(30,box199),(210,box17),(390,box198),(90,box18),(60,box200),(30,box201),(90,box202),(30,box203),(30,box204)] [(60,box12)] 210
private theorem checked27 : leaf27.checkCount tally 6 475020 mask0 pos0 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos0 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq0 checked27
private noncomputable def box205 : List (Fin 30) := [0,10,15,18,20,21,24]
private noncomputable def pos28 := box205 :: pos26
private noncomputable def neg28 := box205 :: seedNeg
private noncomputable def mask28 := fullMask 1 box205 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box205 ||| a) eq26
private noncomputable def box206 : List (Fin 30) := [0,5,7,15,21,26,29]
private noncomputable def pos29 := box206 :: pos26
private noncomputable def neg29 := box206 :: neg28
private noncomputable def mask29 := fullMask 1 box206 ||| mask26
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box206 ||| a) eq26
private noncomputable def box207 : List (Fin 30) := [1,4,6,11,17,24,28]
private noncomputable def pos30 := box207 :: pos26
private noncomputable def neg30 := box207 :: neg29
private noncomputable def mask30 := fullMask 1 box207 ||| mask26
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box207 ||| a) eq26
private noncomputable def box208 : List (Fin 30) := [5,9,10,13,20,22,26]
private noncomputable def box209 : List (Fin 30) := [3,7,12,14,16,22,29]
private noncomputable def box210 : List (Fin 30) := [3,8,10,15,16,22,29]
private noncomputable def box211 : List (Fin 30) := [2,7,10,15,20,26,27]
private noncomputable def box212 : List (Fin 30) := [3,8,9,14,22,23,27]
private noncomputable def box213 : List (Fin 30) := [3,8,10,15,21,23,26]
private noncomputable def box214 : List (Fin 30) := [3,9,13,15,20,21,26]
private noncomputable def box215 : List (Fin 30) := [3,9,13,14,19,22,26]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(390,box207),(150,box18),(90,box205),(30,box208),(30,box209),(30,box210),(30,box211),(30,box212),(30,box213),(30,box214),(90,box215)] [(30,box19)] 210
private theorem checked31 : leaf31.checkCount tally 6 475020 mask26 pos26 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos26 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq26 checked31
private noncomputable def box216 : List (Fin 30) := [1,7,10,14,18,20,23]
private noncomputable def pos32 := box216 :: pos30
private noncomputable def neg32 := box216 :: neg29
private noncomputable def mask32 := fullMask 1 box216 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box216 ||| a) eq30
private noncomputable def box217 : List (Fin 30) := [3,6,11,13,16,25,29]
private noncomputable def box218 : List (Fin 30) := [3,5,10,12,24,27,28]
private noncomputable def box219 : List (Fin 30) := [4,5,12,13,18,25,28]
private noncomputable def box220 : List (Fin 30) := [3,6,12,13,17,26,28]
private noncomputable def box221 : List (Fin 30) := [3,5,12,13,19,26,28]
private noncomputable def box222 : List (Fin 30) := [5,6,9,13,17,25,28]
private noncomputable def box223 : List (Fin 30) := [5,6,8,12,19,24,29]
private noncomputable def box224 : List (Fin 30) := [2,6,12,14,19,25,28]
private noncomputable def box225 : List (Fin 30) := [3,6,11,15,17,24,28]
private noncomputable def box226 : List (Fin 30) := [2,5,11,16,21,24,28]
private noncomputable def box227 : List (Fin 30) := [3,5,9,16,19,25,28]
private noncomputable def box228 : List (Fin 30) := [3,8,11,13,16,25,28]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(540,box17),(1020,box216),(360,box217),(30,box218),(90,box219),(30,box220),(30,box221),(30,box222),(60,box223),(120,box224),(30,box225),(120,box226),(210,box206),(60,box227),(90,box228)] [(120,box6)] 630
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box229 : List (Fin 30) := [2,4,5,8,13,26,28]
private noncomputable def pos34 := box229 :: pos32
private noncomputable def neg34 := box229 :: neg29
private noncomputable def mask34 := fullMask 1 box229 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box229 ||| a) eq32
private noncomputable def box230 : List (Fin 30) := [1,7,10,17,20,25,29]
private noncomputable def box231 : List (Fin 30) := [5,7,11,15,16,22,27]
private noncomputable def box232 : List (Fin 30) := [3,8,11,14,17,23,27]
private noncomputable def box233 : List (Fin 30) := [3,10,12,16,19,22,25]
private noncomputable def box234 : List (Fin 30) := [1,7,12,16,22,23,29]
private noncomputable def box235 : List (Fin 30) := [1,7,13,17,20,23,29]
private noncomputable def box236 : List (Fin 30) := [3,7,14,17,21,22,25]
private noncomputable def box237 : List (Fin 30) := [3,7,11,14,17,21,29]
private noncomputable def box238 : List (Fin 30) := [1,6,12,14,23,25,29]
private noncomputable def box239 : List (Fin 30) := [3,7,13,17,19,24,25]
private noncomputable def box240 : List (Fin 30) := [5,7,10,17,19,23,25]
private noncomputable def box241 : List (Fin 30) := [1,7,11,17,19,25,29]
private noncomputable def box242 : List (Fin 30) := [7,9,11,14,17,22,25]
private noncomputable def box243 : List (Fin 30) := [6,10,11,14,17,22,25]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(120,box230),(30,box231),(1530,box205),(2280,box229),(60,box232),(300,box233),(990,box18),(360,box234),(30,box235),(330,box236),(240,box237),(30,box238),(150,box239),(90,box240),(300,box241),(30,box242),(330,box243)] [] 1680
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box244 : List (Fin 30) := [1,6,9,14,19,20,25]
private noncomputable def pos36 := box244 :: pos34
private noncomputable def neg36 := box244 :: neg29
private noncomputable def mask36 := fullMask 1 box244 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box244 ||| a) eq34
private noncomputable def box245 : List (Fin 30) := [3,8,11,13,16,24,28]
private noncomputable def box246 : List (Fin 30) := [3,8,10,13,17,24,28]
private noncomputable def box247 : List (Fin 30) := [3,5,12,16,18,23,28]
private noncomputable def box248 : List (Fin 30) := [4,5,11,15,18,23,28]
private noncomputable def box249 : List (Fin 30) := [3,5,11,14,17,24,29]
private noncomputable def box250 : List (Fin 30) := [2,7,12,13,18,23,29]
private noncomputable def box251 : List (Fin 30) := [4,5,11,12,18,24,29]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(150,box17),(90,box206),(360,box244),(120,box245),(30,box246),(60,box18),(30,box247),(30,box248),(30,box249),(60,box250),(30,box251)] [(90,box6)] 210
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box252 : List (Fin 30) := [2,4,7,9,13,20,29]
private noncomputable def pos38 := box252 :: pos36
private noncomputable def neg38 := box252 :: neg29
private noncomputable def mask38 := fullMask 1 box252 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box252 ||| a) eq36
private noncomputable def box253 : List (Fin 30) := [6,8,13,14,15,25,26]
private noncomputable def box254 : List (Fin 30) := [5,6,13,15,20,23,25]
private noncomputable def box255 : List (Fin 30) := [5,6,11,17,19,24,25]
private noncomputable def box256 : List (Fin 30) := [3,6,11,16,19,25,26]
private noncomputable def box257 : List (Fin 30) := [3,5,15,17,19,25,26]
private noncomputable def box258 : List (Fin 30) := [3,5,12,15,17,25,28]
private noncomputable def box259 : List (Fin 30) := [1,6,14,17,22,24,28]
private noncomputable def box260 : List (Fin 30) := [3,5,11,13,19,25,28]
private noncomputable def box261 : List (Fin 30) := [1,5,13,18,22,25,28]
private noncomputable def box262 : List (Fin 30) := [4,6,11,15,19,23,26]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(270,box17),(810,box252),(570,box18),(360,box205),(60,box253),(30,box254),(60,box255),(240,box256),(30,box257),(60,box258),(210,box259),(120,box260),(30,box261),(30,box262)] [(180,box1)] 630
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box263 : List (Fin 30) := [1,2,6,11,20,24,29]
private noncomputable def pos40 := box263 :: pos38
private noncomputable def neg40 := box263 :: neg29
private noncomputable def mask40 : Nat := unionDigits% 30 1 1 seedMask [0,3,7,12,24,26,28] [2,5,10,12,16,20,24] [1,4,6,11,17,24,28] [1,7,10,14,18,20,23] [2,4,5,8,13,26,28] [1,6,9,14,19,20,25] [2,4,7,9,13,20,29] [1,2,6,11,20,24,29]
private theorem cached40 : fullMask 1 box263 ||| mask38 = mask40 := by decide +kernel
private theorem eq40 : fullUnion 1 pos40 = mask40 := (congrArg (fun a => fullMask 1 box263 ||| a) eq38).trans cached40
private noncomputable def box264 : List (Fin 30) := [5,9,12,13,17,21,26]
private noncomputable def box265 : List (Fin 30) := [3,7,13,14,19,23,26]
private noncomputable def box266 : List (Fin 30) := [5,8,10,13,17,23,26]
private noncomputable def box267 : List (Fin 30) := [5,7,12,15,17,21,26]
private noncomputable def box268 : List (Fin 30) := [4,8,12,15,19,21,25]
private noncomputable def box269 : List (Fin 30) := [4,9,13,14,19,21,25]
private noncomputable def box270 : List (Fin 30) := [4,8,10,15,21,22,25]
private noncomputable def box271 : List (Fin 30) := [3,7,11,15,16,23,28]
private noncomputable def box272 : List (Fin 30) := [4,7,10,13,16,23,28]
private noncomputable def box273 : List (Fin 30) := [3,5,10,14,19,25,28]
private noncomputable def box274 : List (Fin 30) := [3,5,9,15,19,25,28]
private noncomputable def box275 : List (Fin 30) := [3,7,10,14,18,22,28]
private noncomputable def box276 : List (Fin 30) := [4,9,10,16,19,22,25]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(210,box17),(630,box263),(420,box18),(150,box264),(30,box265),(30,box266),(210,box267),(180,box268),(60,box269),(60,box270),(120,box271),(30,box272),(180,box273),(60,box274),(240,box275),(90,box276)] [] 630
private theorem checked41 : leaf41.checkCount tally 6 475020 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box277 : List (Fin 30) := [1,6,8,11,14,22,28]
private noncomputable def pos42 := box277 :: pos40
private noncomputable def neg42 := box277 :: neg29
private noncomputable def mask42 := fullMask 1 box277 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box277 ||| a) eq40
private noncomputable def box278 : List (Fin 30) := [3,5,12,16,19,23,27]
private noncomputable def box279 : List (Fin 30) := [3,5,11,18,20,25,26]
private noncomputable def box280 : List (Fin 30) := [4,7,13,16,17,21,26]
private noncomputable def box281 : List (Fin 30) := [2,5,10,13,20,25,29]
private noncomputable def box282 : List (Fin 30) := [2,4,9,18,20,25,29]
private noncomputable def box283 : List (Fin 30) := [4,7,10,16,19,24,25]
private noncomputable def box284 : List (Fin 30) := [3,7,14,17,18,24,25]
private noncomputable def box285 : List (Fin 30) := [2,7,13,17,19,24,26]
private noncomputable def box286 : List (Fin 30) := [4,7,10,13,18,20,29]
private noncomputable def box287 : List (Fin 30) := [3,4,13,16,17,25,29]
private noncomputable def box288 : List (Fin 30) := [3,7,11,16,17,20,29]
private noncomputable def box289 : List (Fin 30) := [3,7,9,13,20,25,27]
private noncomputable def box290 : List (Fin 30) := [3,4,10,15,19,25,29]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(720,box17),(810,box278),(120,box279),(1290,box205),(2460,box277),(60,box280),(420,box281),(30,box282),(210,box283),(30,box284),(330,box206),(450,box285),(210,box286),(240,box287),(120,box288),(150,box289),(210,box290)] [(660,box2)] 1680
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box291 : List (Fin 30) := [1,4,10,12,17,19,28]
private noncomputable def pos44 := box291 :: pos42
private noncomputable def neg44 := box291 :: neg29
private noncomputable def mask44 := fullMask 1 box291 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box291 ||| a) eq42
private noncomputable def box292 : List (Fin 30) := [3,7,11,15,21,24,25]
private noncomputable def box293 : List (Fin 30) := [6,8,10,14,16,22,26]
private noncomputable def box294 : List (Fin 30) := [3,9,13,14,20,22,25]
private noncomputable def box295 : List (Fin 30) := [6,8,9,14,20,23,25]
private noncomputable def box296 : List (Fin 30) := [3,6,12,14,22,23,26]
private noncomputable def box297 : List (Fin 30) := [2,5,9,14,22,24,29]
private noncomputable def box298 : List (Fin 30) := [3,6,9,16,20,23,27]
private noncomputable def box299 : List (Fin 30) := [3,6,9,15,21,23,27]
private noncomputable def box300 : List (Fin 30) := [2,6,11,16,21,23,27]
private noncomputable def box301 : List (Fin 30) := [3,7,13,16,20,22,25]
private noncomputable def box302 : List (Fin 30) := [3,8,13,16,18,22,25]
private noncomputable def box303 : List (Fin 30) := [2,8,13,16,20,22,26]
private noncomputable def box304 : List (Fin 30) := [3,6,11,14,20,25,26]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(150,box17),(1860,box291),(450,box292),(90,box205),(30,box293),(750,box18),(750,box206),(30,box294),(390,box295),(90,box296),(600,box297),(120,box298),(180,box299),(270,box300),(270,box301),(90,box302),(210,box303),(240,box304)] [(270,box11)] 1470
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box305 : List (Fin 30) := [2,6,10,13,15,20,25]
private noncomputable def pos46 := box305 :: pos44
private noncomputable def neg46 := box305 :: neg29
private noncomputable def mask46 := fullMask 1 box305 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box305 ||| a) eq44
private noncomputable def box306 : List (Fin 30) := [4,6,8,12,18,24,29]
private noncomputable def box307 : List (Fin 30) := [5,10,12,16,18,22,23]
private noncomputable def box308 : List (Fin 30) := [1,9,12,18,19,24,28]
private noncomputable def box309 : List (Fin 30) := [3,5,11,14,19,23,28]
private noncomputable def box310 : List (Fin 30) := [3,4,12,14,19,24,29]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(150,box17),(360,box305),(30,box306),(30,box307),(60,box308),(180,box18),(30,box309),(30,box310),(150,box206)] [(120,box6)] 210
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box311 : List (Fin 30) := [3,5,9,12,15,19,25]
private noncomputable def pos48 := box311 :: pos46
private noncomputable def neg48 := box311 :: neg29
private noncomputable def mask48 := fullMask 1 box311 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box311 ||| a) eq46
private noncomputable def box312 : List (Fin 30) := [2,4,12,14,22,24,29]
private noncomputable def box313 : List (Fin 30) := [3,4,11,14,21,23,29]
private noncomputable def box314 : List (Fin 30) := [3,4,8,20,22,23,29]
private noncomputable def box315 : List (Fin 30) := [2,6,11,14,22,23,28]
private noncomputable def box316 : List (Fin 30) := [2,8,11,13,20,23,28]
private noncomputable def box317 : List (Fin 30) := [2,7,11,14,19,24,28]
private noncomputable def box318 : List (Fin 30) := [2,8,11,14,20,22,28]
private noncomputable def box319 : List (Fin 30) := [1,8,12,14,22,23,29]
private noncomputable def box320 : List (Fin 30) := [1,8,11,14,21,24,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(3060,box17),(7350,box311),(3690,box18),(1530,box205),(3930,box206),(930,box312),(90,box313),(120,box314),(930,box315),(900,box316),(2760,box317),(360,box318),(150,box319),(660,box320)] [(1260,box6)] 5880
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box321 : List (Fin 30) := [0,9,13,15,17,24,25]
private noncomputable def pos50 := box321 :: pos48
private noncomputable def neg50 := box321 :: neg29
private noncomputable def mask50 := fullMask 1 box321 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box321 ||| a) eq48
private noncomputable def box322 : List (Fin 30) := [2,5,7,10,19,21,28]
private noncomputable def pos51 := box322 :: pos48
private noncomputable def neg51 := box322 :: neg50
private noncomputable def mask51 := fullMask 1 box322 ||| mask48
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box322 ||| a) eq48
private noncomputable def box323 : List (Fin 30) := [3,4,11,13,19,25,29]
private noncomputable def box324 : List (Fin 30) := [4,9,12,14,18,20,26]
private noncomputable def box325 : List (Fin 30) := [3,8,13,14,16,20,29]
private noncomputable def box326 : List (Fin 30) := [3,6,10,12,18,23,29]
private noncomputable def box327 : List (Fin 30) := [4,6,11,13,16,22,29]
private noncomputable def box328 : List (Fin 30) := [3,6,13,16,19,22,26]
private noncomputable def box329 : List (Fin 30) := [3,6,11,15,20,23,26]
private noncomputable def box330 : List (Fin 30) := [4,9,11,14,16,22,26]
private noncomputable def box331 : List (Fin 30) := [3,6,12,14,20,24,26]
private noncomputable def box332 : List (Fin 30) := [1,4,14,15,23,25,29]
private noncomputable def box333 : List (Fin 30) := [1,4,12,17,20,26,29]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(420,box17),(30,box323),(780,box321),(1380,box322),(90,box324),(120,box325),(630,box18),(120,box326),(150,box327),(90,box328),(60,box329),(60,box330),(300,box331),(240,box332),(60,box333)] [(30,box6)] 1050
private theorem checked52 : leaf52.checkCount tally 6 475020 mask48 pos48 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos48 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq48 checked52
private noncomputable def box334 : List (Fin 30) := [1,4,11,15,18,22,24]
private noncomputable def pos53 := box334 :: pos51
private noncomputable def neg53 := box334 :: neg50
private noncomputable def mask53 := fullMask 1 box334 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box334 ||| a) eq51
private noncomputable def box335 : List (Fin 30) := [2,6,10,14,20,25,28]
private noncomputable def box336 : List (Fin 30) := [3,8,12,14,17,21,27]
private noncomputable def box337 : List (Fin 30) := [3,7,8,13,19,23,29]
private noncomputable def box338 : List (Fin 30) := [3,7,10,12,19,23,28]
private noncomputable def box339 : List (Fin 30) := [2,6,9,14,20,26,28]
private noncomputable def box340 : List (Fin 30) := [2,6,9,13,21,26,28]
private noncomputable def box341 : List (Fin 30) := [5,9,10,13,17,20,27]
private noncomputable def box342 : List (Fin 30) := [3,6,9,12,20,25,28]
private noncomputable def box343 : List (Fin 30) := [3,6,10,13,17,23,29]
private noncomputable def box344 : List (Fin 30) := [2,8,10,14,19,25,27]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(60,box335),(240,box334),(120,box206),(60,box18),(30,box321),(60,box336),(60,box337),(30,box338),(60,box339),(30,box340),(60,box341),(30,box342),(30,box343),(30,box344)] [] 210
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box345 : List (Fin 30) := [3,7,11,12,16,19,21]
private noncomputable def pos55 := box345 :: pos53
private noncomputable def neg55 := box345 :: neg50
private noncomputable def mask55 := fullMask 1 box345 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box345 ||| a) eq53
private noncomputable def box346 : List (Fin 30) := [2,6,10,15,21,23,28]
private noncomputable def box347 : List (Fin 30) := [1,6,10,17,20,24,29]
private noncomputable def box348 : List (Fin 30) := [2,5,13,14,20,24,28]
private noncomputable def box349 : List (Fin 30) := [2,6,8,13,20,25,29]
private noncomputable def box350 : List (Fin 30) := [1,5,8,14,24,27,29]
private noncomputable def box351 : List (Fin 30) := [4,6,8,14,18,25,27]
private noncomputable def box352 : List (Fin 30) := [5,6,8,13,19,23,28]
private noncomputable def box353 : List (Fin 30) := [2,6,12,14,20,23,28]
private noncomputable def box354 : List (Fin 30) := [2,5,10,15,20,25,28]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(60,box346),(60,box347),(120,box206),(390,box17),(30,box18),(240,box321),(480,box345),(30,box348),(150,box349),(90,box350),(30,box351),(30,box352),(90,box353),(90,box354)] [(90,box6)] 420
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box355 : List (Fin 30) := [1,3,6,11,20,26,29]
private noncomputable def pos57 := box355 :: pos55
private noncomputable def neg57 := box355 :: neg50
private noncomputable def mask57 : Nat := unionDigits% 30 1 1 mask40 [1,6,8,11,14,22,28] [1,4,10,12,17,19,28] [2,6,10,13,15,20,25] [3,5,9,12,15,19,25] [2,5,7,10,19,21,28] [1,4,11,15,18,22,24] [3,7,11,12,16,19,21] [1,3,6,11,20,26,29]
private theorem cached57 : fullMask 1 box355 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box355 ||| a) eq55).trans cached57
private noncomputable def box356 : List (Fin 30) := [4,7,9,14,16,22,28]
private noncomputable def box357 : List (Fin 30) := [4,7,10,13,17,22,27]
private noncomputable def box358 : List (Fin 30) := [2,5,13,18,19,22,28]
private noncomputable def box359 : List (Fin 30) := [2,5,12,16,19,23,28]
private noncomputable def box360 : List (Fin 30) := [2,5,10,16,21,23,28]
private noncomputable def box361 : List (Fin 30) := [2,8,13,14,19,22,27]
private noncomputable def box362 : List (Fin 30) := [4,8,12,14,19,22,24]
private noncomputable def box363 : List (Fin 30) := [4,7,9,14,19,21,27]
private noncomputable def box364 : List (Fin 30) := [5,7,10,15,18,22,25]
private noncomputable def box365 : List (Fin 30) := [5,7,10,17,18,21,25]
private noncomputable def box366 : List (Fin 30) := [5,7,12,14,18,21,25]
private noncomputable def box367 : List (Fin 30) := [2,8,12,15,18,21,28]
private noncomputable def box368 : List (Fin 30) := [5,7,10,14,18,23,25]
private noncomputable def box369 : List (Fin 30) := [4,7,8,13,19,22,28]
private noncomputable def box370 : List (Fin 30) := [4,7,10,14,18,22,26]
private noncomputable def box371 : List (Fin 30) := [2,4,10,17,21,24,28]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(1260,box355),(870,box321),(480,box18),(30,box356),(210,box357),(30,box358),(330,box359),(420,box360),(180,box361),(270,box362),(390,box363),(300,box364),(60,box365),(90,box366),(180,box367),(30,box368),(150,box369),(90,box370),(120,box371)] [(90,box6)] 1260
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box372 : List (Fin 30) := [1,2,12,14,17,24,28]
private noncomputable def pos59 := box372 :: pos57
private noncomputable def neg59 := box372 :: neg50
private noncomputable def mask59 := fullMask 1 box372 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box372 ||| a) eq57
private noncomputable def box373 : List (Fin 30) := [4,6,8,15,18,23,27]
private noncomputable def box374 : List (Fin 30) := [4,6,8,14,19,23,27]
private noncomputable def box375 : List (Fin 30) := [3,7,9,11,18,23,29]
private noncomputable def box376 : List (Fin 30) := [5,8,10,13,16,20,27]
private noncomputable def box377 : List (Fin 30) := [3,8,11,15,18,20,27]
private noncomputable def box378 : List (Fin 30) := [4,8,11,13,17,20,27]
private noncomputable def box379 : List (Fin 30) := [4,8,9,13,18,22,26]
private noncomputable def box380 : List (Fin 30) := [3,7,11,16,20,22,25]
private noncomputable def box381 : List (Fin 30) := [4,8,11,15,16,22,25]
private noncomputable def box382 : List (Fin 30) := [3,6,11,16,19,22,26]
private noncomputable def box383 : List (Fin 30) := [3,8,10,16,19,22,25]
private noncomputable def box384 : List (Fin 30) := [5,6,11,13,20,23,25]
private noncomputable def box385 : List (Fin 30) := [3,6,10,13,18,21,29]
private noncomputable def box386 : List (Fin 30) := [6,9,10,13,19,20,25]
private noncomputable def box387 : List (Fin 30) := [4,9,11,13,18,21,25]
private noncomputable def box388 : List (Fin 30) := [4,9,11,16,20,21,23]
private noncomputable def box389 : List (Fin 30) := [4,5,9,15,20,22,27]
private noncomputable def box390 : List (Fin 30) := [4,6,10,12,20,22,27]
private noncomputable def box391 : List (Fin 30) := [4,7,10,11,19,23,27]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(330,box18),(2520,box372),(240,box373),(390,box374),(510,box375),(600,box17),(1590,box206),(210,box376),(30,box377),(240,box378),(30,box379),(240,box380),(30,box381),(300,box382),(1020,box383),(480,box384),(420,box385),(630,box386),(120,box387),(390,box388),(240,box389),(60,box390),(180,box391)] [] 2520
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box392 : List (Fin 30) := [3,4,7,14,20,21,24]
private noncomputable def pos61 := box392 :: pos59
private noncomputable def neg61 := box392 :: neg50
private noncomputable def mask61 := fullMask 1 box392 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box392 ||| a) eq59
private noncomputable def box393 : List (Fin 30) := [5,8,11,13,16,18,28]
private noncomputable def box394 : List (Fin 30) := [2,6,12,16,19,22,27]
private noncomputable def box395 : List (Fin 30) := [1,6,10,15,19,25,29]
private noncomputable def box396 : List (Fin 30) := [1,6,9,13,22,26,29]
private noncomputable def box397 : List (Fin 30) := [1,6,11,13,18,28,29]
private noncomputable def box398 : List (Fin 30) := [2,5,10,13,19,27,28]
private noncomputable def box399 : List (Fin 30) := [2,8,10,13,18,23,28]
private noncomputable def box400 : List (Fin 30) := [2,9,11,12,17,22,29]
private noncomputable def box401 : List (Fin 30) := [1,5,11,16,21,26,28]
private noncomputable def box402 : List (Fin 30) := [2,5,11,16,19,23,28]
private noncomputable def box403 : List (Fin 30) := [6,8,11,12,15,22,26]
private noncomputable def box404 : List (Fin 30) := [2,6,10,12,17,26,29]
private noncomputable def box405 : List (Fin 30) := [1,6,13,15,19,26,28]
private noncomputable def box406 : List (Fin 30) := [5,9,11,13,17,19,26]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(180,box321),(240,box17),(630,box392),(60,box393),(30,box394),(300,box18),(330,box395),(30,box396),(60,box397),(60,box398),(180,box399),(150,box400),(90,box401),(150,box402),(90,box403),(60,box404),(30,box405),(30,box406)] [] 630
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box407 : List (Fin 30) := [4,6,8,11,14,18,27]
private noncomputable def pos63 := box407 :: pos61
private noncomputable def neg63 := box407 :: neg50
private noncomputable def mask63 := fullMask 1 box407 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box407 ||| a) eq61
private noncomputable def box408 : List (Fin 30) := [1,3,11,16,22,26,29]
private noncomputable def box409 : List (Fin 30) := [3,7,10,15,20,23,25]
private noncomputable def box410 : List (Fin 30) := [2,7,10,19,22,23,25]
private noncomputable def box411 : List (Fin 30) := [2,6,10,17,21,23,26]
private noncomputable def box412 : List (Fin 30) := [2,5,10,17,19,23,28]
private noncomputable def box413 : List (Fin 30) := [2,5,9,17,20,23,28]
private noncomputable def box414 : List (Fin 30) := [2,5,12,18,20,23,26]
private noncomputable def box415 : List (Fin 30) := [1,3,12,20,24,25,28]
private noncomputable def box416 : List (Fin 30) := [3,7,9,12,20,22,28]
private noncomputable def box417 : List (Fin 30) := [2,7,10,16,20,21,28]
private noncomputable def box418 : List (Fin 30) := [1,5,10,17,21,23,29]
private noncomputable def box419 : List (Fin 30) := [1,3,13,19,21,24,29]
private noncomputable def box420 : List (Fin 30) := [2,3,10,19,22,23,29]
private noncomputable def box421 : List (Fin 30) := [3,5,10,12,22,23,28]
private noncomputable def box422 : List (Fin 30) := [1,5,10,15,22,26,28]
private noncomputable def box423 : List (Fin 30) := [1,5,12,18,22,23,28]
private noncomputable def box424 : List (Fin 30) := [3,8,10,13,19,22,26]
private noncomputable def box425 : List (Fin 30) := [1,7,14,19,20,23,26]
private noncomputable def box426 : List (Fin 30) := [3,5,10,18,19,23,26]
private noncomputable def box427 : List (Fin 30) := [1,3,12,18,21,25,29]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(1680,box321),(2070,box407),(510,box206),(750,box408),(180,box409),(150,box410),(30,box411),(90,box412),(120,box413),(510,box414),(30,box415),(270,box416),(960,box417),(150,box418),(390,box419),(240,box420),(60,box421),(120,box422),(450,box423),(30,box424),(30,box425),(30,box17),(90,box426),(60,box427)] [] 2100
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box428 : List (Fin 30) := [3,8,10,11,13,22,25]
private noncomputable def pos65 := box428 :: pos63
private noncomputable def neg65 := box428 :: neg50
private noncomputable def mask65 := fullMask 1 box428 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box428 ||| a) eq63
private noncomputable def box429 : List (Fin 30) := [2,6,9,16,19,23,27]
private noncomputable def box430 : List (Fin 30) := [1,4,14,17,21,23,28]
private noncomputable def box431 : List (Fin 30) := [2,7,12,16,18,20,28]
private noncomputable def box432 : List (Fin 30) := [1,6,11,17,19,24,28]
private noncomputable def box433 : List (Fin 30) := [1,5,14,18,20,23,27]
private noncomputable def box434 : List (Fin 30) := [1,5,11,18,20,24,28]
private noncomputable def box435 : List (Fin 30) := [1,4,13,18,19,23,29]
private noncomputable def box436 : List (Fin 30) := [1,4,9,16,19,27,29]
private noncomputable def box437 : List (Fin 30) := [2,6,13,15,18,21,28]
private noncomputable def box438 : List (Fin 30) := [2,4,14,17,18,24,27]
private noncomputable def box439 : List (Fin 30) := [4,6,10,15,17,20,28]
private noncomputable def box440 : List (Fin 30) := [2,4,12,18,20,24,26]
private noncomputable def box441 : List (Fin 30) := [2,6,9,13,19,24,28]
private noncomputable def box442 : List (Fin 30) := [3,6,13,15,18,20,27]
private noncomputable def box443 : List (Fin 30) := [4,9,12,14,17,20,24]
private noncomputable def box444 : List (Fin 30) := [1,6,13,16,19,23,28]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(990,box428),(840,box206),(420,box429),(180,box430),(60,box17),(120,box321),(270,box431),(330,box432),(180,box433),(30,box434),(60,box435),(150,box436),(30,box437),(90,box438),(60,box439),(90,box18),(210,box440),(30,box441),(60,box442),(240,box443),(120,box444)] [(60,box6)] 1050
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box445 : List (Fin 30) := [1,7,10,13,18,23,28]
private noncomputable def pos67 := box445 :: pos65
private noncomputable def neg67 := box445 :: neg50
private noncomputable def mask67 := fullMask 1 box445 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box445 ||| a) eq65
private noncomputable def box446 : List (Fin 30) := [2,5,9,12,20,25,28]
private noncomputable def box447 : List (Fin 30) := [3,7,11,15,19,21,25]
private noncomputable def box448 : List (Fin 30) := [2,4,8,14,20,24,29]
private noncomputable def box449 : List (Fin 30) := [2,5,11,14,17,22,29]
private noncomputable def box450 : List (Fin 30) := [4,6,9,12,16,21,29]
private noncomputable def box451 : List (Fin 30) := [3,5,8,12,20,24,28]
private noncomputable def box452 : List (Fin 30) := [1,5,12,16,19,22,29]
private noncomputable def box453 : List (Fin 30) := [3,6,10,16,19,21,26]
private noncomputable def box454 : List (Fin 30) := [3,6,11,14,18,22,26]
private noncomputable def box455 : List (Fin 30) := [3,6,11,16,18,21,26]
private noncomputable def box456 : List (Fin 30) := [2,5,11,15,20,22,27]
private noncomputable def box457 : List (Fin 30) := [3,6,8,12,19,25,27]
private noncomputable def box458 : List (Fin 30) := [4,8,12,14,17,20,24]
private noncomputable def box459 : List (Fin 30) := [2,4,8,16,21,25,27]
private noncomputable def box460 : List (Fin 30) := [1,6,11,14,19,23,29]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(30,box446),(30,box18),(60,box17),(90,box321),(30,box447),(150,box445),(60,box448),(30,box449),(30,box450),(30,box451),(30,box206),(30,box452),(60,box453),(30,box454),(30,box455),(60,box456),(30,box457),(30,box458),(30,box459),(30,box460)] [] 210
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box461 : List (Fin 30) := [1,8,9,18,21,23,25]
private noncomputable def box462 : List (Fin 30) := [1,8,9,14,18,26,28]
private noncomputable def box463 : List (Fin 30) := [2,7,9,17,19,20,27]
private noncomputable def box464 : List (Fin 30) := [7,9,11,13,14,16,27]
private noncomputable def box465 : List (Fin 30) := [0,2,10,17,24,26,29]
private noncomputable def box466 : List (Fin 30) := [0,2,12,16,24,26,29]
private noncomputable def box467 : List (Fin 30) := [0,2,13,17,23,25,29]
private noncomputable def box468 : List (Fin 30) := [2,3,10,13,22,24,28]
private noncomputable def box469 : List (Fin 30) := [0,2,13,20,22,24,29]
private noncomputable def box470 : List (Fin 30) := [6,7,9,13,18,19,24]
private noncomputable def box471 : List (Fin 30) := [5,10,11,12,18,19,22]
private noncomputable def box472 : List (Fin 30) := [5,6,12,16,17,18,24]
private noncomputable def box473 : List (Fin 30) := [5,6,11,12,18,21,24]
private noncomputable def box474 : List (Fin 30) := [5,6,10,11,17,19,28]
private noncomputable def box475 : List (Fin 30) := [4,6,11,13,17,19,26]
private noncomputable def box476 : List (Fin 30) := [1,3,11,15,20,27,28]
private noncomputable def box477 : List (Fin 30) := [1,4,10,15,21,26,27]
private noncomputable def box478 : List (Fin 30) := [1,3,9,15,21,27,28]
private noncomputable def box479 : List (Fin 30) := [1,3,10,19,21,23,28]
private noncomputable def box480 : List (Fin 30) := [3,7,8,10,20,24,27]
private noncomputable def box481 : List (Fin 30) := [2,3,8,16,19,25,28]
private noncomputable def box482 : List (Fin 30) := [3,4,7,14,20,25,27]
private noncomputable def box483 : List (Fin 30) := [4,8,12,14,16,20,22]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(3510,box461),(120,box462),(90,box463),(2790,box464),(2070,box465),(1200,box466),(8460,box467),(1410,box468),(420,box469),(6240,box470),(2820,box471),(990,box472),(4380,box473),(2910,box474),(3540,box475),(1620,box476),(5220,box477),(5910,box206),(5310,box478),(2280,box479),(1350,box480),(4410,box481),(1680,box482),(8670,box483)] [] 18060
private theorem checked69 : leaf69.checkCount tally 6 475020 mask67 pos67 neg50 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq67 checked69
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg50 := SignCertificate.splitExcludes box445 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg50 := SignCertificate.splitExcludes box428 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg50 := SignCertificate.splitExcludes box407 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg50 := SignCertificate.splitExcludes box392 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg50 := SignCertificate.splitExcludes box372 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg50 := SignCertificate.splitExcludes box355 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg50 := SignCertificate.splitExcludes box345 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg50 := SignCertificate.splitExcludes box334 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.splitExcludes box322 (by decide) ok53 ok52
private noncomputable def box484 : List (Fin 30) := [1,2,10,15,18,22,28]
private noncomputable def pos70 := box484 :: pos50
private noncomputable def neg70 := box484 :: neg29
private noncomputable def mask70 := fullMask 1 box484 ||| mask50
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box484 ||| a) eq50
private noncomputable def box485 : List (Fin 30) := [4,7,9,14,17,20,29]
private noncomputable def box486 : List (Fin 30) := [4,5,9,14,20,24,27]
private noncomputable def box487 : List (Fin 30) := [4,6,8,13,19,25,27]
private noncomputable def box488 : List (Fin 30) := [5,6,9,14,20,23,26]
private noncomputable def box489 : List (Fin 30) := [3,6,11,14,20,24,26]
private noncomputable def box490 : List (Fin 30) := [3,6,8,11,20,25,29]
private noncomputable def box491 : List (Fin 30) := [4,6,11,14,20,24,25]
private noncomputable def box492 : List (Fin 30) := [4,8,11,14,20,21,25]
private noncomputable def box493 : List (Fin 30) := [5,8,11,13,17,23,25]
private noncomputable def box494 : List (Fin 30) := [3,7,9,13,19,24,27]
private noncomputable def box495 : List (Fin 30) := [4,9,12,13,17,21,26]
private noncomputable def box496 : List (Fin 30) := [6,9,12,14,17,20,25]
private noncomputable def box497 : List (Fin 30) := [4,6,9,12,19,25,27]
private noncomputable def box498 : List (Fin 30) := [3,6,12,17,19,24,25]
private noncomputable def box499 : List (Fin 30) := [3,6,9,12,17,25,29]
private noncomputable def box500 : List (Fin 30) := [3,6,9,16,19,23,27]
private noncomputable def box501 : List (Fin 30) := [3,5,12,13,17,23,29]
private noncomputable def box502 : List (Fin 30) := [3,6,8,14,17,24,29]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(750,box18),(1680,box484),(150,box485),(930,box206),(30,box486),(30,box487),(90,box488),(240,box489),(120,box490),(660,box491),(330,box492),(330,box493),(600,box494),(420,box495),(60,box496),(60,box497),(30,box498),(60,box499),(210,box500),(300,box501),(120,box502)] [] 1680
private theorem checked71 : leaf71.checkCount tally 6 475020 mask50 pos50 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos50 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq50 checked71
private noncomputable def box503 : List (Fin 30) := [1,7,11,14,16,21,24]
private noncomputable def pos72 := box503 :: pos70
private noncomputable def neg72 := box503 :: neg29
private noncomputable def mask72 := fullMask 1 box503 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box503 ||| a) eq70
private noncomputable def box504 : List (Fin 30) := [2,6,9,13,18,25,29]
private noncomputable def box505 : List (Fin 30) := [2,6,10,16,19,23,28]
private noncomputable def box506 : List (Fin 30) := [4,5,10,15,18,22,28]
private noncomputable def box507 : List (Fin 30) := [4,5,10,14,19,22,28]
private noncomputable def box508 : List (Fin 30) := [2,6,8,12,19,27,29]
private noncomputable def box509 : List (Fin 30) := [2,5,8,18,20,25,28]
private noncomputable def box510 : List (Fin 30) := [3,6,8,15,20,24,27]
private noncomputable def box511 : List (Fin 30) := [3,5,9,13,19,25,28]
private noncomputable def box512 : List (Fin 30) := [2,4,12,15,20,23,29]
private noncomputable def box513 : List (Fin 30) := [3,6,8,12,18,25,29]
private noncomputable def box514 : List (Fin 30) := [4,8,10,13,17,20,28]
private noncomputable def box515 : List (Fin 30) := [4,9,10,15,19,20,26]
private noncomputable def box516 : List (Fin 30) := [4,6,10,15,18,23,26]
private noncomputable def box517 : List (Fin 30) := [4,6,13,18,19,20,26]
private noncomputable def box518 : List (Fin 30) := [3,6,12,15,20,22,26]
private noncomputable def box519 : List (Fin 30) := [3,5,10,13,20,22,29]
private noncomputable def box520 : List (Fin 30) := [2,5,10,14,20,23,29]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(1320,box504),(1770,box505),(60,box506),(60,box507),(1230,box206),(7530,box503),(3600,box17),(2310,box18),(660,box508),(90,box509),(570,box510),(4020,box511),(1500,box512),(750,box513),(1140,box514),(240,box515),(150,box516),(390,box517),(1530,box518),(270,box519),(1410,box520)] [] 7140
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box521 : List (Fin 30) := [1,2,7,9,17,28,29]
private noncomputable def pos74 := box521 :: pos72
private noncomputable def neg74 := box521 :: neg29
private noncomputable def mask74 : Nat := unionDigits% 30 1 1 mask40 [1,6,8,11,14,22,28] [1,4,10,12,17,19,28] [2,6,10,13,15,20,25] [3,5,9,12,15,19,25] [0,9,13,15,17,24,25] [1,2,10,15,18,22,28] [1,7,11,14,16,21,24] [1,2,7,9,17,28,29]
private theorem cached74 : fullMask 1 box521 ||| mask72 = mask74 := by decide +kernel
private theorem eq74 : fullUnion 1 pos74 = mask74 := (congrArg (fun a => fullMask 1 box521 ||| a) eq72).trans cached74
private noncomputable def box522 : List (Fin 30) := [3,5,13,16,19,23,26]
private noncomputable def box523 : List (Fin 30) := [4,8,11,14,16,22,26]
private noncomputable def box524 : List (Fin 30) := [5,6,11,14,19,23,25]
private noncomputable def box525 : List (Fin 30) := [4,6,12,15,19,22,25]
private noncomputable def box526 : List (Fin 30) := [3,5,10,13,20,25,27]
private noncomputable def box527 : List (Fin 30) := [5,8,10,14,20,22,24]
private noncomputable def box528 : List (Fin 30) := [4,6,11,13,21,22,26]
private noncomputable def box529 : List (Fin 30) := [4,10,13,14,18,21,24]
private noncomputable def box530 : List (Fin 30) := [3,5,11,15,21,24,26]
private noncomputable def box531 : List (Fin 30) := [3,6,11,14,20,23,26]
private noncomputable def box532 : List (Fin 30) := [3,5,12,13,19,25,27]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(30,box522),(120,box18),(90,box205),(60,box523),(210,box521),(30,box524),(90,box525),(60,box526),(30,box527),(30,box528),(30,box529),(30,box530),(60,box531),(30,box532)] [] 210
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box533 : List (Fin 30) := [0,1,5,16,22,26,29]
private noncomputable def pos76 := box533 :: pos74
private noncomputable def neg76 := box533 :: neg29
private noncomputable def mask76 := fullMask 1 box533 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box533 ||| a) eq74
private noncomputable def box534 : List (Fin 30) := [4,8,9,13,20,24,25]
private noncomputable def box535 : List (Fin 30) := [3,7,12,16,18,20,27]
private noncomputable def box536 : List (Fin 30) := [2,6,10,15,19,23,28]
private noncomputable def box537 : List (Fin 30) := [3,8,11,14,17,21,27]
private noncomputable def box538 : List (Fin 30) := [4,9,12,13,18,21,25]
private noncomputable def box539 : List (Fin 30) := [4,10,12,14,18,21,24]
private noncomputable def box540 : List (Fin 30) := [5,9,12,14,18,20,24]
private noncomputable def box541 : List (Fin 30) := [2,7,9,15,20,24,27]
private noncomputable def box542 : List (Fin 30) := [3,7,10,12,18,24,27]
private noncomputable def box543 : List (Fin 30) := [3,7,9,13,17,23,28]
private noncomputable def box544 : List (Fin 30) := [4,7,10,13,19,24,25]
private noncomputable def box545 : List (Fin 30) := [4,7,10,14,18,23,25]
private noncomputable def box546 : List (Fin 30) := [4,7,11,13,19,23,25]
private noncomputable def box547 : List (Fin 30) := [3,7,11,14,19,20,28]
private noncomputable def box548 : List (Fin 30) := [2,8,12,13,18,24,27]
private noncomputable def box549 : List (Fin 30) := [4,8,12,15,18,20,25]
private noncomputable def box550 : List (Fin 30) := [6,8,11,15,18,20,24]
private noncomputable def box551 : List (Fin 30) := [6,10,11,13,17,20,25]
private noncomputable def box552 : List (Fin 30) := [2,6,11,14,19,25,27]
private noncomputable def box553 : List (Fin 30) := [2,7,11,12,20,24,28]
private noncomputable def box554 : List (Fin 30) := [2,6,9,13,20,25,28]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(3360,box533),(270,box534),(300,box535),(2070,box536),(2160,box537),(840,box538),(360,box539),(690,box540),(600,box541),(180,box542),(690,box543),(660,box544),(60,box545),(540,box546),(30,box547),(60,box548),(630,box549),(240,box550),(30,box551),(60,box552),(300,box553),(270,box554)] [] 3360
private theorem checked77 : leaf77.checkCount tally 6 475020 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box555 : List (Fin 30) := [3,6,8,10,13,16,29]
private noncomputable def pos78 := box555 :: pos76
private noncomputable def neg78 := box555 :: neg29
private noncomputable def mask78 := fullMask 1 box555 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box555 ||| a) eq76
private noncomputable def box556 : List (Fin 30) := [2,5,12,14,19,24,28]
private noncomputable def box557 : List (Fin 30) := [2,5,11,14,21,23,28]
private noncomputable def box558 : List (Fin 30) := [1,7,14,16,20,23,28]
private noncomputable def box559 : List (Fin 30) := [2,7,11,16,20,23,26]
private noncomputable def box560 : List (Fin 30) := [2,7,12,18,20,23,25]
private noncomputable def box561 : List (Fin 30) := [1,7,12,14,21,25,28]
private noncomputable def box562 : List (Fin 30) := [1,5,13,15,22,25,28]
private noncomputable def box563 : List (Fin 30) := [1,5,12,18,22,25,27]
private noncomputable def box564 : List (Fin 30) := [2,5,11,15,19,25,27]
private noncomputable def box565 : List (Fin 30) := [2,5,9,15,19,25,28]
private noncomputable def box566 : List (Fin 30) := [1,5,15,18,19,25,28]
private noncomputable def box567 : List (Fin 30) := [2,7,11,13,19,23,28]
private noncomputable def box568 : List (Fin 30) := [1,7,15,19,22,23,26]
private noncomputable def box569 : List (Fin 30) := [5,7,11,14,18,21,25]
private noncomputable def box570 : List (Fin 30) := [4,7,12,14,19,23,24]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(600,box205),(840,box17),(1050,box555),(240,box556),(180,box557),(90,box558),(120,box559),(240,box560),(180,box561),(30,box562),(180,box563),(30,box564),(210,box565),(90,box566),(30,box567),(90,box568),(90,box569),(210,box570)] [] 1050
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box571 : List (Fin 30) := [1,3,9,14,19,25,27]
private noncomputable def pos80 := box571 :: pos78
private noncomputable def neg80 := box571 :: neg29
private noncomputable def mask80 := fullMask 1 box571 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box571 ||| a) eq78
private noncomputable def box572 : List (Fin 30) := [2,4,11,14,20,23,29]
private noncomputable def box573 : List (Fin 30) := [4,7,8,13,17,22,28]
private noncomputable def box574 : List (Fin 30) := [4,7,10,11,17,22,28]
private noncomputable def box575 : List (Fin 30) := [2,6,10,12,18,24,29]
private noncomputable def box576 : List (Fin 30) := [5,8,12,13,17,22,24]
private noncomputable def box577 : List (Fin 30) := [5,6,10,13,17,23,26]
private noncomputable def box578 : List (Fin 30) := [2,6,10,16,19,22,28]
private noncomputable def box579 : List (Fin 30) := [2,6,12,17,20,22,26]
private noncomputable def box580 : List (Fin 30) := [4,6,11,12,16,21,29]
private noncomputable def box581 : List (Fin 30) := [2,6,11,16,18,22,28]
private noncomputable def box582 : List (Fin 30) := [4,7,11,12,18,22,26]
private noncomputable def box583 : List (Fin 30) := [2,5,10,16,19,23,28]
private noncomputable def box584 : List (Fin 30) := [4,7,10,13,16,24,26]
private noncomputable def box585 : List (Fin 30) := [4,6,11,16,19,23,24]
private noncomputable def box586 : List (Fin 30) := [6,8,11,15,17,20,24]
private noncomputable def box587 : List (Fin 30) := [2,5,8,15,20,23,29]
private noncomputable def box588 : List (Fin 30) := [2,8,11,13,17,23,28]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(360,box18),(840,box206),(690,box205),(1890,box571),(240,box572),(480,box573),(30,box574),(270,box575),(420,box576),(330,box577),(210,box578),(180,box579),(360,box580),(270,box581),(300,box582),(120,box583),(240,box584),(240,box585),(30,box586),(180,box587),(420,box588)] [] 1890
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box589 : List (Fin 30) := [1,4,10,17,20,24,25]
private noncomputable def pos82 := box589 :: pos80
private noncomputable def neg82 := box589 :: neg29
private noncomputable def mask82 := fullMask 1 box589 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box589 ||| a) eq80
private noncomputable def box590 : List (Fin 30) := [5,9,11,13,15,18,28]
private noncomputable def box591 : List (Fin 30) := [3,7,11,13,15,23,28]
private noncomputable def box592 : List (Fin 30) := [3,9,11,14,15,21,28]
private noncomputable def box593 : List (Fin 30) := [2,6,9,13,18,26,28]
private noncomputable def box594 : List (Fin 30) := [2,5,9,14,19,26,28]
private noncomputable def box595 : List (Fin 30) := [3,6,9,14,16,22,29]
private noncomputable def box596 : List (Fin 30) := [2,8,12,14,18,23,26]
private noncomputable def box597 : List (Fin 30) := [2,6,12,15,19,22,27]
private noncomputable def box598 : List (Fin 30) := [2,8,12,13,19,22,27]
private noncomputable def box599 : List (Fin 30) := [2,8,11,14,19,23,26]
private noncomputable def box600 : List (Fin 30) := [3,8,9,14,19,22,26]
private noncomputable def box601 : List (Fin 30) := [3,7,11,13,18,21,27]
private noncomputable def box602 : List (Fin 30) := [2,5,10,13,19,23,29]
private noncomputable def box603 : List (Fin 30) := [3,6,11,14,19,21,27]
private noncomputable def box604 : List (Fin 30) := [3,7,9,13,19,21,28]
private noncomputable def box605 : List (Fin 30) := [2,6,8,15,18,23,29]
private noncomputable def box606 : List (Fin 30) := [5,7,9,13,15,21,28]
private noncomputable def box607 : List (Fin 30) := [3,7,9,12,18,22,28]
private noncomputable def box608 : List (Fin 30) := [5,8,11,12,14,22,27]
private noncomputable def box609 : List (Fin 30) := [3,6,11,14,16,22,28]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(240,box590),(2730,box589),(60,box591),(90,box592),(1320,box18),(1410,box206),(510,box593),(30,box594),(720,box595),(180,box596),(510,box597),(330,box598),(510,box599),(90,box600),(210,box601),(510,box602),(150,box603),(540,box604),(90,box605),(60,box130),(330,box606),(180,box607),(210,box608),(690,box609)] [] 2730
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box610 : List (Fin 30) := [6,7,10,12,15,19,21]
private noncomputable def pos84 := box610 :: pos82
private noncomputable def neg84 := box610 :: neg29
private noncomputable def mask84 := fullMask 1 box610 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box610 ||| a) eq82
private noncomputable def box611 : List (Fin 30) := [1,3,11,18,22,25,29]
private noncomputable def box612 : List (Fin 30) := [2,5,9,14,17,24,29]
private noncomputable def box613 : List (Fin 30) := [2,5,8,14,20,25,28]
private noncomputable def box614 : List (Fin 30) := [1,4,14,16,20,24,29]
private noncomputable def box615 : List (Fin 30) := [1,3,13,17,23,24,29]
private noncomputable def box616 : List (Fin 30) := [1,3,14,18,23,25,28]
private noncomputable def box617 : List (Fin 30) := [2,8,11,13,16,23,28]
private noncomputable def box618 : List (Fin 30) := [3,5,11,13,20,24,26]
private noncomputable def box619 : List (Fin 30) := [2,4,9,16,18,24,29]
private noncomputable def box620 : List (Fin 30) := [1,5,11,16,20,24,29]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(210,box610),(60,box611),(60,box18),(150,box17),(30,box612),(90,box613),(30,box614),(30,box615),(60,box616),(60,box617),(60,box618),(30,box619),(30,box620)] [] 210
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box621 : List (Fin 30) := [2,9,11,13,21,22,25]
private noncomputable def box622 : List (Fin 30) := [2,7,8,13,17,24,28]
private noncomputable def box623 : List (Fin 30) := [2,7,8,11,17,24,29]
private noncomputable def box624 : List (Fin 30) := [3,5,9,12,16,24,28]
private noncomputable def box625 : List (Fin 30) := [3,5,7,14,19,22,28]
private noncomputable def box626 : List (Fin 30) := [4,7,10,15,17,21,24]
private noncomputable def box627 : List (Fin 30) := [4,7,10,12,19,21,25]
private noncomputable def box628 : List (Fin 30) := [4,6,10,14,18,21,25]
private noncomputable def box629 : List (Fin 30) := [4,6,7,14,19,21,27]
private noncomputable def box630 : List (Fin 30) := [4,7,9,14,20,21,24]
private noncomputable def box631 : List (Fin 30) := [2,4,10,13,20,24,28]
private noncomputable def box632 : List (Fin 30) := [1,5,9,15,19,25,29]
private noncomputable def box633 : List (Fin 30) := [1,6,9,15,19,24,29]
private noncomputable def box634 : List (Fin 30) := [3,6,9,14,17,23,26]
private noncomputable def box635 : List (Fin 30) := [3,6,10,15,17,21,26]
private noncomputable def box636 : List (Fin 30) := [3,6,9,15,17,22,26]
private noncomputable def box637 : List (Fin 30) := [2,6,11,14,20,22,26]
private noncomputable def box638 : List (Fin 30) := [1,4,11,13,21,25,29]
private noncomputable def box639 : List (Fin 30) := [3,6,11,14,17,23,25]
private noncomputable def box640 : List (Fin 30) := [3,10,11,13,18,20,25]
private noncomputable def box641 : List (Fin 30) := [1,7,11,13,21,24,28]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(240,box621),(450,box622),(1050,box623),(9210,box18),(360,box624),(3870,box625),(2280,box626),(120,box627),(150,box628),(690,box206),(210,box629),(300,box630),(810,box17),(4290,box631),(5790,box632),(630,box633),(1470,box634),(2430,box635),(1110,box636),(4680,box637),(2550,box638),(30,box639),(1440,box640),(1740,box641)] [] 10710
private theorem checked86 : leaf86.checkCount tally 6 475020 mask84 pos84 neg29 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq84 checked86
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg29 := SignCertificate.splitExcludes box610 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg29 := SignCertificate.splitExcludes box589 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg29 := SignCertificate.splitExcludes box571 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg29 := SignCertificate.splitExcludes box555 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg29 := SignCertificate.splitExcludes box533 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg29 := SignCertificate.splitExcludes box521 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg29 := SignCertificate.splitExcludes box503 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos50 neg29 := SignCertificate.splitExcludes box484 (by decide) ok72 ok71
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg29 := SignCertificate.splitExcludes box321 (by decide) ok70 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg29 := SignCertificate.splitExcludes box311 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg29 := SignCertificate.splitExcludes box305 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg29 := SignCertificate.splitExcludes box291 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg29 := SignCertificate.splitExcludes box277 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg29 := SignCertificate.splitExcludes box263 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg29 := SignCertificate.splitExcludes box252 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg29 := SignCertificate.splitExcludes box244 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg29 := SignCertificate.splitExcludes box229 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg29 := SignCertificate.splitExcludes box216 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos26 neg29 := SignCertificate.splitExcludes box207 (by decide) ok32 ok31
private noncomputable def box642 : List (Fin 30) := [2,3,6,9,16,19,29]
private noncomputable def pos87 := box642 :: pos29
private noncomputable def neg87 := box642 :: neg28
private noncomputable def mask87 := fullMask 1 box642 ||| mask29
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box642 ||| a) eq29
private noncomputable def box643 : List (Fin 30) := [4,7,12,14,15,23,28]
private noncomputable def box644 : List (Fin 30) := [5,6,11,14,15,25,28]
private noncomputable def box645 : List (Fin 30) := [5,8,11,13,15,22,28]
private noncomputable def box646 : List (Fin 30) := [5,7,8,14,20,23,27]
private noncomputable def box647 : List (Fin 30) := [5,7,12,13,20,24,25]
private noncomputable def box648 : List (Fin 30) := [5,8,10,14,19,23,25]
private noncomputable def box649 : List (Fin 30) := [1,8,12,14,22,26,28]
private noncomputable def box650 : List (Fin 30) := [1,8,13,14,21,26,28]
private noncomputable def box651 : List (Fin 30) := [1,7,13,14,23,26,28]
private noncomputable def box652 : List (Fin 30) := [4,8,12,14,19,22,25]
private noncomputable def box653 : List (Fin 30) := [1,10,11,14,23,25,28]
private noncomputable def box654 : List (Fin 30) := [1,7,13,15,22,25,28]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(1110,box642),(750,box17),(570,box205),(150,box643),(150,box644),(180,box645),(30,box646),(480,box647),(270,box648),(30,box649),(150,box650),(180,box651),(360,box18),(30,box652),(60,box653),(60,box654)] [(60,box206)] 1050
private theorem checked88 : leaf88.checkCount tally 6 475020 mask29 pos29 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos29 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq29 checked88
private noncomputable def box655 : List (Fin 30) := [3,7,11,13,14,16,21]
private noncomputable def pos89 := box655 :: pos87
private noncomputable def neg89 := box655 :: neg28
private noncomputable def mask89 := fullMask 1 box655 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box655 ||| a) eq87
private noncomputable def box656 : List (Fin 30) := [1,5,11,19,22,24,29]
private noncomputable def box657 : List (Fin 30) := [1,6,10,18,20,25,29]
private noncomputable def box658 : List (Fin 30) := [2,5,10,15,23,24,28]
private noncomputable def box659 : List (Fin 30) := [2,5,8,18,23,25,28]
private noncomputable def box660 : List (Fin 30) := [2,6,11,12,19,25,29]
private noncomputable def box661 : List (Fin 30) := [2,6,8,19,20,25,28]
private noncomputable def box662 : List (Fin 30) := [2,6,8,16,20,24,29]
private noncomputable def leaf90 : SignCertificate.Tree 30 := .leaf [(210,box17),(270,box655),(30,box656),(120,box657),(90,box658),(30,box659),(60,box18),(30,box660),(30,box661),(30,box662)] [] 210
private theorem checked90 : leaf90.checkCount tally 6 475020 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 29 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box663 : List (Fin 30) := [3,5,6,8,13,23,27]
private noncomputable def pos91 := box663 :: pos89
private noncomputable def neg91 := box663 :: neg28
private noncomputable def mask91 := fullMask 1 box663 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box663 ||| a) eq89
private noncomputable def box664 : List (Fin 30) := [2,7,11,15,17,25,28]
private noncomputable def box665 : List (Fin 30) := [1,10,12,16,19,22,29]
private noncomputable def box666 : List (Fin 30) := [2,11,14,16,18,22,26]
private noncomputable def box667 : List (Fin 30) := [2,4,12,16,18,26,29]
private noncomputable def box668 : List (Fin 30) := [2,9,12,14,20,24,26]
private noncomputable def box669 : List (Fin 30) := [2,10,12,14,17,21,29]
private noncomputable def box670 : List (Fin 30) := [1,7,11,15,19,25,29]
private noncomputable def box671 : List (Fin 30) := [1,7,12,16,18,25,29]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(30,box664),(120,box17),(270,box663),(180,box205),(30,box665),(60,box666),(30,box667),(30,box668),(60,box669),(60,box670),(60,box671)] [(30,box206)] 210
private theorem checked92 : leaf92.checkCount tally 6 475020 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box672 : List (Fin 30) := [1,8,11,13,15,19,24]
private noncomputable def pos93 := box672 :: pos91
private noncomputable def neg93 := box672 :: neg28
private noncomputable def mask93 := fullMask 1 box672 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box672 ||| a) eq91
private noncomputable def box673 : List (Fin 30) := [2,7,10,14,20,23,28]
private noncomputable def box674 : List (Fin 30) := [4,6,7,15,20,23,29]
private noncomputable def box675 : List (Fin 30) := [3,6,7,17,21,25,28]
private noncomputable def box676 : List (Fin 30) := [3,6,11,14,18,21,29]
private noncomputable def box677 : List (Fin 30) := [3,5,10,13,19,23,29]
private noncomputable def box678 : List (Fin 30) := [3,7,10,13,18,21,29]
private noncomputable def box679 : List (Fin 30) := [2,5,9,16,21,23,29]
private noncomputable def box680 : List (Fin 30) := [2,5,12,16,20,23,28]
private noncomputable def box681 : List (Fin 30) := [3,5,7,16,22,24,29]
private noncomputable def box682 : List (Fin 30) := [2,6,11,14,18,23,29]
private noncomputable def box683 : List (Fin 30) := [5,6,7,12,18,28,29]
private noncomputable def box684 : List (Fin 30) := [5,6,10,14,18,21,28]
private noncomputable def box685 : List (Fin 30) := [5,6,10,12,19,21,29]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(30,box673),(420,box17),(570,box672),(30,box674),(210,box675),(30,box676),(60,box677),(60,box678),(60,box679),(120,box680),(60,box681),(60,box682),(30,box683),(30,box684),(30,box685)] [] 420
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box686 : List (Fin 30) := [2,5,7,12,14,20,29]
private noncomputable def pos95 := box686 :: pos93
private noncomputable def neg95 := box686 :: neg28
private noncomputable def mask95 : Nat := unionDigits% 30 1 1 seedMask [0,3,7,12,24,26,28] [2,5,10,12,16,20,24] [0,5,7,15,21,26,29] [2,3,6,9,16,19,29] [3,7,11,13,14,16,21] [3,5,6,8,13,23,27] [1,8,11,13,15,19,24] [2,5,7,12,14,20,29]
private theorem cached95 : fullMask 1 box686 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box686 ||| a) eq93).trans cached95
private noncomputable def box687 : List (Fin 30) := [1,8,10,16,19,24,29]
private noncomputable def box688 : List (Fin 30) := [1,6,11,16,22,25,28]
private noncomputable def box689 : List (Fin 30) := [3,6,11,15,19,24,26]
private noncomputable def box690 : List (Fin 30) := [1,7,10,17,21,25,28]
private noncomputable def box691 : List (Fin 30) := [1,8,9,19,21,25,28]
private noncomputable def box692 : List (Fin 30) := [4,8,10,13,18,23,26]
private noncomputable def box693 : List (Fin 30) := [4,8,10,15,19,22,25]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(180,box17),(300,box686),(90,box18),(90,box205),(30,box687),(90,box688),(120,box689),(30,box690),(30,box691),(30,box692),(30,box693)] [(120,box206)] 210
private theorem checked96 : leaf96.checkCount tally 6 475020 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box694 : List (Fin 30) := [1,5,8,12,17,20,28]
private noncomputable def pos97 := box694 :: pos95
private noncomputable def neg97 := box694 :: neg28
private noncomputable def mask97 := fullMask 1 box694 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box694 ||| a) eq95
private noncomputable def box695 : List (Fin 30) := [2,6,12,14,16,25,29]
private noncomputable def box696 : List (Fin 30) := [2,6,11,15,19,24,27]
private noncomputable def box697 : List (Fin 30) := [2,6,11,15,16,25,29]
private noncomputable def box698 : List (Fin 30) := [4,10,12,14,16,24,25]
private noncomputable def box699 : List (Fin 30) := [3,10,11,14,20,22,25]
private noncomputable def box700 : List (Fin 30) := [2,10,11,15,23,24,25]
private noncomputable def box701 : List (Fin 30) := [3,7,10,14,16,22,29]
private noncomputable def box702 : List (Fin 30) := [3,6,12,13,16,23,29]
private noncomputable def box703 : List (Fin 30) := [4,7,12,15,16,23,26]
private noncomputable def box704 : List (Fin 30) := [4,7,11,13,16,23,27]
private noncomputable def box705 : List (Fin 30) := [2,4,10,14,23,24,29]
private noncomputable def box706 : List (Fin 30) := [4,7,9,14,22,24,25]
private noncomputable def box707 : List (Fin 30) := [3,7,11,16,19,23,25]
private noncomputable def box708 : List (Fin 30) := [4,7,10,15,19,23,25]
private noncomputable def box709 : List (Fin 30) := [3,7,10,14,18,25,26]
private noncomputable def box710 : List (Fin 30) := [3,6,13,15,21,23,25]
private noncomputable def box711 : List (Fin 30) := [3,7,11,14,19,23,26]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(690,box695),(1020,box696),(420,box697),(2490,box17),(4620,box694),(210,box698),(1290,box205),(60,box699),(600,box700),(900,box701),(720,box702),(30,box703),(270,box704),(210,box705),(450,box706),(540,box707),(120,box708),(390,box709),(300,box710),(870,box711)] [] 3780
private theorem checked98 : leaf98.checkCount tally 6 475020 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box712 : List (Fin 30) := [1,5,8,15,19,22,24]
private noncomputable def pos99 := box712 :: pos97
private noncomputable def neg99 := box712 :: neg28
private noncomputable def mask99 := fullMask 1 box712 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box712 ||| a) eq97
private noncomputable def box713 : List (Fin 30) := [2,6,11,16,19,21,29]
private noncomputable def box714 : List (Fin 30) := [2,6,11,14,18,24,28]
private noncomputable def box715 : List (Fin 30) := [3,5,10,16,20,25,26]
private noncomputable def box716 : List (Fin 30) := [3,6,12,13,18,21,29]
private noncomputable def box717 : List (Fin 30) := [2,7,10,14,16,25,29]
private noncomputable def box718 : List (Fin 30) := [2,7,10,12,17,26,29]
private noncomputable def box719 : List (Fin 30) := [4,7,10,13,17,21,28]
private noncomputable def box720 : List (Fin 30) := [3,7,10,14,19,21,28]
private noncomputable def box721 : List (Fin 30) := [3,6,11,13,20,25,26]
private noncomputable def box722 : List (Fin 30) := [2,4,11,13,20,26,29]
private noncomputable def box723 : List (Fin 30) := [3,6,12,14,17,21,29]
private noncomputable def box724 : List (Fin 30) := [3,7,11,16,20,21,26]
private noncomputable def box725 : List (Fin 30) := [3,7,11,13,19,21,28]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(30,box713),(270,box714),(360,box17),(30,box715),(870,box712),(90,box499),(90,box716),(480,box18),(210,box717),(30,box718),(240,box719),(210,box720),(150,box721),(240,box722),(30,box695),(120,box723),(30,box724),(120,box725)] [] 840
private theorem checked100 : leaf100.checkCount tally 6 475020 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box726 : List (Fin 30) := [3,6,7,10,13,22,26]
private noncomputable def pos101 := box726 :: pos99
private noncomputable def neg101 := box726 :: neg28
private noncomputable def mask101 := fullMask 1 box726 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box726 ||| a) eq99
private noncomputable def box727 : List (Fin 30) := [1,5,14,17,20,25,28]
private noncomputable def box728 : List (Fin 30) := [2,9,13,15,17,21,28]
private noncomputable def box729 : List (Fin 30) := [2,4,11,15,18,25,29]
private noncomputable def box730 : List (Fin 30) := [2,4,11,14,19,25,29]
private noncomputable def box731 : List (Fin 30) := [1,5,12,17,19,25,29]
private noncomputable def box732 : List (Fin 30) := [2,9,12,16,17,21,28]
private noncomputable def box733 : List (Fin 30) := [1,9,14,16,17,25,28]
private noncomputable def box734 : List (Fin 30) := [2,4,14,16,19,24,28]
private noncomputable def box735 : List (Fin 30) := [1,5,9,16,20,28,29]
private noncomputable def box736 : List (Fin 30) := [2,5,8,15,20,25,29]
private noncomputable def box737 : List (Fin 30) := [1,5,9,19,21,25,29]
private noncomputable def box738 : List (Fin 30) := [2,5,9,16,20,23,29]
private noncomputable def box739 : List (Fin 30) := [1,5,11,15,21,25,29]
private noncomputable def box740 : List (Fin 30) := [1,9,11,15,20,24,28]
private noncomputable def box741 : List (Fin 30) := [2,4,12,15,20,25,28]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(540,box17),(4320,box726),(330,box727),(810,box728),(1530,box205),(240,box729),(90,box730),(1530,box731),(120,box732),(30,box733),(1140,box734),(1590,box18),(30,box735),(120,box736),(870,box737),(450,box738),(30,box739),(510,box740),(390,box741)] [(270,box6)] 3360
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box742 : List (Fin 30) := [1,4,6,10,22,25,26]
private noncomputable def pos103 := box742 :: pos101
private noncomputable def neg103 := box742 :: neg28
private noncomputable def mask103 := fullMask 1 box742 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box742 ||| a) eq101
private noncomputable def box743 : List (Fin 30) := [2,6,9,14,19,23,29]
private noncomputable def box744 : List (Fin 30) := [3,5,9,18,20,21,29]
private noncomputable def box745 : List (Fin 30) := [4,5,11,15,19,21,28]
private noncomputable def box746 : List (Fin 30) := [3,7,11,14,16,24,27]
private noncomputable def box747 : List (Fin 30) := [3,7,13,15,17,20,28]
private noncomputable def box748 : List (Fin 30) := [2,5,11,13,19,24,29]
private noncomputable def box749 : List (Fin 30) := [3,7,9,14,18,21,29]
private noncomputable def box750 : List (Fin 30) := [3,8,9,14,17,21,29]
private noncomputable def box751 : List (Fin 30) := [5,7,9,12,18,21,28]
private noncomputable def box752 : List (Fin 30) := [5,9,12,14,19,20,24]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(60,box743),(30,box744),(30,box745),(60,box746),(330,box18),(90,box205),(450,box742),(210,box747),(120,box728),(210,box748),(30,box749),(90,box750),(30,box751),(60,box752)] [] 420
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box753 : List (Fin 30) := [2,4,9,14,19,21,24]
private noncomputable def pos105 := box753 :: pos103
private noncomputable def neg105 := box753 :: neg28
private noncomputable def mask105 := fullMask 1 box753 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box753 ||| a) eq103
private noncomputable def box754 : List (Fin 30) := [5,6,8,11,16,26,29]
private noncomputable def box755 : List (Fin 30) := [1,7,11,13,19,26,29]
private noncomputable def box756 : List (Fin 30) := [3,6,10,12,17,25,28]
private noncomputable def box757 : List (Fin 30) := [6,7,8,13,17,22,28]
private noncomputable def box758 : List (Fin 30) := [3,6,11,13,17,23,28]
private noncomputable def box759 : List (Fin 30) := [1,7,11,14,18,26,29]
private noncomputable def box760 : List (Fin 30) := [1,6,11,15,22,25,28]
private noncomputable def box761 : List (Fin 30) := [1,6,11,15,17,28,29]
private noncomputable def box762 : List (Fin 30) := [1,7,13,16,18,23,29]
private noncomputable def box763 : List (Fin 30) := [1,7,13,14,20,25,28]
private noncomputable def box764 : List (Fin 30) := [3,5,7,13,20,26,29]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(300,box753),(60,box17),(150,box18),(30,box754),(60,box755),(60,box756),(30,box757),(30,box758),(30,box759),(30,box760),(30,box761),(30,box762),(30,box763),(30,box764)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box765 : List (Fin 30) := [3,5,7,11,19,21,25]
private noncomputable def pos107 := box765 :: pos105
private noncomputable def neg107 := box765 :: neg28
private noncomputable def mask107 := fullMask 1 box765 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box765 ||| a) eq105
private noncomputable def box766 : List (Fin 30) := [2,4,12,15,18,24,29]
private noncomputable def box767 : List (Fin 30) := [2,8,10,14,16,25,28]
private noncomputable def box768 : List (Fin 30) := [2,8,10,14,19,22,28]
private noncomputable def box769 : List (Fin 30) := [2,6,13,14,17,22,29]
private noncomputable def box770 : List (Fin 30) := [1,9,12,15,17,23,29]
private noncomputable def box771 : List (Fin 30) := [2,6,9,12,20,24,29]
private noncomputable def box772 : List (Fin 30) := [1,10,14,16,19,24,26]
private noncomputable def box773 : List (Fin 30) := [2,9,10,15,16,24,28]
private noncomputable def box774 : List (Fin 30) := [1,5,13,15,20,24,29]
private noncomputable def box775 : List (Fin 30) := [1,6,13,15,18,24,29]
private noncomputable def box776 : List (Fin 30) := [1,10,13,14,19,23,28]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(60,box766),(240,box17),(210,box18),(90,box767),(60,box768),(510,box765),(90,box769),(60,box770),(30,box771),(30,box772),(90,box773),(30,box439),(60,box774),(150,box775),(120,box776)] [(30,box206)] 420
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box777 : List (Fin 30) := [1,3,8,12,19,24,29]
private noncomputable def pos109 := box777 :: pos107
private noncomputable def neg109 := box777 :: neg28
private noncomputable def mask109 := fullMask 1 box777 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box777 ||| a) eq107
private noncomputable def box778 : List (Fin 30) := [2,5,9,16,21,25,27]
private noncomputable def box779 : List (Fin 30) := [5,7,11,15,18,20,25]
private noncomputable def box780 : List (Fin 30) := [4,6,12,15,20,21,25]
private noncomputable def box781 : List (Fin 30) := [2,7,10,15,17,23,28]
private noncomputable def box782 : List (Fin 30) := [2,6,11,14,18,23,28]
private noncomputable def box783 : List (Fin 30) := [2,7,11,16,18,21,28]
private noncomputable def box784 : List (Fin 30) := [4,7,10,13,17,21,27]
private noncomputable def box785 : List (Fin 30) := [4,6,12,13,16,21,28]
private noncomputable def box786 : List (Fin 30) := [5,7,10,13,16,22,26]
private noncomputable def box787 : List (Fin 30) := [2,7,12,13,16,25,28]
private noncomputable def box788 : List (Fin 30) := [4,7,11,13,16,21,27]
private noncomputable def box789 : List (Fin 30) := [5,9,11,14,16,20,25]
private noncomputable def box790 : List (Fin 30) := [5,9,11,14,20,21,23]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(60,box778),(840,box777),(540,box17),(120,box18),(180,box205),(90,box779),(330,box780),(240,box781),(450,box782),(60,box783),(60,box784),(60,box785),(300,box786),(30,box787),(60,box788),(150,box789),(30,box790)] [] 840
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box791 : List (Fin 30) := [1,2,11,17,19,22,28]
private noncomputable def pos111 := box791 :: pos109
private noncomputable def neg111 := box791 :: neg28
private noncomputable def mask111 : Nat := unionDigits% 30 1 1 mask95 [1,5,8,12,17,20,28] [1,5,8,15,19,22,24] [3,6,7,10,13,22,26] [1,4,6,10,22,25,26] [2,4,9,14,19,21,24] [3,5,7,11,19,21,25] [1,3,8,12,19,24,29] [1,2,11,17,19,22,28]
private theorem cached111 : fullMask 1 box791 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box791 ||| a) eq109).trans cached111
private noncomputable def box792 : List (Fin 30) := [4,7,8,13,18,25,26]
private noncomputable def box793 : List (Fin 30) := [5,7,8,15,19,21,26]
private noncomputable def box794 : List (Fin 30) := [3,6,12,14,19,24,25]
private noncomputable def box795 : List (Fin 30) := [3,5,7,12,23,25,29]
private noncomputable def box796 : List (Fin 30) := [3,5,10,12,16,25,29]
private noncomputable def box797 : List (Fin 30) := [4,8,11,13,15,20,27]
private noncomputable def box798 : List (Fin 30) := [4,7,12,14,15,20,27]
private noncomputable def box799 : List (Fin 30) := [3,6,9,13,15,24,29]
private noncomputable def box800 : List (Fin 30) := [5,7,10,13,14,20,29]
private noncomputable def box801 : List (Fin 30) := [4,7,10,14,16,21,26]
private noncomputable def box802 : List (Fin 30) := [5,7,12,13,15,24,25]
private noncomputable def box803 : List (Fin 30) := [3,5,8,13,20,25,28]
private noncomputable def box804 : List (Fin 30) := [1,5,9,15,22,25,29]
private noncomputable def box805 : List (Fin 30) := [1,5,8,20,21,25,29]
private noncomputable def box806 : List (Fin 30) := [3,5,8,15,21,24,27]
private noncomputable def box807 : List (Fin 30) := [5,7,8,14,19,24,25]
private noncomputable def box808 : List (Fin 30) := [5,8,9,14,17,21,25]
private noncomputable def box809 : List (Fin 30) := [4,5,8,12,17,25,29]
private noncomputable def box810 : List (Fin 30) := [4,6,8,11,15,26,29]
private noncomputable def box811 : List (Fin 30) := [2,5,8,14,21,24,29]
private noncomputable def box812 : List (Fin 30) := [5,6,10,14,20,21,25]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(5070,box792),(2010,box793),(3210,box205),(10050,box17),(14880,box18),(2970,box794),(27690,box791),(3330,box795),(2580,box796),(120,box797),(900,box798),(16560,box799),(3390,box800),(10680,box801),(2490,box802),(510,box803),(330,box804),(120,box805),(2190,box806),(270,box807),(1200,box808),(990,box809),(330,box810),(450,box811),(8280,box812)] [] 28140
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box813 : List (Fin 30) := [1,5,7,15,19,24,29]
private noncomputable def pos113 := box813 :: pos111
private noncomputable def neg113 := box813 :: neg28
private noncomputable def mask113 := fullMask 1 box813 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box813 ||| a) eq111
private noncomputable def box814 : List (Fin 30) := [3,6,11,14,17,23,26]
private noncomputable def box815 : List (Fin 30) := [2,6,9,13,20,23,28]
private noncomputable def box816 : List (Fin 30) := [2,6,10,13,21,22,28]
private noncomputable def box817 : List (Fin 30) := [2,11,12,14,20,21,25]
private noncomputable def box818 : List (Fin 30) := [4,10,12,14,16,21,23]
private noncomputable def box819 : List (Fin 30) := [2,10,13,14,19,21,25]
private noncomputable def box820 : List (Fin 30) := [3,8,10,12,16,21,28]
private noncomputable def box821 : List (Fin 30) := [4,8,11,14,16,20,25]
private noncomputable def box822 : List (Fin 30) := [3,6,11,15,18,21,26]
private noncomputable def box823 : List (Fin 30) := [2,6,11,13,18,23,28]
private noncomputable def box824 : List (Fin 30) := [4,8,10,13,18,20,25]
private noncomputable def box825 : List (Fin 30) := [3,9,11,14,18,20,25]
private noncomputable def box826 : List (Fin 30) := [2,7,12,16,20,22,25]
private noncomputable def box827 : List (Fin 30) := [2,6,13,16,21,22,25]
private noncomputable def box828 : List (Fin 30) := [2,6,10,13,17,25,28]
private noncomputable def box829 : List (Fin 30) := [2,4,12,13,20,25,28]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(240,box18),(630,box813),(210,box814),(60,box815),(180,box816),(390,box17),(60,box817),(30,box818),(90,box819),(210,box820),(60,box821),(30,box822),(90,box823),(90,box824),(180,box825),(30,box826),(30,box827),(30,box828),(60,box829)] [] 630
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box830 : List (Fin 30) := [1,5,13,15,18,24,28]
private noncomputable def pos115 := box830 :: pos113
private noncomputable def neg115 := box830 :: neg28
private noncomputable def mask115 := fullMask 1 box830 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box830 ||| a) eq113
private noncomputable def box831 : List (Fin 30) := [2,5,10,15,19,21,29]
private noncomputable def box832 : List (Fin 30) := [3,7,12,15,16,21,25]
private noncomputable def box833 : List (Fin 30) := [3,7,11,14,19,20,25]
private noncomputable def box834 : List (Fin 30) := [5,7,11,14,16,19,24]
private noncomputable def box835 : List (Fin 30) := [1,3,11,16,22,25,29]
private noncomputable def box836 : List (Fin 30) := [2,6,9,12,20,23,28]
private noncomputable def box837 : List (Fin 30) := [2,7,8,12,19,23,29]
private noncomputable def box838 : List (Fin 30) := [3,8,10,14,17,21,25]
private noncomputable def box839 : List (Fin 30) := [1,6,11,14,21,24,28]
private noncomputable def box840 : List (Fin 30) := [2,6,8,13,20,24,28]
private noncomputable def box841 : List (Fin 30) := [4,8,10,14,16,20,24]
private noncomputable def box842 : List (Fin 30) := [2,7,10,13,16,21,29]
private noncomputable def box843 : List (Fin 30) := [1,6,10,14,21,23,29]
private noncomputable def box844 : List (Fin 30) := [5,7,11,12,15,21,25]
private noncomputable def box845 : List (Fin 30) := [2,7,11,17,19,21,25]
private noncomputable def box846 : List (Fin 30) := [4,6,10,13,18,21,25]
private noncomputable def box847 : List (Fin 30) := [1,5,10,16,21,25,28]
private noncomputable def box848 : List (Fin 30) := [4,8,11,12,16,20,25]
private noncomputable def box849 : List (Fin 30) := [2,6,11,14,19,23,26]
private noncomputable def box850 : List (Fin 30) := [3,6,8,13,16,22,29]
private noncomputable def box851 : List (Fin 30) := [2,5,10,12,18,24,29]
private noncomputable def box852 : List (Fin 30) := [3,8,10,13,18,21,25]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(630,box17),(120,box831),(30,box832),(360,box833),(480,box830),(90,box834),(210,box18),(120,box835),(210,box836),(180,box837),(30,box838),(30,box839),(90,box840),(90,box841),(90,box842),(180,box843),(60,box844),(30,box845),(30,box846),(30,box847),(90,box848),(60,box849),(90,box850),(60,box851),(150,box635),(60,box852)] [] 840
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box853 : List (Fin 30) := [1,5,15,16,20,23,26]
private noncomputable def box854 : List (Fin 30) := [1,5,14,16,21,24,25]
private noncomputable def box855 : List (Fin 30) := [1,5,14,16,18,22,29]
private noncomputable def box856 : List (Fin 30) := [2,4,14,15,17,23,26]
private noncomputable def box857 : List (Fin 30) := [6,9,11,13,14,17,21]
private noncomputable def box858 : List (Fin 30) := [7,9,11,12,13,20,21]
private noncomputable def box859 : List (Fin 30) := [8,9,11,12,13,19,21]
private noncomputable def box860 : List (Fin 30) := [0,7,9,13,23,27,28]
private noncomputable def box861 : List (Fin 30) := [0,7,9,15,22,24,29]
private noncomputable def box862 : List (Fin 30) := [2,3,6,16,18,27,28]
private noncomputable def box863 : List (Fin 30) := [2,3,7,10,17,28,29]
private noncomputable def box864 : List (Fin 30) := [2,3,7,14,20,25,28]
private noncomputable def box865 : List (Fin 30) := [2,3,5,12,24,27,28]
private noncomputable def box866 : List (Fin 30) := [4,5,8,10,16,24,26]
private noncomputable def box867 : List (Fin 30) := [4,8,9,12,15,18,23]
private noncomputable def box868 : List (Fin 30) := [4,6,10,12,15,19,24]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(6120,box853),(1620,box854),(1710,box855),(1020,box856),(1230,box857),(2190,box858),(3150,box859),(3180,box860),(6270,box861),(4170,box862),(270,box863),(5340,box864),(630,box865),(840,box866),(2940,box17),(600,box867),(5520,box868)] [] 10920
private theorem checked117 : leaf117.checkCount tally 6 475020 mask115 pos115 neg28 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq115 checked117
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg28 := SignCertificate.splitExcludes box830 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg28 := SignCertificate.splitExcludes box813 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg28 := SignCertificate.splitExcludes box791 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg28 := SignCertificate.splitExcludes box777 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg28 := SignCertificate.splitExcludes box765 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg28 := SignCertificate.splitExcludes box753 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg28 := SignCertificate.splitExcludes box742 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg28 := SignCertificate.splitExcludes box726 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos97 neg28 := SignCertificate.splitExcludes box712 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg28 := SignCertificate.splitExcludes box694 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg28 := SignCertificate.splitExcludes box686 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg28 := SignCertificate.splitExcludes box672 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos89 neg28 := SignCertificate.splitExcludes box663 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg28 := SignCertificate.splitExcludes box655 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 29 6 pos29 neg28 := SignCertificate.splitExcludes box642 (by decide) ok89 ok88
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.splitExcludes box206 (by decide) ok87 ok30
private noncomputable def box869 : List (Fin 30) := [1,3,9,12,15,19,29]
private noncomputable def pos118 := box869 :: pos28
private noncomputable def neg118 := box869 :: seedNeg
private noncomputable def mask118 := fullMask 1 box869 ||| mask28
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box869 ||| a) eq28
private noncomputable def box870 : List (Fin 30) := [5,6,8,13,19,24,28]
private noncomputable def box871 : List (Fin 30) := [5,7,13,14,18,23,25]
private noncomputable def box872 : List (Fin 30) := [5,7,11,17,20,21,25]
private noncomputable def box873 : List (Fin 30) := [2,6,8,17,21,25,28]
private noncomputable def box874 : List (Fin 30) := [2,5,10,16,21,24,28]
private noncomputable def box875 : List (Fin 30) := [2,7,8,17,21,24,28]
private noncomputable def box876 : List (Fin 30) := [2,6,11,20,22,24,26]
private noncomputable def box877 : List (Fin 30) := [4,6,11,14,20,23,26]
private noncomputable def box878 : List (Fin 30) := [2,6,11,13,20,25,28]
private noncomputable def box879 : List (Fin 30) := [5,7,10,16,20,22,25]
private noncomputable def box880 : List (Fin 30) := [2,6,11,18,20,22,28]
private noncomputable def box881 : List (Fin 30) := [5,6,11,14,21,22,26]
private noncomputable def box882 : List (Fin 30) := [2,6,10,14,21,24,28]
private noncomputable def box883 : List (Fin 30) := [4,8,13,14,19,22,25]
private noncomputable def box884 : List (Fin 30) := [4,6,11,16,21,24,25]
private noncomputable def box885 : List (Fin 30) := [4,7,11,16,18,24,25]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(750,box17),(1470,box869),(60,box870),(510,box871),(180,box872),(150,box873),(300,box874),(420,box875),(60,box876),(510,box877),(90,box318),(720,box18),(150,box878),(270,box879),(120,box880),(150,box881),(180,box882),(30,box883),(90,box884),(90,box885)] [] 1470
private theorem checked119 : leaf119.checkCount tally 6 475020 mask28 pos28 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos28 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq28 checked119
private noncomputable def box886 : List (Fin 30) := [1,3,8,16,19,21,25]
private noncomputable def pos120 := box886 :: pos118
private noncomputable def neg120 := box886 :: seedNeg
private noncomputable def mask120 := fullMask 1 box886 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box886 ||| a) eq118
private noncomputable def box887 : List (Fin 30) := [5,7,10,14,20,23,25]
private noncomputable def box888 : List (Fin 30) := [2,5,10,14,20,24,29]
private noncomputable def box889 : List (Fin 30) := [4,7,11,12,18,23,27]
private noncomputable def box890 : List (Fin 30) := [6,7,9,12,18,22,28]
private noncomputable def box891 : List (Fin 30) := [6,7,10,11,18,23,28]
private noncomputable def box892 : List (Fin 30) := [4,7,11,13,15,22,29]
private noncomputable def box893 : List (Fin 30) := [5,6,11,13,15,26,28]
private noncomputable def box894 : List (Fin 30) := [5,6,10,13,15,24,29]
private noncomputable def box895 : List (Fin 30) := [2,7,10,15,18,24,28]
private noncomputable def box896 : List (Fin 30) := [2,7,10,13,18,24,29]
private noncomputable def box897 : List (Fin 30) := [2,7,11,14,18,24,28]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(360,box17),(150,box887),(240,box888),(930,box886),(30,box889),(30,box890),(60,box891),(360,box892),(240,box893),(210,box894),(30,box895),(30,box896),(150,box897),(480,box18),(300,box353)] [] 840
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box898 : List (Fin 30) := [1,3,10,12,15,24,26]
private noncomputable def pos122 := box898 :: pos120
private noncomputable def neg122 := box898 :: seedNeg
private noncomputable def mask122 := fullMask 1 box898 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box898 ||| a) eq120
private noncomputable def box899 : List (Fin 30) := [2,7,11,18,20,22,27]
private noncomputable def box900 : List (Fin 30) := [2,6,8,14,20,25,29]
private noncomputable def box901 : List (Fin 30) := [2,6,8,18,20,25,28]
private noncomputable def box902 : List (Fin 30) := [4,6,7,16,19,23,29]
private noncomputable def box903 : List (Fin 30) := [5,7,11,16,20,21,25]
private noncomputable def box904 : List (Fin 30) := [6,7,11,14,19,22,25]
private noncomputable def box905 : List (Fin 30) := [5,6,9,14,20,21,28]
private noncomputable def box906 : List (Fin 30) := [2,5,12,17,19,22,29]
private noncomputable def box907 : List (Fin 30) := [4,5,9,14,19,22,29]
private noncomputable def box908 : List (Fin 30) := [2,6,9,17,21,22,29]
private noncomputable def box909 : List (Fin 30) := [5,7,8,14,18,21,29]
private noncomputable def box910 : List (Fin 30) := [5,7,9,13,18,20,29]
private noncomputable def box911 : List (Fin 30) := [4,7,9,14,19,20,29]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(120,box899),(180,box17),(1140,box898),(660,box18),(90,box900),(30,box901),(180,box902),(330,box903),(90,box904),(210,box905),(60,box906),(150,box907),(240,box908),(60,box909),(30,box910),(30,box911)] [] 840
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box912 : List (Fin 30) := [1,5,9,12,20,22,24]
private noncomputable def pos124 := box912 :: pos122
private noncomputable def neg124 := box912 :: seedNeg
private noncomputable def mask124 := fullMask 1 box912 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box912 ||| a) eq122
private noncomputable def box913 : List (Fin 30) := [2,6,14,15,19,21,29]
private noncomputable def box914 : List (Fin 30) := [3,8,13,15,17,19,29]
private noncomputable def box915 : List (Fin 30) := [4,7,11,15,17,19,29]
private noncomputable def box916 : List (Fin 30) := [3,7,11,15,16,21,29]
private noncomputable def box917 : List (Fin 30) := [3,7,11,14,18,21,28]
private noncomputable def box918 : List (Fin 30) := [2,4,10,16,19,26,29]
private noncomputable def box919 : List (Fin 30) := [3,6,8,13,19,26,28]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(120,box17),(330,box912),(60,box913),(150,box18),(30,box914),(60,box915),(30,box916),(120,box917),(30,box918),(30,box919)] [(60,box205)] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box920 : List (Fin 30) := [2,5,10,15,18,20,24]
private noncomputable def pos126 := box920 :: pos124
private noncomputable def neg126 := box920 :: seedNeg
private noncomputable def mask126 : Nat := unionDigits% 30 1 1 seedMask [0,3,7,12,24,26,28] [2,5,10,12,16,20,24] [0,10,15,18,20,21,24] [1,3,9,12,15,19,29] [1,3,8,16,19,21,25] [1,3,10,12,15,24,26] [1,5,9,12,20,22,24] [2,5,10,15,18,20,24]
private theorem cached126 : fullMask 1 box920 ||| mask124 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box920 ||| a) eq124).trans cached126
private noncomputable def box921 : List (Fin 30) := [1,7,10,14,20,26,29]
private noncomputable def box922 : List (Fin 30) := [1,6,12,14,21,25,29]
private noncomputable def box923 : List (Fin 30) := [1,8,11,13,21,25,29]
private noncomputable def box924 : List (Fin 30) := [1,6,11,14,22,25,29]
private noncomputable def box925 : List (Fin 30) := [4,7,11,13,18,21,27]
private noncomputable def box926 : List (Fin 30) := [4,6,11,14,21,22,26]
private noncomputable def box927 : List (Fin 30) := [3,9,11,13,17,21,28]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(30,box921),(150,box17),(390,box920),(210,box18),(120,box922),(30,box923),(30,box924),(30,box925),(30,box926),(30,box927)] [(150,box205)] 210
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box928 : List (Fin 30) := [1,7,11,15,18,20,24]
private noncomputable def pos128 := box928 :: pos126
private noncomputable def neg128 := box928 :: seedNeg
private noncomputable def mask128 := fullMask 1 box928 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box928 ||| a) eq126
private noncomputable def box929 : List (Fin 30) := [3,5,10,13,21,22,29]
private noncomputable def box930 : List (Fin 30) := [3,5,9,13,20,23,29]
private noncomputable def box931 : List (Fin 30) := [2,6,13,14,19,23,28]
private noncomputable def box932 : List (Fin 30) := [3,6,10,14,16,25,28]
private noncomputable def box933 : List (Fin 30) := [3,6,10,13,19,21,29]
private noncomputable def box934 : List (Fin 30) := [2,5,10,13,21,24,29]
private noncomputable def box935 : List (Fin 30) := [5,6,12,14,17,21,27]
private noncomputable def box936 : List (Fin 30) := [5,6,10,12,17,21,29]
private noncomputable def box937 : List (Fin 30) := [3,5,8,14,20,23,29]
private noncomputable def box938 : List (Fin 30) := [4,5,9,14,20,23,28]
private noncomputable def box939 : List (Fin 30) := [2,5,12,14,19,23,29]
private noncomputable def box940 : List (Fin 30) := [4,8,13,14,19,21,25]
private noncomputable def box941 : List (Fin 30) := [5,6,10,13,21,23,26]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(570,box17),(90,box929),(30,box930),(900,box928),(90,box931),(300,box932),(120,box933),(240,box18),(210,box934),(30,box935),(30,box936),(90,box937),(30,box938),(60,box939),(30,box940),(60,box941)] [(180,box205)] 630
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box942 : List (Fin 30) := [2,4,5,9,14,22,29]
private noncomputable def pos130 := box942 :: pos128
private noncomputable def neg130 := box942 :: seedNeg
private noncomputable def mask130 := fullMask 1 box942 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box942 ||| a) eq128
private noncomputable def box943 : List (Fin 30) := [3,6,13,16,18,23,26]
private noncomputable def box944 : List (Fin 30) := [7,9,12,15,17,21,24]
private noncomputable def box945 : List (Fin 30) := [3,7,11,15,18,23,26]
private noncomputable def box946 : List (Fin 30) := [3,9,11,15,19,21,26]
private noncomputable def box947 : List (Fin 30) := [6,9,11,13,17,20,26]
private noncomputable def box948 : List (Fin 30) := [1,7,11,18,21,24,28]
private noncomputable def box949 : List (Fin 30) := [1,6,10,19,21,25,28]
private noncomputable def box950 : List (Fin 30) := [3,7,13,15,20,23,25]
private noncomputable def box951 : List (Fin 30) := [1,6,13,17,20,25,28]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(30,box943),(210,box942),(30,box944),(210,box18),(90,box945),(60,box946),(30,box947),(30,box948),(60,box949),(30,box690),(30,box950),(90,box951)] [] 210
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box952 : List (Fin 30) := [1,2,6,10,22,25,29]
private noncomputable def pos132 := box952 :: pos130
private noncomputable def neg132 := box952 :: seedNeg
private noncomputable def mask132 := fullMask 1 box952 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box952 ||| a) eq130
private noncomputable def box953 : List (Fin 30) := [4,11,14,17,19,20,24]
private noncomputable def box954 : List (Fin 30) := [3,5,10,13,20,23,28]
private noncomputable def box955 : List (Fin 30) := [3,7,10,13,19,21,28]
private noncomputable def box956 : List (Fin 30) := [3,5,9,14,19,24,28]
private noncomputable def box957 : List (Fin 30) := [4,7,12,15,17,21,26]
private noncomputable def box958 : List (Fin 30) := [4,9,11,15,17,20,26]
private noncomputable def box959 : List (Fin 30) := [5,9,11,13,17,20,26]
private noncomputable def box960 : List (Fin 30) := [5,10,13,15,19,20,24]
private noncomputable def box961 : List (Fin 30) := [5,7,12,18,20,21,24]
private noncomputable def box962 : List (Fin 30) := [4,7,11,14,18,21,26]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(30,box953),(30,box954),(420,box18),(420,box952),(120,box955),(270,box956),(240,box957),(120,box958),(30,box959),(60,box960),(30,box961),(30,box962)] [] 420
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box963 : List (Fin 30) := [5,7,10,11,14,16,20]
private noncomputable def pos134 := box963 :: pos132
private noncomputable def neg134 := box963 :: seedNeg
private noncomputable def mask134 := fullMask 1 box963 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box963 ||| a) eq132
private noncomputable def box964 : List (Fin 30) := [2,6,8,17,21,23,28]
private noncomputable def box965 : List (Fin 30) := [2,3,13,17,21,24,29]
private noncomputable def box966 : List (Fin 30) := [1,3,15,17,24,25,29]
private noncomputable def box967 : List (Fin 30) := [1,3,13,17,22,26,29]
private noncomputable def box968 : List (Fin 30) := [1,3,12,18,22,26,29]
private noncomputable def box969 : List (Fin 30) := [1,4,13,18,22,25,28]
private noncomputable def box970 : List (Fin 30) := [2,6,8,14,23,24,28]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(60,box554),(30,box964),(60,box18),(150,box17),(270,box963),(60,box965),(90,box966),(30,box967),(30,box968),(60,box969),(60,box970)] [] 210
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box971 : List (Fin 30) := [3,6,9,13,16,20,23]
private noncomputable def pos136 := box971 :: pos134
private noncomputable def neg136 := box971 :: seedNeg
private noncomputable def mask136 := fullMask 1 box971 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box971 ||| a) eq134
private noncomputable def box972 : List (Fin 30) := [3,4,11,14,19,24,28]
private noncomputable def box973 : List (Fin 30) := [2,5,11,13,18,24,29]
private noncomputable def box974 : List (Fin 30) := [1,5,8,19,21,25,29]
private noncomputable def box975 : List (Fin 30) := [1,5,11,14,21,25,29]
private noncomputable def box976 : List (Fin 30) := [1,8,13,15,18,25,28]
private noncomputable def box977 : List (Fin 30) := [1,7,11,15,19,26,28]
private noncomputable def box978 : List (Fin 30) := [2,7,12,13,19,22,28]
private noncomputable def box979 : List (Fin 30) := [2,5,8,15,19,27,28]
private noncomputable def box980 : List (Fin 30) := [2,5,8,12,21,25,29]
private noncomputable def box981 : List (Fin 30) := [2,7,12,15,19,24,26]
private noncomputable def box982 : List (Fin 30) := [1,4,11,18,24,25,28]
private noncomputable def box983 : List (Fin 30) := [2,8,11,15,19,24,26]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(30,box972),(1470,box17),(840,box18),(2940,box971),(420,box973),(180,box974),(900,box975),(270,box976),(600,box977),(840,box978),(210,box979),(600,box980),(30,box981),(150,box982),(210,box983),(210,box395)] [] 2310
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box984 : List (Fin 30) := [3,6,9,11,14,20,26]
private noncomputable def pos138 := box984 :: pos136
private noncomputable def neg138 := box984 :: seedNeg
private noncomputable def mask138 := fullMask 1 box984 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box984 ||| a) eq136
private noncomputable def box985 : List (Fin 30) := [2,5,10,13,21,24,28]
private noncomputable def box986 : List (Fin 30) := [2,4,7,15,22,25,29]
private noncomputable def box987 : List (Fin 30) := [4,7,10,16,18,22,25]
private noncomputable def box988 : List (Fin 30) := [4,7,13,14,19,21,25]
private noncomputable def box989 : List (Fin 30) := [1,4,15,17,22,24,28]
private noncomputable def box990 : List (Fin 30) := [1,7,10,16,21,24,28]
private noncomputable def box991 : List (Fin 30) := [2,7,10,13,17,22,29]
private noncomputable def box992 : List (Fin 30) := [1,4,13,17,19,25,29]
private noncomputable def box993 : List (Fin 30) := [1,5,10,15,20,25,29]
private noncomputable def box994 : List (Fin 30) := [2,5,7,18,22,24,28]
private noncomputable def box995 : List (Fin 30) := [2,5,12,15,19,21,29]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(60,box985),(210,box984),(210,box18),(30,box986),(30,box987),(30,box988),(60,box989),(30,box990),(30,box991),(60,box992),(60,box993),(60,box994),(30,box995)] [] 210
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box996 : List (Fin 30) := [3,7,11,13,17,20,22]
private noncomputable def pos140 := box996 :: pos138
private noncomputable def neg140 := box996 :: seedNeg
private noncomputable def mask140 := fullMask 1 box996 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box996 ||| a) eq138
private noncomputable def box997 : List (Fin 30) := [1,6,9,12,21,26,29]
private noncomputable def box998 : List (Fin 30) := [2,4,10,14,19,26,28]
private noncomputable def box999 : List (Fin 30) := [1,5,10,15,19,25,29]
private noncomputable def box1000 : List (Fin 30) := [2,5,9,13,21,24,28]
private noncomputable def box1001 : List (Fin 30) := [2,6,8,14,17,24,29]
private noncomputable def box1002 : List (Fin 30) := [2,6,9,14,21,24,27]
private noncomputable def box1003 : List (Fin 30) := [4,6,11,15,16,24,26]
private noncomputable def box1004 : List (Fin 30) := [2,6,12,14,20,25,26]
private noncomputable def box1005 : List (Fin 30) := [1,6,10,14,20,24,29]
private noncomputable def box1006 : List (Fin 30) := [2,5,8,15,19,25,28]
private noncomputable def box1007 : List (Fin 30) := [2,4,8,15,20,24,29]
private noncomputable def box1008 : List (Fin 30) := [1,6,9,16,21,25,28]
private noncomputable def box1009 : List (Fin 30) := [4,6,8,12,16,25,28]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(30,box997),(240,box18),(420,box996),(90,box998),(180,box17),(210,box999),(120,box1000),(30,box1001),(30,box1002),(90,box1003),(30,box1004),(120,box1005),(90,box1006),(30,box1007),(60,box1008),(30,box1009)] [] 420
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box1010 : List (Fin 30) := [3,5,10,14,18,21,25]
private noncomputable def pos142 := box1010 :: pos140
private noncomputable def neg142 := box1010 :: seedNeg
private noncomputable def mask142 : Nat := unionDigits% 30 1 1 mask126 [1,7,11,15,18,20,24] [2,4,5,9,14,22,29] [1,2,6,10,22,25,29] [5,7,10,11,14,16,20] [3,6,9,13,16,20,23] [3,6,9,11,14,20,26] [3,7,11,13,17,20,22] [3,5,10,14,18,21,25]
private theorem cached142 : fullMask 1 box1010 ||| mask140 = mask142 := by decide +kernel
private theorem eq142 : fullUnion 1 pos142 = mask142 := (congrArg (fun a => fullMask 1 box1010 ||| a) eq140).trans cached142
private noncomputable def box1011 : List (Fin 30) := [2,4,11,14,19,24,28]
private noncomputable def box1012 : List (Fin 30) := [1,7,11,12,20,24,29]
private noncomputable def box1013 : List (Fin 30) := [1,7,10,15,20,22,29]
private noncomputable def box1014 : List (Fin 30) := [2,7,9,13,17,24,28]
private noncomputable def box1015 : List (Fin 30) := [2,6,11,15,20,24,26]
private noncomputable def box1016 : List (Fin 30) := [2,6,9,13,19,23,28]
private noncomputable def box1017 : List (Fin 30) := [4,6,8,12,16,24,28]
private noncomputable def box1018 : List (Fin 30) := [1,7,8,16,20,26,28]
private noncomputable def box1019 : List (Fin 30) := [2,4,7,15,21,24,29]
private noncomputable def box1020 : List (Fin 30) := [1,4,12,13,20,26,29]
private noncomputable def box1021 : List (Fin 30) := [1,8,11,14,20,23,28]
private noncomputable def box1022 : List (Fin 30) := [4,6,11,13,17,20,28]
private noncomputable def box1023 : List (Fin 30) := [4,7,11,13,18,21,26]
private noncomputable def box1024 : List (Fin 30) := [1,6,11,15,20,22,29]
private noncomputable def box1025 : List (Fin 30) := [1,7,11,14,17,24,29]
private noncomputable def box1026 : List (Fin 30) := [4,7,11,14,16,22,26]
private noncomputable def box1027 : List (Fin 30) := [1,6,11,13,21,23,29]
private noncomputable def box1028 : List (Fin 30) := [2,7,8,13,17,23,29]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(90,box1011),(750,box17),(1350,box18),(30,box1012),(30,box1013),(2100,box1010),(780,box1014),(330,box1015),(570,box1016),(270,box1017),(300,box1018),(180,box1019),(30,box448),(450,box1020),(30,box1021),(60,box1022),(90,box1023),(840,box1024),(390,box1025),(180,box1026),(30,box1027),(120,box1028)] [] 2100
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box1029 : List (Fin 30) := [3,6,9,11,14,20,29]
private noncomputable def pos144 := box1029 :: pos142
private noncomputable def neg144 := box1029 :: seedNeg
private noncomputable def mask144 := fullMask 1 box1029 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box1029 ||| a) eq142
private noncomputable def box1030 : List (Fin 30) := [1,8,11,16,21,23,26]
private noncomputable def box1031 : List (Fin 30) := [1,3,10,15,21,25,29]
private noncomputable def box1032 : List (Fin 30) := [2,6,7,13,20,24,28]
private noncomputable def box1033 : List (Fin 30) := [2,5,10,13,21,22,28]
private noncomputable def box1034 : List (Fin 30) := [1,4,9,15,22,25,28]
private noncomputable def box1035 : List (Fin 30) := [1,4,10,16,20,25,28]
private noncomputable def box1036 : List (Fin 30) := [1,5,13,16,17,25,28]
private noncomputable def box1037 : List (Fin 30) := [1,7,11,15,17,24,28]
private noncomputable def box1038 : List (Fin 30) := [1,5,10,17,19,24,28]
private noncomputable def box1039 : List (Fin 30) := [2,4,10,17,22,24,26]
private noncomputable def box1040 : List (Fin 30) := [2,7,10,14,20,23,26]
private noncomputable def box1041 : List (Fin 30) := [4,8,13,15,17,19,25]
private noncomputable def box1042 : List (Fin 30) := [5,7,12,15,16,21,25]
private noncomputable def box1043 : List (Fin 30) := [2,5,7,15,18,23,29]
private noncomputable def box1044 : List (Fin 30) := [4,5,7,13,17,22,29]
private noncomputable def box1045 : List (Fin 30) := [1,5,12,19,21,24,26]
private noncomputable def box1046 : List (Fin 30) := [2,6,12,15,21,22,26]
private noncomputable def box1047 : List (Fin 30) := [2,7,12,15,19,22,26]
private noncomputable def box1048 : List (Fin 30) := [5,7,10,15,18,21,25]
private noncomputable def box1049 : List (Fin 30) := [2,5,7,11,19,25,29]
private noncomputable def box1050 : List (Fin 30) := [2,4,7,14,21,25,28]
private noncomputable def box1051 : List (Fin 30) := [4,7,10,13,18,23,25]
private noncomputable def box1052 : List (Fin 30) := [3,7,11,15,21,22,25]
private noncomputable def leaf145 : SignCertificate.Tree 30 := .leaf [(150,box1030),(6990,box18),(810,box1031),(1170,box1032),(870,box1033),(6840,box1029),(1620,box17),(1020,box1034),(390,box1035),(570,box1036),(480,box1037),(2550,box1038),(1770,box1039),(210,box1040),(1470,box1041),(510,box1042),(630,box1043),(150,box1044),(2640,box1045),(600,box1046),(1620,box1047),(510,box1048),(180,box1049),(1560,box1050),(630,box1051),(960,box1052)] [] 8610
private theorem checked145 : leaf145.checkCount tally 6 475020 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 29 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box1053 : List (Fin 30) := [1,8,10,15,17,20,29]
private noncomputable def box1054 : List (Fin 30) := [1,8,10,13,16,26,27]
private noncomputable def box1055 : List (Fin 30) := [2,3,9,11,17,27,29]
private noncomputable def box1056 : List (Fin 30) := [2,8,9,13,18,23,26]
private noncomputable def box1057 : List (Fin 30) := [4,6,7,15,18,21,27]
private noncomputable def box1058 : List (Fin 30) := [5,6,7,16,22,23,24]
private noncomputable def box1059 : List (Fin 30) := [0,4,11,17,21,25,29]
private noncomputable def box1060 : List (Fin 30) := [0,4,11,20,22,25,28]
private noncomputable def box1061 : List (Fin 30) := [4,10,13,14,16,21,22]
private noncomputable def box1062 : List (Fin 30) := [1,3,12,14,21,24,28]
private noncomputable def box1063 : List (Fin 30) := [3,7,13,14,17,20,26]
private noncomputable def box1064 : List (Fin 30) := [2,3,7,13,19,25,29]
private noncomputable def box1065 : List (Fin 30) := [3,5,7,14,19,25,26]
private noncomputable def box1066 : List (Fin 30) := [1,3,11,13,19,25,29]
private noncomputable def box1067 : List (Fin 30) := [5,9,11,12,17,20,23]
private noncomputable def box1068 : List (Fin 30) := [2,5,6,13,18,26,28]
private noncomputable def box1069 : List (Fin 30) := [2,6,7,11,15,26,29]
private noncomputable def box1070 : List (Fin 30) := [1,6,9,15,22,24,26]
private noncomputable def box1071 : List (Fin 30) := [2,5,6,14,19,24,28]
private noncomputable def box1072 : List (Fin 30) := [5,6,9,11,17,22,26]
private noncomputable def leaf146 : SignCertificate.Tree 30 := .leaf [(3030,box1053),(210,box1054),(1170,box1055),(1860,box1056),(1950,box1057),(960,box1058),(360,box1059),(2400,box1060),(1590,box1061),(1350,box1062),(240,box1063),(1230,box1064),(1860,box1065),(450,box1066),(1410,box1067),(3540,box18),(720,box1068),(60,box1069),(1260,box1070),(1260,box1071),(90,box1072)] [] 6300
private theorem checked146 : leaf146.checkCount tally 6 475020 mask144 pos144 seedNeg := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 29 6 pos144 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf146 thresholdOK eq144 checked146
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 seedNeg := SignCertificate.splitExcludes box1029 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 seedNeg := SignCertificate.splitExcludes box1010 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 seedNeg := SignCertificate.splitExcludes box996 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 seedNeg := SignCertificate.splitExcludes box984 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 seedNeg := SignCertificate.splitExcludes box971 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 seedNeg := SignCertificate.splitExcludes box963 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 seedNeg := SignCertificate.splitExcludes box952 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.splitExcludes box942 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box928 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box920 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box912 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box898 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 seedNeg := SignCertificate.splitExcludes box886 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos28 seedNeg := SignCertificate.splitExcludes box869 (by decide) ok120 ok119
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 seedNeg := SignCertificate.splitExcludes box205 (by decide) ok118 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box198 (by decide) ok28 ok27
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box19 (by decide) ok26 ok1

theorem region21 : SignCertificate.Excludes 29 6 [[3,6,8,11,14,19,23],[0,4,7,17,18,24,29],[0,6,10,14,20,24,28],[1,4,7,14,17,21,26],[1,4,6,10,15,22,28],[3,4,7,10,14,20,25],[0,7,12,15,19,25,26],[1,5,9,11,15,20,25],[1,2,5,7,17,21,29],[3,5,7,10,14,17,21],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,4,9,17,22,26,27],[0,8,12,16,18,23,27]] := ok0

end MMSConjecture.N30K7
