import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [1,3,5,8,16,21,29]
private noncomputable def box1 : List (Fin 30) := [0,3,8,18,22,27,28]
private noncomputable def box2 : List (Fin 30) := [2,5,8,11,13,17,24]
private noncomputable def box3 : List (Fin 30) := [1,4,8,11,15,22,26]
private noncomputable def box4 : List (Fin 30) := [0,7,9,11,22,26,28]
private noncomputable def box5 : List (Fin 30) := [0,3,10,15,19,25,29]
private noncomputable def box6 : List (Fin 30) := [0,6,13,16,20,25,27]
private noncomputable def box7 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def box8 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box9 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box10 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box11 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box12 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box13 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box14 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 30) := [0,10,14,18,20,23,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box15]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [0,8,12,16,18,23,27] [0,6,13,16,20,25,27] [0,3,10,15,19,25,29] [0,7,9,11,22,26,28] [1,4,8,11,15,22,26] [2,5,8,11,13,17,24] [0,3,8,18,22,27,28] [1,3,5,8,16,21,29]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box16 : List (Fin 30) := [0,5,10,14,21,25,29]
private noncomputable def pos0 := box16 :: seedPos
private noncomputable def neg0 := box16 :: seedNeg
private noncomputable def mask0 := fullMask 1 box16 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 30) := [2,4,7,12,16,20,26]
private noncomputable def pos1 := box17 :: seedPos
private noncomputable def neg1 := box17 :: neg0
private noncomputable def mask1 := fullMask 1 box17 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 30) := [3,8,9,12,18,24,28]
private noncomputable def box19 : List (Fin 30) := [1,7,15,19,22,23,28]
private noncomputable def box20 : List (Fin 30) := [1,9,11,17,19,24,29]
private noncomputable def box21 : List (Fin 30) := [1,12,15,17,18,25,28]
private noncomputable def box22 : List (Fin 30) := [9,11,12,15,18,19,25]
private noncomputable def box23 : List (Fin 30) := [6,9,11,14,18,23,24]
private noncomputable def box24 : List (Fin 30) := [1,8,11,18,23,24,28]
private noncomputable def box25 : List (Fin 30) := [1,10,16,18,19,23,28]
private noncomputable def box26 : List (Fin 30) := [1,10,14,17,19,24,28]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(90,box18),(210,box19),(750,box16),(1590,box17),(90,box20),(30,box21),(60,box22),(180,box23),(210,box24),(30,box25),(270,box26),(90,box15)] [] 840
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box27 : List (Fin 30) := [3,6,7,9,12,16,26]
private noncomputable def pos3 := box27 :: pos1
private noncomputable def neg3 := box27 :: neg0
private noncomputable def mask3 := fullMask 1 box27 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box27 ||| a) eq1
private noncomputable def box28 : List (Fin 30) := [2,4,12,19,22,24,28]
private noncomputable def box29 : List (Fin 30) := [1,11,14,17,22,23,27]
private noncomputable def box30 : List (Fin 30) := [1,10,15,18,20,22,28]
private noncomputable def box31 : List (Fin 30) := [2,7,11,16,19,23,27]
private noncomputable def box32 : List (Fin 30) := [1,8,11,18,21,24,28]
private noncomputable def box33 : List (Fin 30) := [1,8,15,17,20,23,28]
private noncomputable def box34 : List (Fin 30) := [2,7,11,18,20,22,27]
private noncomputable def box35 : List (Fin 30) := [1,11,16,18,19,24,27]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(270,box27),(210,box16),(150,box28),(90,box15),(30,box29),(30,box30),(30,box31),(30,box32),(60,box33),(30,box34),(30,box35)] [(60,box4)] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box36 : List (Fin 30) := [1,6,9,15,17,20,23]
private noncomputable def pos5 := box36 :: pos3
private noncomputable def neg5 := box36 :: neg0
private noncomputable def mask5 := fullMask 1 box36 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box36 ||| a) eq3
private noncomputable def box37 : List (Fin 30) := [4,7,8,12,19,24,28]
private noncomputable def box38 : List (Fin 30) := [3,7,10,13,18,23,27]
private noncomputable def box39 : List (Fin 30) := [2,4,12,16,22,25,28]
private noncomputable def box40 : List (Fin 30) := [3,4,8,19,22,27,28]
private noncomputable def box41 : List (Fin 30) := [3,4,12,16,18,27,28]
private noncomputable def box42 : List (Fin 30) := [3,8,12,13,19,21,27]
private noncomputable def box43 : List (Fin 30) := [2,8,11,13,19,26,27]
private noncomputable def box44 : List (Fin 30) := [3,4,13,16,18,26,28]
private noncomputable def box45 : List (Fin 30) := [3,8,11,13,19,23,26]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(210,box16),(300,box36),(60,box37),(60,box38),(60,box39),(30,box40),(30,box41),(30,box42),(60,box43),(30,box44),(30,box45)] [] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box46 : List (Fin 30) := [1,4,12,13,16,19,26]
private noncomputable def pos7 := box46 :: pos5
private noncomputable def neg7 := box46 :: neg0
private noncomputable def mask7 := fullMask 1 box46 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box46 ||| a) eq5
private noncomputable def box47 : List (Fin 30) := [2,7,11,17,20,22,27]
private noncomputable def box48 : List (Fin 30) := [2,7,11,16,18,24,27]
private noncomputable def box49 : List (Fin 30) := [3,6,8,15,18,24,28]
private noncomputable def box50 : List (Fin 30) := [2,8,9,14,21,23,28]
private noncomputable def box51 : List (Fin 30) := [3,6,8,18,22,23,27]
private noncomputable def box52 : List (Fin 30) := [3,7,9,16,17,22,28]
private noncomputable def box53 : List (Fin 30) := [3,6,9,16,17,23,28]
private noncomputable def box54 : List (Fin 30) := [3,8,9,11,20,24,28]
private noncomputable def box55 : List (Fin 30) := [3,7,8,17,20,23,27]
private noncomputable def box56 : List (Fin 30) := [6,7,11,16,19,22,24]
private noncomputable def box57 : List (Fin 30) := [6,8,11,15,18,22,24]
private noncomputable def box58 : List (Fin 30) := [2,9,11,15,18,23,27]
private noncomputable def box59 : List (Fin 30) := [2,6,9,15,20,24,28]
private noncomputable def box60 : List (Fin 30) := [3,7,9,13,18,23,28]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(210,box47),(150,box48),(840,box16),(840,box46),(120,box49),(150,box50),(210,box51),(30,box52),(60,box53),(120,box54),(150,box55),(150,box56),(90,box57),(120,box58),(210,box59),(150,box60)] [] 840
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box61 : List (Fin 30) := [1,4,7,11,17,22,28]
private noncomputable def pos9 := box61 :: pos7
private noncomputable def neg9 := box61 :: neg0
private noncomputable def mask9 := fullMask 1 box61 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box61 ||| a) eq7
private noncomputable def box62 : List (Fin 30) := [3,6,10,16,19,24,26]
private noncomputable def box63 : List (Fin 30) := [3,9,15,16,18,20,26]
private noncomputable def box64 : List (Fin 30) := [2,7,9,16,21,24,27]
private noncomputable def box65 : List (Fin 30) := [3,6,9,13,20,24,27]
private noncomputable def box66 : List (Fin 30) := [3,6,9,14,19,24,27]
private noncomputable def box67 : List (Fin 30) := [2,8,12,15,19,25,26]
private noncomputable def box68 : List (Fin 30) := [3,9,12,15,16,24,26]
private noncomputable def box69 : List (Fin 30) := [6,9,12,13,16,21,26]
private noncomputable def box70 : List (Fin 30) := [3,8,14,16,19,21,25]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(120,box16),(330,box61),(60,box62),(30,box63),(120,box15),(30,box64),(60,box65),(30,box66),(60,box67),(30,box68),(30,box69),(30,box70)] [(30,box1)] 210
private theorem checked10 : leaf10.checkCount tally 6 475020 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box71 : List (Fin 30) := [1,3,8,13,17,24,27]
private noncomputable def pos11 := box71 :: pos9
private noncomputable def neg11 := box71 :: neg0
private noncomputable def mask11 := fullMask 1 box71 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box71 ||| a) eq9
private noncomputable def box72 : List (Fin 30) := [2,7,11,13,19,23,28]
private noncomputable def box73 : List (Fin 30) := [4,7,10,11,20,22,28]
private noncomputable def box74 : List (Fin 30) := [7,10,12,16,19,20,23]
private noncomputable def box75 : List (Fin 30) := [2,10,11,16,20,22,26]
private noncomputable def box76 : List (Fin 30) := [2,6,12,16,19,22,28]
private noncomputable def box77 : List (Fin 30) := [2,6,11,16,20,22,28]
private noncomputable def box78 : List (Fin 30) := [2,7,12,17,19,23,26]
private noncomputable def box79 : List (Fin 30) := [4,6,9,15,19,23,26]
private noncomputable def box80 : List (Fin 30) := [7,9,12,15,18,21,23]
private noncomputable def box81 : List (Fin 30) := [4,7,9,16,18,22,26]
private noncomputable def box82 : List (Fin 30) := [4,7,9,15,18,20,28]
private noncomputable def box83 : List (Fin 30) := [4,9,11,12,18,22,26]
private noncomputable def box84 : List (Fin 30) := [4,6,10,15,18,20,28]
private noncomputable def box85 : List (Fin 30) := [4,7,12,15,18,20,26]
private noncomputable def box86 : List (Fin 30) := [2,9,12,16,18,23,26]
private noncomputable def leaf12 : SignCertificate.Tree 30 := .leaf [(180,box72),(1470,box16),(1470,box71),(30,box73),(240,box74),(90,box75),(330,box76),(510,box77),(210,box78),(510,box79),(180,box80),(150,box81),(300,box82),(180,box83),(120,box84),(180,box85),(150,box86)] [] 1470
private theorem checked12 : leaf12.checkCount tally 6 475020 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box87 : List (Fin 30) := [1,4,6,15,19,22,27]
private noncomputable def pos13 := box87 :: pos11
private noncomputable def neg13 := box87 :: neg0
private noncomputable def mask13 := fullMask 1 box87 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box87 ||| a) eq11
private noncomputable def box88 : List (Fin 30) := [3,8,9,16,18,23,26]
private noncomputable def box89 : List (Fin 30) := [3,9,12,13,17,20,28]
private noncomputable def box90 : List (Fin 30) := [2,8,12,16,18,24,26]
private noncomputable def box91 : List (Fin 30) := [8,9,11,15,17,20,24]
private noncomputable def box92 : List (Fin 30) := [2,7,11,13,18,24,28]
private noncomputable def box93 : List (Fin 30) := [3,9,11,13,17,24,26]
private noncomputable def box94 : List (Fin 30) := [3,7,10,12,17,23,28]
private noncomputable def box95 : List (Fin 30) := [2,8,11,15,20,23,26]
private noncomputable def box96 : List (Fin 30) := [6,8,11,13,18,22,24]
private noncomputable def box97 : List (Fin 30) := [2,7,12,16,20,23,26]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(240,box87),(210,box16),(60,box88),(90,box89),(60,box90),(30,box91),(60,box92),(30,box93),(30,box94),(30,box95),(30,box96),(30,box97)] [] 210
private theorem checked14 : leaf14.checkCount tally 6 475020 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box98 : List (Fin 30) := [1,3,7,16,18,22,28]
private noncomputable def pos15 := box98 :: pos13
private noncomputable def neg15 := box98 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,12,16,20,26] [3,6,7,9,12,16,26] [1,6,9,15,17,20,23] [1,4,12,13,16,19,26] [1,4,7,11,17,22,28] [1,3,8,13,17,24,27] [1,4,6,15,19,22,27] [1,3,7,16,18,22,28]
private theorem cached15 : fullMask 1 box98 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box98 ||| a) eq13).trans cached15
private noncomputable def box99 : List (Fin 30) := [6,8,11,12,19,20,26]
private noncomputable def box100 : List (Fin 30) := [5,6,11,12,19,23,26]
private noncomputable def box101 : List (Fin 30) := [4,6,9,13,17,24,27]
private noncomputable def box102 : List (Fin 30) := [4,7,12,15,18,22,24]
private noncomputable def box103 : List (Fin 30) := [2,9,12,15,18,23,26]
private noncomputable def box104 : List (Fin 30) := [4,8,11,13,17,20,27]
private noncomputable def box105 : List (Fin 30) := [2,8,11,14,20,24,26]
private noncomputable def box106 : List (Fin 30) := [2,8,12,13,20,23,27]
private noncomputable def leaf16 : SignCertificate.Tree 30 := .leaf [(210,box16),(240,box98),(30,box99),(30,box100),(120,box101),(30,box102),(30,box15),(90,box103),(60,box104),(60,box105),(30,box106)] [(30,box1)] 210
private theorem checked16 : leaf16.checkCount tally 6 475020 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 29 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box107 : List (Fin 30) := [3,4,8,11,17,20,23]
private noncomputable def pos17 := box107 :: pos15
private noncomputable def neg17 := box107 :: neg0
private noncomputable def mask17 := fullMask 1 box107 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box107 ||| a) eq15
private noncomputable def box108 : List (Fin 30) := [1,7,13,18,23,24,27]
private noncomputable def box109 : List (Fin 30) := [1,12,15,18,19,23,27]
private noncomputable def box110 : List (Fin 30) := [1,8,12,16,19,26,28]
private noncomputable def box111 : List (Fin 30) := [1,7,14,16,22,26,27]
private noncomputable def box112 : List (Fin 30) := [2,7,12,14,18,24,27]
private noncomputable def box113 : List (Fin 30) := [2,7,9,14,19,24,28]
private noncomputable def box114 : List (Fin 30) := [2,7,12,15,19,22,27]
private noncomputable def box115 : List (Fin 30) := [1,6,12,16,22,26,28]
private noncomputable def box116 : List (Fin 30) := [2,6,9,15,18,26,28]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(420,box16),(540,box107),(30,box108),(30,box109),(210,box110),(30,box111),(180,box112),(30,box113),(150,box114),(120,box115),(60,box116)] [] 420
private theorem checked18 : leaf18.checkCount tally 6 475020 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box117 : List (Fin 30) := [1,3,6,11,17,26,28]
private noncomputable def pos19 := box117 :: pos17
private noncomputable def neg19 := box117 :: neg0
private noncomputable def mask19 := fullMask 1 box117 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box117 ||| a) eq17
private noncomputable def box118 : List (Fin 30) := [2,7,8,13,19,24,29]
private noncomputable def box119 : List (Fin 30) := [2,9,13,15,16,20,29]
private noncomputable def box120 : List (Fin 30) := [4,7,9,16,19,22,25]
private noncomputable def box121 : List (Fin 30) := [2,8,12,13,18,24,27]
private noncomputable def box122 : List (Fin 30) := [2,8,11,14,19,22,27]
private noncomputable def box123 : List (Fin 30) := [2,8,9,15,21,23,27]
private noncomputable def box124 : List (Fin 30) := [4,9,13,15,18,22,23]
private noncomputable def box125 : List (Fin 30) := [5,7,12,16,19,20,24]
private noncomputable def box126 : List (Fin 30) := [2,8,11,13,20,23,27]
private noncomputable def box127 : List (Fin 30) := [4,8,12,16,19,20,24]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(30,box118),(150,box16),(60,box15),(210,box117),(30,box119),(60,box120),(30,box121),(30,box122),(60,box123),(60,box124),(60,box102),(60,box125),(30,box126),(30,box127)] [] 210
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box128 : List (Fin 30) := [0,1,7,12,21,28,29]
private noncomputable def pos21 := box128 :: pos19
private noncomputable def neg21 := box128 :: neg0
private noncomputable def mask21 := fullMask 1 box128 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box128 ||| a) eq19
private noncomputable def box129 : List (Fin 30) := [2,6,11,17,20,22,27]
private noncomputable def box130 : List (Fin 30) := [3,6,9,16,20,23,26]
private noncomputable def box131 : List (Fin 30) := [4,5,11,16,18,23,26]
private noncomputable def box132 : List (Fin 30) := [5,9,11,13,17,20,25]
private noncomputable def box133 : List (Fin 30) := [4,8,10,15,17,20,26]
private noncomputable def box134 : List (Fin 30) := [2,5,13,16,19,24,27]
private noncomputable def box135 : List (Fin 30) := [2,8,9,14,20,24,27]
private noncomputable def box136 : List (Fin 30) := [3,6,11,14,18,23,26]
private noncomputable def box137 : List (Fin 30) := [4,9,14,15,17,20,24]
private noncomputable def box138 : List (Fin 30) := [2,9,10,14,18,23,27]
private noncomputable def box139 : List (Fin 30) := [2,8,10,15,19,22,27]
private noncomputable def box140 : List (Fin 30) := [5,8,9,14,18,22,25]
private noncomputable def box141 : List (Fin 30) := [4,6,10,14,19,23,25]
private noncomputable def box142 : List (Fin 30) := [4,6,10,15,18,23,25]
private noncomputable def box143 : List (Fin 30) := [4,8,10,17,18,20,25]
private noncomputable def box144 : List (Fin 30) := [3,9,11,16,18,23,24]
private noncomputable def box145 : List (Fin 30) := [4,8,11,13,17,22,25]
private noncomputable def box146 : List (Fin 30) := [4,9,11,15,17,21,24]
private noncomputable def box147 : List (Fin 30) := [3,9,11,15,17,22,25]
private noncomputable def box148 : List (Fin 30) := [4,5,10,15,20,23,26]
private noncomputable def box149 : List (Fin 30) := [3,6,10,15,20,22,26]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(90,box129),(510,box130),(2730,box128),(30,box131),(180,box132),(630,box133),(1890,box134),(60,box135),(1050,box136),(450,box137),(210,box138),(480,box139),(600,box140),(360,box141),(240,box142),(300,box143),(300,box144),(660,box145),(30,box146),(390,box147),(30,box148),(480,box149)] [] 2730
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box150 : List (Fin 30) := [1,4,9,15,19,22,26]
private noncomputable def pos23 := box150 :: pos21
private noncomputable def neg23 := box150 :: neg0
private noncomputable def mask23 := fullMask 1 box150 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box150 ||| a) eq21
private noncomputable def box151 : List (Fin 30) := [2,6,10,16,17,24,28]
private noncomputable def box152 : List (Fin 30) := [3,7,11,13,18,20,28]
private noncomputable def box153 : List (Fin 30) := [3,7,8,13,18,23,28]
private noncomputable def box154 : List (Fin 30) := [6,7,13,16,17,20,24]
private noncomputable def box155 : List (Fin 30) := [5,8,12,17,19,20,23]
private noncomputable def box156 : List (Fin 30) := [2,8,11,12,20,24,27]
private noncomputable def box157 : List (Fin 30) := [3,7,11,12,17,23,27]
private noncomputable def box158 : List (Fin 30) := [2,6,12,16,18,23,27]
private noncomputable def box159 : List (Fin 30) := [3,6,12,17,18,20,27]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(150,box151),(420,box150),(420,box16),(90,box152),(180,box153),(90,box154),(30,box155),(90,box156),(120,box157),(180,box158),(30,box159)] [] 420
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box160 : List (Fin 30) := [3,4,7,9,13,23,26]
private noncomputable def pos25 := box160 :: pos23
private noncomputable def neg25 := box160 :: neg0
private noncomputable def mask25 := fullMask 1 box160 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box160 ||| a) eq23
private noncomputable def box161 : List (Fin 30) := [1,11,15,16,19,22,28]
private noncomputable def box162 : List (Fin 30) := [2,8,15,17,18,20,27]
private noncomputable def box163 : List (Fin 30) := [1,8,14,18,20,22,28]
private noncomputable def box164 : List (Fin 30) := [2,6,12,16,19,22,27]
private noncomputable def box165 : List (Fin 30) := [2,6,11,18,19,22,27]
private noncomputable def box166 : List (Fin 30) := [1,9,12,16,19,24,28]
private noncomputable def box167 : List (Fin 30) := [1,6,12,17,22,24,28]
private noncomputable def box168 : List (Fin 30) := [5,8,11,15,17,20,24]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(210,box160),(210,box16),(30,box161),(120,box162),(30,box163),(60,box164),(30,box165),(90,box166),(60,box167),(60,box168)] [] 210
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box169 : List (Fin 30) := [1,7,8,13,16,20,27]
private noncomputable def pos27 := box169 :: pos25
private noncomputable def neg27 := box169 :: neg0
private noncomputable def mask27 := fullMask 1 box169 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box169 ||| a) eq25
private noncomputable def box170 : List (Fin 30) := [2,6,9,16,17,26,28]
private noncomputable def box171 : List (Fin 30) := [2,7,11,18,19,22,26]
private noncomputable def box172 : List (Fin 30) := [3,8,11,16,18,23,24]
private noncomputable def box173 : List (Fin 30) := [3,6,10,15,19,22,26]
private noncomputable def box174 : List (Fin 30) := [2,6,11,17,19,24,26]
private noncomputable def box175 : List (Fin 30) := [2,6,12,16,19,24,26]
private noncomputable def box176 : List (Fin 30) := [3,6,9,11,20,24,28]
private noncomputable def box177 : List (Fin 30) := [3,4,12,15,19,24,28]
private noncomputable def box178 : List (Fin 30) := [2,4,12,18,21,23,28]
private noncomputable def box179 : List (Fin 30) := [4,7,9,14,17,22,26]
private noncomputable def box180 : List (Fin 30) := [3,7,9,15,18,23,26]
private noncomputable def box181 : List (Fin 30) := [4,6,9,14,18,23,26]
private noncomputable def box182 : List (Fin 30) := [4,6,9,12,16,23,28]
private noncomputable def box183 : List (Fin 30) := [2,11,12,15,18,21,26]
private noncomputable def box184 : List (Fin 30) := [3,6,12,14,18,22,26]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(150,box170),(210,box171),(6300,box16),(1950,box172),(7050,box169),(1860,box173),(1860,box174),(450,box175),(120,box176),(1920,box177),(2580,box178),(210,box179),(180,box180),(810,box181),(780,box182),(300,box183),(270,box184)] [] 6300
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box185 : List (Fin 30) := [1,3,11,12,19,24,27]
private noncomputable def pos29 := box185 :: pos27
private noncomputable def neg29 := box185 :: neg0
private noncomputable def mask29 := fullMask 1 box185 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box185 ||| a) eq27
private noncomputable def box186 : List (Fin 30) := [2,6,14,17,18,23,26]
private noncomputable def box187 : List (Fin 30) := [4,8,9,15,18,20,26]
private noncomputable def box188 : List (Fin 30) := [4,5,9,15,17,22,28]
private noncomputable def box189 : List (Fin 30) := [2,7,8,16,20,23,28]
private noncomputable def box190 : List (Fin 30) := [4,7,12,16,18,22,23]
private noncomputable def box191 : List (Fin 30) := [5,7,9,13,17,22,26]
private noncomputable def box192 : List (Fin 30) := [2,6,13,15,17,22,28]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(210,box16),(210,box185),(30,box186),(120,box187),(30,box188),(90,box189),(60,box190),(60,box191),(90,box192)] [] 210
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box193 : List (Fin 30) := [0,1,5,19,24,27,29]
private noncomputable def pos31 := box193 :: pos29
private noncomputable def neg31 := box193 :: neg0
private noncomputable def mask31 : Nat := unionDigits% 30 1 1 mask15 [3,4,8,11,17,20,23] [1,3,6,11,17,26,28] [0,1,7,12,21,28,29] [1,4,9,15,19,22,26] [3,4,7,9,13,23,26] [1,7,8,13,16,20,27] [1,3,11,12,19,24,27] [0,1,5,19,24,27,29]
private theorem cached31 : fullMask 1 box193 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box193 ||| a) eq29).trans cached31
private noncomputable def box194 : List (Fin 30) := [4,9,11,14,18,21,23]
private noncomputable def box195 : List (Fin 30) := [3,8,10,14,18,22,25]
private noncomputable def box196 : List (Fin 30) := [2,9,11,14,18,23,26]
private noncomputable def box197 : List (Fin 30) := [3,9,11,13,16,19,28]
private noncomputable def box198 : List (Fin 30) := [6,8,9,13,17,21,25]
private noncomputable def box199 : List (Fin 30) := [2,8,11,14,17,21,28]
private noncomputable def box200 : List (Fin 30) := [5,7,8,13,16,21,28]
private noncomputable def box201 : List (Fin 30) := [6,7,12,15,18,20,23]
private noncomputable def box202 : List (Fin 30) := [2,7,13,16,20,21,26]
private noncomputable def box203 : List (Fin 30) := [2,7,11,16,20,22,26]
private noncomputable def box204 : List (Fin 30) := [4,8,10,13,15,22,26]
private noncomputable def box205 : List (Fin 30) := [4,7,10,15,16,22,25]
private noncomputable def box206 : List (Fin 30) := [3,6,12,15,18,21,26]
private noncomputable def box207 : List (Fin 30) := [3,6,9,13,17,22,28]
private noncomputable def box208 : List (Fin 30) := [3,6,10,12,17,23,28]
private noncomputable def box209 : List (Fin 30) := [3,6,10,12,20,21,28]
private noncomputable def box210 : List (Fin 30) := [2,6,11,12,21,23,28]
private noncomputable def box211 : List (Fin 30) := [4,8,10,13,17,21,25]
private noncomputable def box212 : List (Fin 30) := [2,8,11,15,20,23,25]
private noncomputable def box213 : List (Fin 30) := [4,8,12,14,16,20,25]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(5250,box193),(330,box194),(240,box195),(2280,box196),(600,box197),(120,box198),(1140,box199),(210,box200),(1170,box201),(630,box202),(660,box203),(540,box204),(1890,box205),(1140,box206),(1920,box207),(930,box208),(420,box209),(30,box210),(1230,box211),(510,box212),(1260,box213)] [] 5250
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box214 : List (Fin 30) := [1,2,12,16,19,24,28]
private noncomputable def pos33 := box214 :: pos31
private noncomputable def neg33 := box214 :: neg0
private noncomputable def mask33 := fullMask 1 box214 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box214 ||| a) eq31
private noncomputable def box215 : List (Fin 30) := [4,7,9,14,17,21,26]
private noncomputable def box216 : List (Fin 30) := [4,7,8,14,19,22,26]
private noncomputable def box217 : List (Fin 30) := [3,6,11,15,18,20,27]
private noncomputable def box218 : List (Fin 30) := [6,8,10,11,17,21,26]
private noncomputable def box219 : List (Fin 30) := [3,8,11,13,16,22,26]
private noncomputable def box220 : List (Fin 30) := [4,8,9,13,17,20,27]
private noncomputable def box221 : List (Fin 30) := [4,7,11,16,18,22,23]
private noncomputable def box222 : List (Fin 30) := [3,6,9,13,18,23,27]
private noncomputable def box223 : List (Fin 30) := [3,6,9,14,17,23,27]
private noncomputable def box224 : List (Fin 30) := [7,8,11,15,18,19,23]
private noncomputable def box225 : List (Fin 30) := [4,7,11,13,17,20,26]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(210,box16),(210,box214),(30,box215),(90,box216),(30,box217),(30,box218),(30,box219),(30,box220),(30,box221),(120,box222),(30,box223),(30,box224),(30,box225)] [] 210
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box226 : List (Fin 30) := [2,7,11,13,16,18,22]
private noncomputable def pos35 := box226 :: pos33
private noncomputable def neg35 := box226 :: neg0
private noncomputable def mask35 := fullMask 1 box226 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box226 ||| a) eq33
private noncomputable def box227 : List (Fin 30) := [3,4,9,17,20,23,28]
private noncomputable def box228 : List (Fin 30) := [1,4,11,19,24,26,28]
private noncomputable def box229 : List (Fin 30) := [1,8,9,19,23,26,27]
private noncomputable def box230 : List (Fin 30) := [1,7,9,15,24,26,28]
private noncomputable def box231 : List (Fin 30) := [3,6,10,15,18,21,26]
private noncomputable def box232 : List (Fin 30) := [4,6,8,12,20,24,26]
private noncomputable def box233 : List (Fin 30) := [1,6,12,19,20,24,28]
private noncomputable def box234 : List (Fin 30) := [3,6,8,15,19,22,27]
private noncomputable def box235 : List (Fin 30) := [3,4,8,16,20,25,28]
private noncomputable def box236 : List (Fin 30) := [3,4,8,15,20,26,28]
private noncomputable def box237 : List (Fin 30) := [1,7,14,17,20,24,27]
private noncomputable def box238 : List (Fin 30) := [3,5,9,17,19,24,26]
private noncomputable def box239 : List (Fin 30) := [3,6,9,13,17,23,27]
private noncomputable def box240 : List (Fin 30) := [4,8,9,12,17,20,27]
private noncomputable def box241 : List (Fin 30) := [1,4,12,17,20,26,29]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(2490,box226),(2280,box16),(360,box227),(870,box228),(420,box229),(30,box15),(150,box230),(30,box231),(420,box232),(540,box233),(210,box234),(30,box235),(360,box236),(300,box237),(30,box238),(1110,box239),(240,box240),(30,box241)] [] 2310
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box242 : List (Fin 30) := [2,4,8,11,17,22,28]
private noncomputable def pos37 := box242 :: pos35
private noncomputable def neg37 := box242 :: neg0
private noncomputable def mask37 := fullMask 1 box242 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box242 ||| a) eq35
private noncomputable def box243 : List (Fin 30) := [6,7,9,13,16,20,26]
private noncomputable def box244 : List (Fin 30) := [5,7,11,13,18,20,24]
private noncomputable def box245 : List (Fin 30) := [6,7,12,13,15,19,26]
private noncomputable def box246 : List (Fin 30) := [3,7,11,13,18,22,25]
private noncomputable def box247 : List (Fin 30) := [1,6,13,19,21,23,27]
private noncomputable def box248 : List (Fin 30) := [3,6,12,16,18,19,27]
private noncomputable def box249 : List (Fin 30) := [1,7,14,18,19,24,27]
private noncomputable def box250 : List (Fin 30) := [1,9,15,16,19,24,26]
private noncomputable def box251 : List (Fin 30) := [1,7,12,16,22,24,27]
private noncomputable def box252 : List (Fin 30) := [3,6,9,13,20,22,26]
private noncomputable def box253 : List (Fin 30) := [3,6,9,12,18,23,27]
private noncomputable def box254 : List (Fin 30) := [1,6,12,15,18,24,29]
private noncomputable def box255 : List (Fin 30) := [3,7,11,14,16,20,27]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(90,box15),(540,box16),(60,box243),(90,box244),(30,box245),(630,box242),(90,box246),(90,box247),(120,box248),(120,box249),(270,box250),(60,box251),(270,box252),(30,box253),(90,box254),(120,box255)] [] 630
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box256 : List (Fin 30) := [2,3,8,11,22,24,28]
private noncomputable def pos39 := box256 :: pos37
private noncomputable def neg39 := box256 :: neg0
private noncomputable def mask39 := fullMask 1 box256 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box256 ||| a) eq37
private noncomputable def box257 : List (Fin 30) := [3,7,11,14,16,19,27]
private noncomputable def box258 : List (Fin 30) := [2,6,13,15,18,22,26]
private noncomputable def box259 : List (Fin 30) := [4,6,9,13,16,20,27]
private noncomputable def box260 : List (Fin 30) := [1,9,12,17,18,23,27]
private noncomputable def box261 : List (Fin 30) := [4,7,9,14,17,19,26]
private noncomputable def box262 : List (Fin 30) := [4,7,11,15,17,20,23]
private noncomputable def box263 : List (Fin 30) := [1,8,13,18,19,23,26]
private noncomputable def box264 : List (Fin 30) := [4,7,11,13,17,20,24]
private noncomputable def box265 : List (Fin 30) := [1,7,12,16,20,24,27]
private noncomputable def box266 : List (Fin 30) := [3,6,9,13,18,22,26]
private noncomputable def box267 : List (Fin 30) := [1,6,12,16,20,23,28]
private noncomputable def box268 : List (Fin 30) := [4,6,10,13,16,19,27]
private noncomputable def box269 : List (Fin 30) := [2,6,14,17,18,20,27]
private noncomputable def box270 : List (Fin 30) := [3,7,11,16,18,20,24]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(420,box16),(60,box257),(300,box256),(90,box258),(90,box259),(120,box260),(180,box261),(60,box262),(120,box263),(30,box264),(60,box265),(30,box266),(120,box267),(60,box268),(30,box269),(30,box270)] [] 420
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box271 : List (Fin 30) := [2,7,12,15,18,20,26]
private noncomputable def box272 : List (Fin 30) := [4,7,11,13,16,19,24]
private noncomputable def box273 : List (Fin 30) := [2,7,9,17,18,22,26]
private noncomputable def box274 : List (Fin 30) := [2,8,9,13,16,23,28]
private noncomputable def box275 : List (Fin 30) := [2,8,9,15,17,22,27]
private noncomputable def box276 : List (Fin 30) := [2,8,9,13,19,23,26]
private noncomputable def box277 : List (Fin 30) := [2,7,9,13,18,23,27]
private noncomputable def box278 : List (Fin 30) := [2,6,8,15,18,23,28]
private noncomputable def box279 : List (Fin 30) := [2,4,11,17,20,22,28]
private noncomputable def box280 : List (Fin 30) := [1,6,11,17,18,24,28]
private noncomputable def box281 : List (Fin 30) := [1,4,11,19,22,24,28]
private noncomputable def box282 : List (Fin 30) := [3,4,9,16,20,23,27]
private noncomputable def box283 : List (Fin 30) := [3,6,8,13,16,23,27]
private noncomputable def box284 : List (Fin 30) := [3,6,8,12,17,23,27]
private noncomputable def box285 : List (Fin 30) := [3,6,9,14,18,20,26]
private noncomputable def box286 : List (Fin 30) := [3,7,9,13,16,20,27]
private noncomputable def box287 : List (Fin 30) := [1,9,13,16,19,22,26]
private noncomputable def box288 : List (Fin 30) := [1,8,12,15,17,23,28]
private noncomputable def box289 : List (Fin 30) := [1,4,12,17,23,24,28]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(630,box16),(300,box271),(180,box272),(30,box273),(30,box274),(120,box275),(30,box276),(30,box277),(30,box278),(60,box279),(90,box280),(300,box281),(30,box282),(150,box283),(210,box284),(150,box285),(90,box286),(120,box287),(60,box288),(60,box289)] [] 630
private theorem checked41 : leaf41.checkCount tally 6 475020 mask39 pos39 neg0 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq39 checked41
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg0 := SignCertificate.splitExcludes box256 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg0 := SignCertificate.splitExcludes box242 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg0 := SignCertificate.splitExcludes box226 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg0 := SignCertificate.splitExcludes box214 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg0 := SignCertificate.splitExcludes box193 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg0 := SignCertificate.splitExcludes box185 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg0 := SignCertificate.splitExcludes box169 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg0 := SignCertificate.splitExcludes box160 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg0 := SignCertificate.splitExcludes box150 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg0 := SignCertificate.splitExcludes box128 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg0 := SignCertificate.splitExcludes box117 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos15 neg0 := SignCertificate.splitExcludes box107 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 29 6 pos13 neg0 := SignCertificate.splitExcludes box98 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 29 6 pos11 neg0 := SignCertificate.splitExcludes box87 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box71 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box61 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box46 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box36 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box27 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box17 (by decide) ok3 ok2
private noncomputable def box290 : List (Fin 30) := [1,6,9,12,16,19,22]
private noncomputable def pos42 := box290 :: pos0
private noncomputable def neg42 := box290 :: seedNeg
private noncomputable def mask42 := fullMask 1 box290 ||| mask0
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box290 ||| a) eq0
private noncomputable def box291 : List (Fin 30) := [2,4,11,15,22,26,28]
private noncomputable def box292 : List (Fin 30) := [3,5,7,15,23,26,28]
private noncomputable def box293 : List (Fin 30) := [3,4,8,14,24,25,29]
private noncomputable def box294 : List (Fin 30) := [2,5,8,15,21,25,29]
private noncomputable def box295 : List (Fin 30) := [3,5,8,16,17,25,29]
private noncomputable def box296 : List (Fin 30) := [4,5,7,11,25,28,29]
private noncomputable def box297 : List (Fin 30) := [3,5,8,13,21,26,28]
private noncomputable def box298 : List (Fin 30) := [4,5,8,13,17,26,29]
private noncomputable def box299 : List (Fin 30) := [3,4,7,14,24,28,29]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(330,box290),(60,box291),(210,box15),(30,box292),(60,box293),(30,box294),(30,box295),(30,box296),(60,box297),(30,box298),(30,box299)] [] 210
private theorem checked43 : leaf43.checkCount tally 6 475020 mask0 pos0 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos0 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq0 checked43
private noncomputable def box300 : List (Fin 30) := [1,3,6,9,17,24,28]
private noncomputable def pos44 := box300 :: pos42
private noncomputable def neg44 := box300 :: seedNeg
private noncomputable def mask44 := fullMask 1 box300 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box300 ||| a) eq42
private noncomputable def box301 : List (Fin 30) := [2,6,12,15,19,21,29]
private noncomputable def box302 : List (Fin 30) := [8,12,13,15,16,21,24]
private noncomputable def box303 : List (Fin 30) := [4,8,11,15,16,22,26]
private noncomputable def box304 : List (Fin 30) := [5,8,11,12,20,21,26]
private noncomputable def box305 : List (Fin 30) := [4,10,12,13,16,22,26]
private noncomputable def box306 : List (Fin 30) := [5,8,13,14,18,22,24]
private noncomputable def box307 : List (Fin 30) := [5,7,12,14,18,21,25]
private noncomputable def box308 : List (Fin 30) := [2,5,13,14,21,22,29]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(1440,box300),(90,box301),(90,box302),(840,box15),(480,box303),(210,box304),(150,box305),(60,box306),(90,box307),(150,box308)] [] 840
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box309 : List (Fin 30) := [3,4,6,9,15,19,25]
private noncomputable def pos46 := box309 :: pos44
private noncomputable def neg46 := box309 :: seedNeg
private noncomputable def mask46 := fullMask 1 box309 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box309 ||| a) eq44
private noncomputable def box310 : List (Fin 30) := [2,7,12,17,21,22,26]
private noncomputable def box311 : List (Fin 30) := [1,7,11,16,21,24,29]
private noncomputable def box312 : List (Fin 30) := [2,6,11,13,20,22,29]
private noncomputable def box313 : List (Fin 30) := [2,5,8,13,21,27,29]
private noncomputable def box314 : List (Fin 30) := [1,8,11,16,21,26,28]
private noncomputable def box315 : List (Fin 30) := [1,8,12,15,18,26,29]
private noncomputable def box316 : List (Fin 30) := [1,5,12,17,21,26,29]
private noncomputable def box317 : List (Fin 30) := [2,7,12,13,20,22,28]
private noncomputable def box318 : List (Fin 30) := [2,8,12,13,17,24,28]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(60,box310),(540,box309),(420,box15),(180,box311),(30,box312),(60,box313),(90,box314),(30,box315),(120,box316),(30,box317),(240,box318)] [] 420
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box319 : List (Fin 30) := [1,5,7,13,17,21,24]
private noncomputable def pos48 := box319 :: pos46
private noncomputable def neg48 := box319 :: seedNeg
private noncomputable def mask48 := fullMask 1 box319 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box319 ||| a) eq46
private noncomputable def box320 : List (Fin 30) := [4,7,10,11,16,26,28]
private noncomputable def box321 : List (Fin 30) := [3,7,9,12,16,24,29]
private noncomputable def box322 : List (Fin 30) := [3,4,11,12,19,28,29]
private noncomputable def box323 : List (Fin 30) := [3,4,9,12,23,26,29]
private noncomputable def box324 : List (Fin 30) := [3,6,9,15,16,25,28]
private noncomputable def box325 : List (Fin 30) := [3,6,12,14,16,22,28]
private noncomputable def box326 : List (Fin 30) := [2,4,8,16,22,26,29]
private noncomputable def box327 : List (Fin 30) := [2,8,10,12,16,27,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(360,box319),(210,box15),(60,box320),(30,box321),(60,box322),(60,box323),(30,box324),(30,box325),(30,box326),(30,box327)] [] 210
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box328 : List (Fin 30) := [0,9,14,15,20,24,26]
private noncomputable def pos50 := box328 :: pos48
private noncomputable def neg50 := box328 :: seedNeg
private noncomputable def mask50 := fullMask 1 box328 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box328 ||| a) eq48
private noncomputable def box329 : List (Fin 30) := [2,4,6,11,16,22,27]
private noncomputable def pos51 := box329 :: pos48
private noncomputable def neg51 := box329 :: neg50
private noncomputable def mask51 := fullMask 1 box329 ||| mask48
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box329 ||| a) eq48
private noncomputable def box330 : List (Fin 30) := [1,7,13,17,19,23,29]
private noncomputable def box331 : List (Fin 30) := [1,6,10,17,21,25,29]
private noncomputable def box332 : List (Fin 30) := [3,8,9,13,19,21,28]
private noncomputable def box333 : List (Fin 30) := [1,9,12,13,21,25,29]
private noncomputable def box334 : List (Fin 30) := [5,8,10,16,19,20,25]
private noncomputable def box335 : List (Fin 30) := [5,7,10,16,18,21,25]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(360,box329),(120,box330),(210,box328),(30,box331),(60,box332),(60,box333),(30,box334),(30,box335)] [] 210
private theorem checked52 : leaf52.checkCount tally 6 475020 mask48 pos48 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos48 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq48 checked52
private noncomputable def box336 : List (Fin 30) := [1,5,7,10,19,23,25]
private noncomputable def pos53 := box336 :: pos51
private noncomputable def neg53 := box336 :: neg50
private noncomputable def mask53 := fullMask 1 box336 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box336 ||| a) eq51
private noncomputable def box337 : List (Fin 30) := [3,4,8,16,18,28,29]
private noncomputable def box338 : List (Fin 30) := [2,4,13,16,17,27,29]
private noncomputable def box339 : List (Fin 30) := [3,8,10,12,17,22,28]
private noncomputable def box340 : List (Fin 30) := [2,4,13,17,21,22,29]
private noncomputable def box341 : List (Fin 30) := [3,6,11,15,16,22,28]
private noncomputable def box342 : List (Fin 30) := [2,6,12,15,18,22,28]
private noncomputable def box343 : List (Fin 30) := [3,6,11,13,18,20,29]
private noncomputable def box344 : List (Fin 30) := [4,6,8,13,20,22,28]
private noncomputable def box345 : List (Fin 30) := [4,6,11,12,18,21,28]
private noncomputable def box346 : List (Fin 30) := [4,7,8,13,18,22,28]
private noncomputable def box347 : List (Fin 30) := [3,8,11,13,18,22,26]
private noncomputable def box348 : List (Fin 30) := [3,6,11,16,18,22,26]
private noncomputable def box349 : List (Fin 30) := [2,8,12,15,18,22,27]
private noncomputable def box350 : List (Fin 30) := [3,8,10,15,17,21,27]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(750,box336),(630,box328),(90,box337),(240,box338),(210,box339),(120,box340),(30,box341),(120,box342),(180,box343),(30,box344),(120,box345),(30,box346),(30,box347),(30,box348),(30,box349),(60,box350)] [] 630
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box351 : List (Fin 30) := [1,3,5,12,19,25,28]
private noncomputable def pos55 := box351 :: pos53
private noncomputable def neg55 := box351 :: neg50
private noncomputable def mask55 : Nat := unionDigits% 30 1 1 seedMask [0,5,10,14,21,25,29] [1,6,9,12,16,19,22] [1,3,6,9,17,24,28] [3,4,6,9,15,19,25] [1,5,7,13,17,21,24] [2,4,6,11,16,22,27] [1,5,7,10,19,23,25] [1,3,5,12,19,25,28]
private theorem cached55 : fullMask 1 box351 ||| mask53 = mask55 := by decide +kernel
private theorem eq55 : fullUnion 1 pos55 = mask55 := (congrArg (fun a => fullMask 1 box351 ||| a) eq53).trans cached55
private noncomputable def box352 : List (Fin 30) := [2,7,9,15,18,22,29]
private noncomputable def box353 : List (Fin 30) := [4,6,8,15,17,21,29]
private noncomputable def box354 : List (Fin 30) := [6,7,8,11,17,23,29]
private noncomputable def box355 : List (Fin 30) := [4,7,11,13,16,21,27]
private noncomputable def box356 : List (Fin 30) := [4,7,9,13,17,22,27]
private noncomputable def box357 : List (Fin 30) := [4,8,11,16,17,23,24]
private noncomputable def box358 : List (Fin 30) := [2,8,11,13,17,22,29]
private noncomputable def box359 : List (Fin 30) := [4,7,11,13,18,21,26]
private noncomputable def box360 : List (Fin 30) := [4,6,10,13,18,22,27]
private noncomputable def box361 : List (Fin 30) := [2,7,11,15,18,23,27]
private noncomputable def box362 : List (Fin 30) := [2,6,10,13,21,22,29]
private noncomputable def box363 : List (Fin 30) := [2,8,10,16,20,23,26]
private noncomputable def box364 : List (Fin 30) := [6,8,10,15,17,22,24]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(30,box352),(210,box351),(150,box328),(60,box15),(60,box353),(30,box354),(30,box355),(30,box356),(30,box357),(30,box358),(30,box359),(30,box360),(60,box361),(60,box362),(30,box363),(30,box364)] [] 210
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box365 : List (Fin 30) := [3,6,7,11,16,18,22]
private noncomputable def pos57 := box365 :: pos55
private noncomputable def neg57 := box365 :: neg50
private noncomputable def mask57 := fullMask 1 box365 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box365 ||| a) eq55
private noncomputable def box366 : List (Fin 30) := [2,7,8,13,21,27,28]
private noncomputable def box367 : List (Fin 30) := [2,4,13,17,21,26,27]
private noncomputable def box368 : List (Fin 30) := [1,4,10,19,21,28,29]
private noncomputable def box369 : List (Fin 30) := [1,4,10,16,24,27,29]
private noncomputable def box370 : List (Fin 30) := [2,5,10,13,23,25,28]
private noncomputable def box371 : List (Fin 30) := [1,5,11,17,21,25,29]
private noncomputable def box372 : List (Fin 30) := [1,5,12,17,19,26,29]
private noncomputable def box373 : List (Fin 30) := [2,8,12,13,19,23,27]
private noncomputable def box374 : List (Fin 30) := [1,4,11,18,21,27,29]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(30,box366),(210,box328),(270,box365),(30,box367),(60,box368),(30,box369),(120,box370),(60,box371),(30,box372),(30,box373),(30,box374)] [] 210
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box375 : List (Fin 30) := [2,4,7,10,18,22,27]
private noncomputable def pos59 := box375 :: pos57
private noncomputable def neg59 := box375 :: neg50
private noncomputable def mask59 := fullMask 1 box375 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box375 ||| a) eq57
private noncomputable def box376 : List (Fin 30) := [1,6,12,15,19,25,29]
private noncomputable def box377 : List (Fin 30) := [5,6,11,13,16,20,28]
private noncomputable def box378 : List (Fin 30) := [3,6,10,13,17,21,29]
private noncomputable def box379 : List (Fin 30) := [1,5,11,16,21,25,29]
private noncomputable def box380 : List (Fin 30) := [1,8,13,17,19,23,28]
private noncomputable def box381 : List (Fin 30) := [6,8,11,13,17,20,25]
private noncomputable def box382 : List (Fin 30) := [3,7,12,15,17,23,25]
private noncomputable def box383 : List (Fin 30) := [3,6,12,13,17,23,27]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(210,box328),(300,box375),(60,box376),(30,box377),(60,box378),(90,box379),(60,box380),(30,box381),(30,box382),(30,box383)] [] 210
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box384 : List (Fin 30) := [0,1,5,14,24,28,29]
private noncomputable def pos61 := box384 :: pos59
private noncomputable def neg61 := box384 :: neg50
private noncomputable def mask61 := fullMask 1 box384 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box384 ||| a) eq59
private noncomputable def box385 : List (Fin 30) := [4,8,12,16,18,22,23]
private noncomputable def box386 : List (Fin 30) := [4,6,10,12,19,22,27]
private noncomputable def box387 : List (Fin 30) := [4,9,10,13,17,22,25]
private noncomputable def box388 : List (Fin 30) := [4,6,11,13,17,21,27]
private noncomputable def box389 : List (Fin 30) := [3,7,10,13,19,21,27]
private noncomputable def box390 : List (Fin 30) := [3,6,11,13,17,23,27]
private noncomputable def box391 : List (Fin 30) := [2,7,11,15,18,22,27]
private noncomputable def box392 : List (Fin 30) := [2,9,12,15,20,22,25]
private noncomputable def box393 : List (Fin 30) := [4,8,10,13,18,22,25]
private noncomputable def box394 : List (Fin 30) := [3,6,10,16,20,23,25]
private noncomputable def box395 : List (Fin 30) := [3,8,10,16,19,21,25]
private noncomputable def box396 : List (Fin 30) := [2,6,12,17,19,23,26]
private noncomputable def box397 : List (Fin 30) := [4,8,9,13,17,21,27]
private noncomputable def box398 : List (Fin 30) := [6,8,11,12,17,20,26]
private noncomputable def box399 : List (Fin 30) := [4,8,12,13,17,21,25]
private noncomputable def box400 : List (Fin 30) := [4,7,11,13,19,21,25]
private noncomputable def box401 : List (Fin 30) := [6,9,12,14,18,20,23]
private noncomputable def box402 : List (Fin 30) := [4,7,10,15,17,20,26]
private noncomputable def box403 : List (Fin 30) := [3,6,9,15,20,23,26]
private noncomputable def box404 : List (Fin 30) := [4,7,9,12,20,23,26]
private noncomputable def box405 : List (Fin 30) := [2,9,11,16,19,21,26]
private noncomputable def box406 : List (Fin 30) := [3,7,11,16,18,20,26]
private noncomputable def box407 : List (Fin 30) := [2,7,12,16,19,22,26]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(3360,box384),(90,box385),(180,box386),(30,box387),(30,box388),(180,box389),(870,box390),(1200,box391),(390,box392),(810,box393),(510,box394),(1080,box395),(480,box396),(900,box397),(90,box398),(390,box399),(150,box400),(870,box401),(570,box402),(330,box403),(210,box404),(630,box405),(390,box406),(660,box407)] [] 3360
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box408 : List (Fin 30) := [1,4,7,16,18,22,27]
private noncomputable def pos63 := box408 :: pos61
private noncomputable def neg63 := box408 :: neg50
private noncomputable def mask63 := fullMask 1 box408 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box408 ||| a) eq61
private noncomputable def box409 : List (Fin 30) := [3,5,10,13,19,21,29]
private noncomputable def box410 : List (Fin 30) := [2,6,10,13,20,23,28]
private noncomputable def box411 : List (Fin 30) := [3,5,10,12,19,24,28]
private noncomputable def box412 : List (Fin 30) := [3,6,8,12,20,25,28]
private noncomputable def box413 : List (Fin 30) := [5,8,11,12,18,21,25]
private noncomputable def box414 : List (Fin 30) := [2,7,8,12,20,25,29]
private noncomputable def box415 : List (Fin 30) := [2,6,10,13,17,23,29]
private noncomputable def box416 : List (Fin 30) := [3,8,10,11,17,24,28]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(210,box328),(240,box408),(60,box409),(30,box410),(60,box411),(30,box412),(30,box208),(60,box413),(30,box414),(120,box415),(30,box416)] [] 210
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box417 : List (Fin 30) := [0,1,15,19,22,24,27]
private noncomputable def pos65 := box417 :: pos63
private noncomputable def neg65 := box417 :: neg50
private noncomputable def mask65 := fullMask 1 box417 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box417 ||| a) eq63
private noncomputable def box418 : List (Fin 30) := [4,8,9,11,17,20,29]
private noncomputable def box419 : List (Fin 30) := [3,5,11,14,16,23,28]
private noncomputable def box420 : List (Fin 30) := [2,5,10,16,17,23,29]
private noncomputable def box421 : List (Fin 30) := [2,5,9,13,20,24,29]
private noncomputable def box422 : List (Fin 30) := [3,6,9,12,18,21,29]
private noncomputable def box423 : List (Fin 30) := [4,6,9,13,18,23,26]
private noncomputable def box424 : List (Fin 30) := [3,5,8,12,18,25,29]
private noncomputable def box425 : List (Fin 30) := [2,5,8,14,20,25,29]
private noncomputable def box426 : List (Fin 30) := [4,8,11,13,16,20,26]
private noncomputable def box427 : List (Fin 30) := [5,8,10,13,16,21,25]
private noncomputable def box428 : List (Fin 30) := [5,8,10,12,17,20,26]
private noncomputable def box429 : List (Fin 30) := [2,7,10,14,17,23,28]
private noncomputable def box430 : List (Fin 30) := [3,7,10,14,16,20,28]
private noncomputable def box431 : List (Fin 30) := [4,7,11,13,17,21,25]
private noncomputable def box432 : List (Fin 30) := [2,6,9,14,18,25,28]
private noncomputable def box433 : List (Fin 30) := [5,7,10,11,16,21,28]
private noncomputable def box434 : List (Fin 30) := [2,6,11,13,16,23,29]
private noncomputable def box435 : List (Fin 30) := [3,7,11,14,17,21,26]
private noncomputable def box436 : List (Fin 30) := [3,8,11,13,17,21,26]
private noncomputable def box437 : List (Fin 30) := [2,5,10,12,18,26,29]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(11940,box417),(240,box418),(270,box419),(60,box420),(90,box421),(2700,box422),(3360,box423),(1530,box424),(2970,box425),(810,box426),(390,box427),(2790,box428),(1260,box429),(3600,box430),(3750,box431),(1770,box432),(2340,box182),(1260,box433),(1770,box434),(630,box435),(1770,box436),(1140,box437)] [(1440,box6)] 10500
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box438 : List (Fin 30) := [1,4,7,12,19,22,29]
private noncomputable def pos67 := box438 :: pos65
private noncomputable def neg67 := box438 :: neg50
private noncomputable def mask67 := fullMask 1 box438 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box438 ||| a) eq65
private noncomputable def box439 : List (Fin 30) := [3,8,10,14,16,21,27]
private noncomputable def box440 : List (Fin 30) := [2,6,11,16,17,24,27]
private noncomputable def box441 : List (Fin 30) := [3,6,11,16,18,22,25]
private noncomputable def box442 : List (Fin 30) := [3,5,8,16,18,24,28]
private noncomputable def box443 : List (Fin 30) := [3,6,10,13,17,21,28]
private noncomputable def box444 : List (Fin 30) := [3,8,10,11,17,23,28]
private noncomputable def box445 : List (Fin 30) := [2,6,10,13,21,24,27]
private noncomputable def box446 : List (Fin 30) := [2,5,10,17,21,23,27]
private noncomputable def box447 : List (Fin 30) := [3,7,8,16,18,23,27]
private noncomputable def box448 : List (Fin 30) := [5,8,11,13,17,18,27]
private noncomputable def box449 : List (Fin 30) := [5,7,11,13,16,21,25]
private noncomputable def box450 : List (Fin 30) := [2,6,11,13,18,23,28]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(420,box438),(30,box439),(420,box328),(60,box440),(60,box441),(150,box442),(90,box443),(60,box444),(90,box445),(150,box446),(30,box447),(60,box448),(60,box449),(120,box450)] [] 420
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box451 : List (Fin 30) := [3,4,8,12,16,21,23]
private noncomputable def pos69 := box451 :: pos67
private noncomputable def neg69 := box451 :: neg50
private noncomputable def mask69 := fullMask 1 box451 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box451 ||| a) eq67
private noncomputable def box452 : List (Fin 30) := [2,5,11,13,20,22,29]
private noncomputable def box453 : List (Fin 30) := [2,6,7,17,19,25,29]
private noncomputable def box454 : List (Fin 30) := [1,7,10,13,18,28,29]
private noncomputable def box455 : List (Fin 30) := [1,7,11,16,19,24,28]
private noncomputable def box456 : List (Fin 30) := [2,6,10,14,18,22,28]
private noncomputable def box457 : List (Fin 30) := [2,6,11,15,18,22,27]
private noncomputable def box458 : List (Fin 30) := [2,6,10,13,19,24,27]
private noncomputable def box459 : List (Fin 30) := [1,5,11,18,21,25,28]
private noncomputable def box460 : List (Fin 30) := [1,5,10,17,21,27,28]
private noncomputable def box461 : List (Fin 30) := [1,5,11,17,18,27,29]
private noncomputable def box462 : List (Fin 30) := [4,6,7,11,18,26,29]
private noncomputable def box463 : List (Fin 30) := [0,7,15,19,22,27,29]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(30,box452),(180,box328),(240,box451),(30,box453),(60,box454),(60,box455),(30,box456),(30,box457),(90,box458),(30,box459),(30,box460),(30,box461),(30,box462),(30,box463)] [] 210
private theorem checked70 : leaf70.checkCount tally 6 475020 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box464 : List (Fin 30) := [2,5,6,10,16,21,29]
private noncomputable def pos71 := box464 :: pos69
private noncomputable def neg71 := box464 :: neg50
private noncomputable def mask71 : Nat := unionDigits% 30 1 1 mask55 [3,6,7,11,16,18,22] [2,4,7,10,18,22,27] [0,1,5,14,24,28,29] [1,4,7,16,18,22,27] [0,1,15,19,22,24,27] [1,4,7,12,19,22,29] [3,4,8,12,16,21,23] [2,5,6,10,16,21,29]
private theorem cached71 : fullMask 1 box464 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box464 ||| a) eq69).trans cached71
private noncomputable def box465 : List (Fin 30) := [1,8,13,15,18,23,28]
private noncomputable def box466 : List (Fin 30) := [3,7,8,12,21,22,28]
private noncomputable def box467 : List (Fin 30) := [3,7,8,13,19,23,27]
private noncomputable def box468 : List (Fin 30) := [1,4,13,18,22,25,28]
private noncomputable def box469 : List (Fin 30) := [1,4,12,18,23,25,28]
private noncomputable def box470 : List (Fin 30) := [4,7,11,12,18,19,27]
private noncomputable def box471 : List (Fin 30) := [4,7,8,17,19,22,25]
private noncomputable def box472 : List (Fin 30) := [3,7,8,14,17,22,28]
private noncomputable def box473 : List (Fin 30) := [1,7,11,17,21,23,27]
private noncomputable def box474 : List (Fin 30) := [3,8,12,13,17,21,25]
private noncomputable def box475 : List (Fin 30) := [3,7,10,13,19,22,25]
private noncomputable def box476 : List (Fin 30) := [3,8,11,13,17,19,27]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(420,box328),(420,box464),(30,box465),(60,box466),(60,box467),(60,box468),(240,box469),(90,box470),(30,box471),(30,box472),(90,box473),(30,box474),(60,box475),(180,box476)] [] 420
private theorem checked72 : leaf72.checkCount tally 6 475020 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box477 : List (Fin 30) := [0,1,14,19,22,26,29]
private noncomputable def pos73 := box477 :: pos71
private noncomputable def neg73 := box477 :: neg50
private noncomputable def mask73 := fullMask 1 box477 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box477 ||| a) eq71
private noncomputable def box478 : List (Fin 30) := [4,7,9,12,16,21,27]
private noncomputable def box479 : List (Fin 30) := [3,8,10,15,18,21,24]
private noncomputable def box480 : List (Fin 30) := [3,7,10,15,17,21,25]
private noncomputable def box481 : List (Fin 30) := [2,6,9,14,18,23,28]
private noncomputable def box482 : List (Fin 30) := [3,5,11,13,16,23,28]
private noncomputable def box483 : List (Fin 30) := [2,6,11,13,17,24,27]
private noncomputable def box484 : List (Fin 30) := [2,6,10,13,17,23,28]
private noncomputable def box485 : List (Fin 30) := [2,7,11,13,17,21,28]
private noncomputable def box486 : List (Fin 30) := [4,6,9,15,18,21,25]
private noncomputable def box487 : List (Fin 30) := [4,7,9,11,16,23,27]
private noncomputable def box488 : List (Fin 30) := [2,5,8,16,20,24,28]
private noncomputable def box489 : List (Fin 30) := [3,6,11,15,16,20,27]
private noncomputable def box490 : List (Fin 30) := [3,6,9,12,16,24,28]
private noncomputable def box491 : List (Fin 30) := [5,8,11,12,15,21,25]
private noncomputable def box492 : List (Fin 30) := [4,7,10,13,17,20,25]
private noncomputable def box493 : List (Fin 30) := [2,5,11,15,18,24,27]
private noncomputable def box494 : List (Fin 30) := [2,5,10,15,17,24,28]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(840,box477),(180,box478),(240,box479),(60,box480),(30,box481),(90,box482),(30,box483),(240,box484),(30,box485),(90,box486),(120,box487),(360,box488),(30,box489),(360,box253),(60,box490),(240,box491),(450,box492),(120,box493),(30,box494)] [] 840
private theorem checked74 : leaf74.checkCount tally 6 475020 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box495 : List (Fin 30) := [1,4,11,16,19,22,25]
private noncomputable def pos75 := box495 :: pos73
private noncomputable def neg75 := box495 :: neg50
private noncomputable def mask75 := fullMask 1 box495 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box495 ||| a) eq73
private noncomputable def box496 : List (Fin 30) := [3,5,10,13,17,21,29]
private noncomputable def box497 : List (Fin 30) := [3,6,7,12,19,27,28]
private noncomputable def box498 : List (Fin 30) := [2,7,8,12,21,24,28]
private noncomputable def box499 : List (Fin 30) := [0,7,13,18,23,27,29]
private noncomputable def box500 : List (Fin 30) := [2,6,8,12,17,27,29]
private noncomputable def box501 : List (Fin 30) := [2,6,9,15,18,23,27]
private noncomputable def box502 : List (Fin 30) := [2,5,10,14,18,23,28]
private noncomputable def box503 : List (Fin 30) := [3,6,8,12,17,24,28]
private noncomputable def box504 : List (Fin 30) := [3,7,8,12,18,21,29]
private noncomputable def box505 : List (Fin 30) := [2,5,8,13,21,26,28]
private noncomputable def box506 : List (Fin 30) := [4,5,7,13,18,26,28]
private noncomputable def box507 : List (Fin 30) := [3,5,7,10,23,27,29]
private noncomputable def box508 : List (Fin 30) := [3,5,10,14,18,21,27]
private noncomputable def box509 : List (Fin 30) := [5,6,8,12,17,23,27]
private noncomputable def box510 : List (Fin 30) := [5,6,9,12,17,20,27]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(540,box328),(60,box496),(630,box495),(30,box497),(60,box498),(90,box499),(90,box500),(30,box501),(30,box502),(330,box484),(30,box503),(300,box504),(90,box505),(60,box506),(90,box507),(120,box508),(60,box509),(60,box510)] [] 630
private theorem checked76 : leaf76.checkCount tally 6 475020 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box511 : List (Fin 30) := [4,7,10,12,13,18,22]
private noncomputable def pos77 := box511 :: pos75
private noncomputable def neg77 := box511 :: neg50
private noncomputable def mask77 := fullMask 1 box511 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box511 ||| a) eq75
private noncomputable def box512 : List (Fin 30) := [1,5,8,15,23,25,29]
private noncomputable def box513 : List (Fin 30) := [2,5,8,17,19,23,28]
private noncomputable def box514 : List (Fin 30) := [2,5,8,15,17,24,29]
private noncomputable def box515 : List (Fin 30) := [3,5,6,15,21,25,28]
private noncomputable def box516 : List (Fin 30) := [3,6,8,14,17,22,27]
private noncomputable def box517 : List (Fin 30) := [3,6,11,15,17,20,25]
private noncomputable def box518 : List (Fin 30) := [1,3,8,19,23,27,29]
private noncomputable def box519 : List (Fin 30) := [1,3,12,15,21,27,29]
private noncomputable def box520 : List (Fin 30) := [0,6,11,17,25,28,29]
private noncomputable def box521 : List (Fin 30) := [2,6,11,13,17,21,28]
private noncomputable def box522 : List (Fin 30) := [2,6,10,11,20,25,27]
private noncomputable def box523 : List (Fin 30) := [0,5,11,20,25,27,29]
private noncomputable def box524 : List (Fin 30) := [0,6,11,18,23,28,29]
private noncomputable def box525 : List (Fin 30) := [1,6,11,16,20,25,27]
private noncomputable def box526 : List (Fin 30) := [2,5,11,17,19,21,27]
private noncomputable def box527 : List (Fin 30) := [2,6,8,11,17,26,29]
private noncomputable def box528 : List (Fin 30) := [2,6,7,12,20,25,29]
private noncomputable def box529 : List (Fin 30) := [2,4,7,17,21,26,28]
private noncomputable def box530 : List (Fin 30) := [2,5,7,16,18,25,29]
private noncomputable def box531 : List (Fin 30) := [2,5,11,15,17,22,28]
private noncomputable def box532 : List (Fin 30) := [1,3,9,16,23,27,29]
private noncomputable def box533 : List (Fin 30) := [1,3,12,18,21,25,29]
private noncomputable def box534 : List (Fin 30) := [1,6,8,14,21,25,29]
private noncomputable def box535 : List (Fin 30) := [1,6,11,15,19,24,28]
private noncomputable def box536 : List (Fin 30) := [2,4,11,16,17,25,28]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(7170,box328),(6990,box511),(660,box512),(2580,box513),(30,box514),(1950,box515),(30,box516),(1020,box517),(3420,box518),(300,box519),(120,box520),(780,box521),(510,box522),(240,box523),(240,box524),(1200,box525),(1200,box526),(480,box527),(300,box528),(120,box529),(360,box530),(750,box531),(870,box532),(180,box533),(570,box534),(570,box535),(660,box536)] [] 7770
private theorem checked78 : leaf78.checkCount tally 6 475020 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box537 : List (Fin 30) := [3,5,7,11,17,25,29]
private noncomputable def box538 : List (Fin 30) := [0,8,10,16,23,27,29]
private noncomputable def box539 : List (Fin 30) := [2,4,8,15,18,26,28]
private noncomputable def box540 : List (Fin 30) := [2,4,9,15,18,24,28]
private noncomputable def box541 : List (Fin 30) := [2,6,10,13,17,21,27]
private noncomputable def box542 : List (Fin 30) := [2,6,11,13,18,20,27]
private noncomputable def box543 : List (Fin 30) := [1,6,11,16,19,22,28]
private noncomputable def box544 : List (Fin 30) := [3,6,10,12,18,19,27]
private noncomputable def box545 : List (Fin 30) := [3,5,8,12,17,23,28]
private noncomputable def box546 : List (Fin 30) := [2,8,11,12,18,23,25]
private noncomputable def box547 : List (Fin 30) := [2,5,8,12,19,23,29]
private noncomputable def box548 : List (Fin 30) := [3,4,8,13,18,23,29]
private noncomputable def box549 : List (Fin 30) := [1,4,8,19,23,25,28]
private noncomputable def box550 : List (Fin 30) := [1,5,11,18,19,25,27]
private noncomputable def box551 : List (Fin 30) := [1,4,11,18,22,25,27]
private noncomputable def box552 : List (Fin 30) := [1,5,7,19,23,25,28]
private noncomputable def box553 : List (Fin 30) := [1,4,12,16,23,25,27]
private noncomputable def box554 : List (Fin 30) := [4,5,7,12,18,22,29]
private noncomputable def box555 : List (Fin 30) := [4,5,10,12,16,21,27]
private noncomputable def box556 : List (Fin 30) := [4,7,8,14,16,22,25]
private noncomputable def box557 : List (Fin 30) := [4,7,10,12,16,20,25]
private noncomputable def box558 : List (Fin 30) := [3,5,12,13,18,22,25]
private noncomputable def box559 : List (Fin 30) := [3,7,10,12,17,21,25]
private noncomputable def box560 : List (Fin 30) := [1,3,10,16,22,25,29]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(690,box537),(270,box538),(270,box539),(270,box540),(2670,box541),(1380,box542),(2910,box543),(90,box544),(5610,box328),(1140,box545),(60,box546),(1230,box547),(1800,box548),(540,box549),(360,box550),(480,box551),(750,box552),(90,box553),(1140,box554),(540,box555),(570,box556),(180,box557),(30,box558),(1380,box559),(750,box560)] [] 5880
private theorem checked79 : leaf79.checkCount tally 6 475020 mask77 pos77 neg50 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq77 checked79
private theorem ok77 : SignCertificate.Excludes 29 6 pos75 neg50 := SignCertificate.splitExcludes box511 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg50 := SignCertificate.splitExcludes box495 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 29 6 pos71 neg50 := SignCertificate.splitExcludes box477 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 29 6 pos69 neg50 := SignCertificate.splitExcludes box464 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg50 := SignCertificate.splitExcludes box451 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg50 := SignCertificate.splitExcludes box438 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg50 := SignCertificate.splitExcludes box417 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg50 := SignCertificate.splitExcludes box408 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg50 := SignCertificate.splitExcludes box384 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg50 := SignCertificate.splitExcludes box375 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg50 := SignCertificate.splitExcludes box365 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg50 := SignCertificate.splitExcludes box351 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg50 := SignCertificate.splitExcludes box336 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.splitExcludes box329 (by decide) ok53 ok52
private noncomputable def box561 : List (Fin 30) := [0,2,16,19,22,25,28]
private noncomputable def pos80 := box561 :: pos50
private noncomputable def neg80 := box561 :: seedNeg
private noncomputable def mask80 := fullMask 1 box561 ||| mask50
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box561 ||| a) eq50
private noncomputable def box562 : List (Fin 30) := [4,6,9,11,15,17,21]
private noncomputable def pos81 := box562 :: pos50
private noncomputable def neg81 := box562 :: neg80
private noncomputable def mask81 := fullMask 1 box562 ||| mask50
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box562 ||| a) eq50
private noncomputable def box563 : List (Fin 30) := [1,7,12,17,19,23,29]
private noncomputable def box564 : List (Fin 30) := [4,5,11,12,20,24,27]
private noncomputable def box565 : List (Fin 30) := [3,5,12,14,22,23,26]
private noncomputable def box566 : List (Fin 30) := [3,5,12,14,18,23,27]
private noncomputable def box567 : List (Fin 30) := [3,8,9,13,19,24,26]
private noncomputable def box568 : List (Fin 30) := [3,7,8,14,19,24,27]
private noncomputable def box569 : List (Fin 30) := [1,8,10,18,24,26,27]
private noncomputable def box570 : List (Fin 30) := [1,7,10,13,23,26,29]
private noncomputable def box571 : List (Fin 30) := [1,5,10,14,24,27,29]
private noncomputable def box572 : List (Fin 30) := [3,5,8,13,17,26,29]
private noncomputable def box573 : List (Fin 30) := [1,8,11,13,20,26,29]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(210,box563),(2310,box561),(2880,box562),(90,box564),(210,box565),(720,box566),(390,box567),(870,box568),(120,box569),(720,box570),(510,box571),(120,box572),(750,box573)] [] 2310
private theorem checked82 : leaf82.checkCount tally 6 475020 mask50 pos50 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos50 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq50 checked82
private noncomputable def box574 : List (Fin 30) := [1,6,8,11,15,21,29]
private noncomputable def pos83 := box574 :: pos81
private noncomputable def neg83 := box574 :: neg80
private noncomputable def mask83 : Nat := unionDigits% 30 1 1 seedMask [0,5,10,14,21,25,29] [1,6,9,12,16,19,22] [1,3,6,9,17,24,28] [3,4,6,9,15,19,25] [1,5,7,13,17,21,24] [0,9,14,15,20,24,26] [4,6,9,11,15,17,21] [1,6,8,11,15,21,29]
private theorem cached83 : fullMask 1 box574 ||| mask81 = mask83 := by decide +kernel
private theorem eq83 : fullUnion 1 pos83 = mask83 := (congrArg (fun a => fullMask 1 box574 ||| a) eq81).trans cached83
private noncomputable def box575 : List (Fin 30) := [5,7,9,13,17,23,26]
private noncomputable def box576 : List (Fin 30) := [3,5,9,15,19,23,27]
private noncomputable def box577 : List (Fin 30) := [4,8,11,13,18,20,26]
private noncomputable def box578 : List (Fin 30) := [4,5,11,13,18,23,27]
private noncomputable def box579 : List (Fin 30) := [4,5,10,13,18,24,27]
private noncomputable def box580 : List (Fin 30) := [3,6,10,13,17,24,27]
private noncomputable def box581 : List (Fin 30) := [3,7,10,12,17,24,27]
private noncomputable def box582 : List (Fin 30) := [3,7,10,13,16,24,27]
private noncomputable def box583 : List (Fin 30) := [3,7,10,14,17,23,26]
private noncomputable def box584 : List (Fin 30) := [2,5,9,14,20,24,28]
private noncomputable def box585 : List (Fin 30) := [4,7,12,14,19,23,24]
private noncomputable def box586 : List (Fin 30) := [3,5,12,17,20,24,25]
private noncomputable def box587 : List (Fin 30) := [4,7,9,14,17,23,26]
private noncomputable def box588 : List (Fin 30) := [4,7,12,14,16,20,27]
private noncomputable def box589 : List (Fin 30) := [3,7,12,13,18,22,26]
private noncomputable def box590 : List (Fin 30) := [3,9,11,13,17,22,26]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(990,box561),(90,box575),(1260,box574),(180,box576),(270,box15),(390,box577),(60,box578),(390,box579),(30,box580),(180,box581),(30,box582),(360,box583),(270,box584),(90,box585),(270,box586),(210,box587),(60,box588),(60,box356),(150,box589),(60,box590)] [] 1260
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box591 : List (Fin 30) := [1,5,9,13,15,24,27]
private noncomputable def pos85 := box591 :: pos83
private noncomputable def neg85 := box591 :: neg80
private noncomputable def mask85 := fullMask 1 box591 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box591 ||| a) eq83
private noncomputable def box592 : List (Fin 30) := [3,7,10,14,18,21,26]
private noncomputable def box593 : List (Fin 30) := [3,8,10,12,18,23,26]
private noncomputable def box594 : List (Fin 30) := [4,8,11,17,19,22,23]
private noncomputable def box595 : List (Fin 30) := [5,7,8,12,17,21,29]
private noncomputable def box596 : List (Fin 30) := [2,6,8,14,19,23,29]
private noncomputable def box597 : List (Fin 30) := [4,6,9,12,17,21,29]
private noncomputable def box598 : List (Fin 30) := [4,6,7,12,20,23,29]
private noncomputable def box599 : List (Fin 30) := [4,7,11,14,17,20,26]
private noncomputable def box600 : List (Fin 30) := [4,8,11,14,16,20,26]
private noncomputable def box601 : List (Fin 30) := [4,7,8,11,18,23,29]
private noncomputable def box602 : List (Fin 30) := [4,6,11,12,17,20,29]
private noncomputable def box603 : List (Fin 30) := [3,6,11,12,17,21,29]
private noncomputable def box604 : List (Fin 30) := [3,6,11,17,20,21,25]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(180,box561),(210,box591),(90,box592),(60,box593),(30,box594),(30,box595),(30,box596),(30,box597),(30,box598),(30,box599),(30,box600),(30,box601),(30,box15),(30,box602),(30,box603),(30,box604)] [] 210
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box605 : List (Fin 30) := [1,8,10,12,15,23,26]
private noncomputable def pos87 := box605 :: pos85
private noncomputable def neg87 := box605 :: neg80
private noncomputable def mask87 := fullMask 1 box605 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box605 ||| a) eq85
private noncomputable def box606 : List (Fin 30) := [3,6,11,14,18,20,27]
private noncomputable def box607 : List (Fin 30) := [4,6,10,13,17,21,27]
private noncomputable def box608 : List (Fin 30) := [3,5,7,12,21,24,29]
private noncomputable def box609 : List (Fin 30) := [5,7,9,13,17,20,27]
private noncomputable def box610 : List (Fin 30) := [3,6,7,13,18,24,29]
private noncomputable def box611 : List (Fin 30) := [4,7,11,15,18,21,24]
private noncomputable def box612 : List (Fin 30) := [4,6,9,11,17,22,29]
private noncomputable def box613 : List (Fin 30) := [3,5,7,14,20,24,28]
private noncomputable def box614 : List (Fin 30) := [4,7,11,14,19,21,24]
private noncomputable def box615 : List (Fin 30) := [4,5,9,13,18,21,29]
private noncomputable def box616 : List (Fin 30) := [4,5,9,14,17,21,29]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(210,box561),(210,box605),(90,box606),(30,box607),(30,box608),(60,box609),(30,box222),(30,box610),(30,box611),(30,box612),(30,box613),(30,box614),(30,box615),(60,box616)] [] 210
private theorem checked88 : leaf88.checkCount tally 6 475020 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box617 : List (Fin 30) := [3,5,7,12,14,21,26]
private noncomputable def pos89 := box617 :: pos87
private noncomputable def neg89 := box617 :: neg80
private noncomputable def mask89 := fullMask 1 box617 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box617 ||| a) eq87
private noncomputable def box618 : List (Fin 30) := [1,7,10,15,20,24,29]
private noncomputable def box619 : List (Fin 30) := [1,9,11,15,18,24,29]
private noncomputable def box620 : List (Fin 30) := [2,9,11,15,18,20,27]
private noncomputable def box621 : List (Fin 30) := [4,9,11,13,17,20,25]
private noncomputable def box622 : List (Fin 30) := [4,6,10,17,19,20,25]
private noncomputable def box623 : List (Fin 30) := [4,8,10,17,18,20,24]
private noncomputable def box624 : List (Fin 30) := [6,9,10,11,16,19,29]
private noncomputable def box625 : List (Fin 30) := [2,5,10,13,18,23,29]
private noncomputable def box626 : List (Fin 30) := [2,6,10,13,19,22,28]
private noncomputable def box627 : List (Fin 30) := [1,9,11,17,22,23,27]
private noncomputable def box628 : List (Fin 30) := [1,10,11,17,20,24,27]
private noncomputable def box629 : List (Fin 30) := [4,6,8,11,18,23,28]
private noncomputable def leaf90 : SignCertificate.Tree 30 := .leaf [(480,box561),(1020,box617),(240,box618),(330,box619),(30,box620),(120,box621),(30,box622),(30,box623),(30,box624),(150,box15),(30,box625),(90,box626),(30,box627),(30,box628),(60,box629)] [] 630
private theorem checked90 : leaf90.checkCount tally 6 475020 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 29 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box630 : List (Fin 30) := [1,5,8,14,19,24,26]
private noncomputable def pos91 := box630 :: pos89
private noncomputable def neg91 := box630 :: neg80
private noncomputable def mask91 := fullMask 1 box630 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box630 ||| a) eq89
private noncomputable def box631 : List (Fin 30) := [2,6,11,13,17,21,29]
private noncomputable def box632 : List (Fin 30) := [2,7,10,13,17,21,29]
private noncomputable def box633 : List (Fin 30) := [3,7,10,13,16,21,28]
private noncomputable def box634 : List (Fin 30) := [3,6,9,13,17,21,29]
private noncomputable def box635 : List (Fin 30) := [3,6,10,12,18,21,28]
private noncomputable def box636 : List (Fin 30) := [4,6,9,12,17,23,27]
private noncomputable def box637 : List (Fin 30) := [3,7,10,15,18,21,25]
private noncomputable def box638 : List (Fin 30) := [4,7,11,13,18,20,25]
private noncomputable def box639 : List (Fin 30) := [3,9,11,13,16,18,29]
private noncomputable def box640 : List (Fin 30) := [4,7,9,13,15,20,29]
private noncomputable def box641 : List (Fin 30) := [3,6,11,12,15,23,29]
private noncomputable def box642 : List (Fin 30) := [4,7,9,11,15,23,29]
private noncomputable def box643 : List (Fin 30) := [3,7,10,12,15,22,29]
private noncomputable def box644 : List (Fin 30) := [3,7,9,13,17,22,27]
private noncomputable def box645 : List (Fin 30) := [4,7,11,12,16,21,27]
private noncomputable def box646 : List (Fin 30) := [4,9,11,13,17,18,27]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(450,box561),(180,box15),(630,box630),(150,box631),(30,box632),(90,box633),(30,box634),(90,box635),(270,box636),(90,box637),(90,box638),(60,box639),(30,box640),(90,box641),(90,box642),(150,box643),(30,box644),(30,box645),(120,box646)] [] 630
private theorem checked92 : leaf92.checkCount tally 6 475020 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box647 : List (Fin 30) := [5,7,9,12,13,20,24]
private noncomputable def pos93 := box647 :: pos91
private noncomputable def neg93 := box647 :: neg80
private noncomputable def mask93 := fullMask 1 box647 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box647 ||| a) eq91
private noncomputable def box648 : List (Fin 30) := [3,6,9,14,17,21,27]
private noncomputable def box649 : List (Fin 30) := [1,4,11,15,22,26,28]
private noncomputable def box650 : List (Fin 30) := [1,4,10,14,22,26,29]
private noncomputable def box651 : List (Fin 30) := [4,6,8,15,17,22,26]
private noncomputable def box652 : List (Fin 30) := [3,5,10,15,17,21,27]
private noncomputable def box653 : List (Fin 30) := [3,4,8,11,18,26,29]
private noncomputable def box654 : List (Fin 30) := [2,8,10,14,17,23,26]
private noncomputable def box655 : List (Fin 30) := [1,4,11,17,18,26,29]
private noncomputable def box656 : List (Fin 30) := [1,8,11,14,21,26,27]
private noncomputable def box657 : List (Fin 30) := [3,8,11,14,17,18,27]
private noncomputable def box658 : List (Fin 30) := [3,8,11,15,16,18,27]
private noncomputable def box659 : List (Fin 30) := [1,6,10,15,21,23,29]
private noncomputable def box660 : List (Fin 30) := [3,6,10,15,18,23,24]
private noncomputable def box661 : List (Fin 30) := [1,4,8,14,23,27,29]
private noncomputable def box662 : List (Fin 30) := [4,6,10,14,17,21,25]
private noncomputable def box663 : List (Fin 30) := [4,7,10,12,15,21,27]
private noncomputable def box664 : List (Fin 30) := [3,8,11,13,18,19,26]
private noncomputable def box665 : List (Fin 30) := [3,6,11,14,18,21,25]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(30,box648),(390,box561),(390,box647),(30,box649),(30,box650),(60,box651),(90,box652),(60,box653),(30,box654),(90,box655),(30,box656),(90,box657),(30,box658),(30,box15),(150,box659),(30,box660),(90,box661),(30,box662),(30,box663),(30,box664),(60,box665)] [] 420
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box666 : List (Fin 30) := [1,11,12,15,18,21,27]
private noncomputable def box667 : List (Fin 30) := [2,8,10,14,17,21,26]
private noncomputable def box668 : List (Fin 30) := [3,6,7,13,17,24,27]
private noncomputable def box669 : List (Fin 30) := [0,7,13,17,21,26,29]
private noncomputable def box670 : List (Fin 30) := [0,7,11,19,21,26,29]
private noncomputable def box671 : List (Fin 30) := [4,5,11,15,17,20,25]
private noncomputable def box672 : List (Fin 30) := [4,5,12,14,17,20,25]
private noncomputable def box673 : List (Fin 30) := [4,6,9,12,15,23,27]
private noncomputable def box674 : List (Fin 30) := [4,8,9,12,15,21,27]
private noncomputable def box675 : List (Fin 30) := [5,7,9,14,15,21,26]
private noncomputable def box676 : List (Fin 30) := [4,8,9,14,16,19,26]
private noncomputable def box677 : List (Fin 30) := [4,8,9,11,16,23,26]
private noncomputable def box678 : List (Fin 30) := [3,5,8,11,18,22,28]
private noncomputable def box679 : List (Fin 30) := [1,5,11,13,20,24,29]
private noncomputable def box680 : List (Fin 30) := [1,6,11,13,19,23,29]
private noncomputable def box681 : List (Fin 30) := [1,6,9,13,18,26,29]
private noncomputable def box682 : List (Fin 30) := [1,6,9,14,17,26,29]
private noncomputable def box683 : List (Fin 30) := [4,6,8,15,18,21,25]
private noncomputable def box684 : List (Fin 30) := [3,6,10,16,17,21,24]
private noncomputable def box685 : List (Fin 30) := [3,7,10,15,17,20,24]
private noncomputable def box686 : List (Fin 30) := [4,7,10,13,17,21,24]
private noncomputable def box687 : List (Fin 30) := [3,7,10,13,18,21,24]
private noncomputable def box688 : List (Fin 30) := [1,4,8,14,21,26,29]
private noncomputable def box689 : List (Fin 30) := [3,7,8,12,16,23,27]
private noncomputable def box690 : List (Fin 30) := [1,5,11,12,19,26,29]
private noncomputable def box691 : List (Fin 30) := [1,7,12,15,19,23,27]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(1680,box666),(10620,box667),(2280,box668),(390,box669),(2430,box670),(300,box671),(6990,box672),(18180,box673),(1470,box674),(3840,box675),(960,box676),(2430,box677),(7800,box15),(10620,box678),(29070,box561),(14850,box679),(3000,box680),(6450,box681),(6360,box682),(3330,box683),(90,box684),(9750,box685),(2910,box686),(9810,box687),(3120,box688),(7140,box689),(3090,box690),(1140,box691)] [] 39690
private theorem checked95 : leaf95.checkCount tally 6 475020 mask93 pos93 neg80 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg80 := SignCertificate.splitExcludes box647 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos89 neg80 := SignCertificate.splitExcludes box630 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg80 := SignCertificate.splitExcludes box617 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg80 := SignCertificate.splitExcludes box605 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg80 := SignCertificate.splitExcludes box591 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg80 := SignCertificate.splitExcludes box574 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos50 neg80 := SignCertificate.splitExcludes box562 (by decide) ok83 ok82
private noncomputable def box692 : List (Fin 30) := [1,5,7,11,15,17,29]
private noncomputable def pos96 := box692 :: pos80
private noncomputable def neg96 := box692 :: seedNeg
private noncomputable def mask96 : Nat := unionDigits% 30 1 1 seedMask [0,5,10,14,21,25,29] [1,6,9,12,16,19,22] [1,3,6,9,17,24,28] [3,4,6,9,15,19,25] [1,5,7,13,17,21,24] [0,9,14,15,20,24,26] [0,2,16,19,22,25,28] [1,5,7,11,15,17,29]
private theorem cached96 : fullMask 1 box692 ||| mask80 = mask96 := by decide +kernel
private theorem eq96 : fullUnion 1 pos96 = mask96 := (congrArg (fun a => fullMask 1 box692 ||| a) eq80).trans cached96
private noncomputable def box693 : List (Fin 30) := [3,8,9,16,21,22,25]
private noncomputable def box694 : List (Fin 30) := [3,8,9,12,21,24,26]
private noncomputable def box695 : List (Fin 30) := [2,4,12,16,19,24,28]
private noncomputable def box696 : List (Fin 30) := [2,6,8,13,22,25,28]
private noncomputable def box697 : List (Fin 30) := [4,6,9,13,19,23,26]
private noncomputable def box698 : List (Fin 30) := [3,6,9,16,20,22,26]
private noncomputable def box699 : List (Fin 30) := [3,4,12,19,21,24,26]
private noncomputable def box700 : List (Fin 30) := [3,6,11,13,20,22,26]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(210,box15),(210,box692),(60,box693),(60,box694),(120,box695),(90,box696),(60,box697),(30,box698),(30,box699),(30,box700)] [] 210
private theorem checked97 : leaf97.checkCount tally 6 475020 mask80 pos80 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos80 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq80 checked97
private noncomputable def box701 : List (Fin 30) := [2,5,7,13,15,19,22]
private noncomputable def pos98 := box701 :: pos96
private noncomputable def neg98 := box701 :: seedNeg
private noncomputable def mask98 := fullMask 1 box701 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box701 ||| a) eq96
private noncomputable def box702 : List (Fin 30) := [1,4,12,17,23,25,29]
private noncomputable def box703 : List (Fin 30) := [3,4,9,12,19,26,29]
private noncomputable def box704 : List (Fin 30) := [1,6,11,12,24,28,29]
private noncomputable def box705 : List (Fin 30) := [3,7,9,12,21,24,26]
private noncomputable def box706 : List (Fin 30) := [1,6,9,17,21,25,29]
private noncomputable def box707 : List (Fin 30) := [3,7,9,11,17,25,28]
private noncomputable def box708 : List (Fin 30) := [4,6,8,12,16,26,28]
private noncomputable def box709 : List (Fin 30) := [4,6,9,12,17,22,28]
private noncomputable def box710 : List (Fin 30) := [1,8,11,16,17,26,29]
private noncomputable def box711 : List (Fin 30) := [3,6,9,11,16,26,29]
private noncomputable def box712 : List (Fin 30) := [1,4,11,21,25,26,28]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(270,box701),(60,box702),(30,box703),(210,box15),(30,box704),(30,box705),(30,box706),(60,box707),(30,box708),(30,box709),(30,box710),(30,box711),(60,box712)] [] 210
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box713 : List (Fin 30) := [0,1,7,12,24,28,29]
private noncomputable def pos100 := box713 :: pos98
private noncomputable def neg100 := box713 :: seedNeg
private noncomputable def mask100 := fullMask 1 box713 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box713 ||| a) eq98
private noncomputable def box714 : List (Fin 30) := [2,6,13,17,19,22,26]
private noncomputable def box715 : List (Fin 30) := [3,5,12,17,18,22,26]
private noncomputable def box716 : List (Fin 30) := [3,6,9,15,19,21,27]
private noncomputable def box717 : List (Fin 30) := [5,8,9,14,18,21,25]
private noncomputable def box718 : List (Fin 30) := [3,9,11,16,19,20,25]
private noncomputable def box719 : List (Fin 30) := [5,11,14,15,17,20,23]
private noncomputable def box720 : List (Fin 30) := [2,6,10,14,20,23,27]
private noncomputable def box721 : List (Fin 30) := [3,6,11,16,18,23,25]
private noncomputable def box722 : List (Fin 30) := [2,6,9,16,20,23,27]
private noncomputable def box723 : List (Fin 30) := [2,5,13,16,20,22,27]
private noncomputable def box724 : List (Fin 30) := [4,8,12,16,19,21,23]
private noncomputable def box725 : List (Fin 30) := [3,5,10,15,18,22,27]
private noncomputable def box726 : List (Fin 30) := [3,8,11,16,17,20,26]
private noncomputable def box727 : List (Fin 30) := [4,8,10,14,17,21,25]
private noncomputable def box728 : List (Fin 30) := [2,6,13,15,19,23,26]
private noncomputable def box729 : List (Fin 30) := [2,9,11,14,19,22,26]
private noncomputable def box730 : List (Fin 30) := [4,6,11,13,18,21,26]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(60,box714),(840,box713),(60,box715),(60,box716),(30,box717),(90,box718),(30,box719),(30,box720),(120,box721),(180,box132),(210,box722),(120,box723),(210,box724),(420,box725),(90,box726),(90,box187),(420,box727),(240,box728),(180,box729),(120,box730)] [] 840
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box731 : List (Fin 30) := [2,4,6,8,16,21,28]
private noncomputable def pos102 := box731 :: pos100
private noncomputable def neg102 := box731 :: seedNeg
private noncomputable def mask102 := fullMask 1 box731 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box731 ||| a) eq100
private noncomputable def box732 : List (Fin 30) := [1,7,11,14,19,25,29]
private noncomputable def box733 : List (Fin 30) := [3,5,11,15,22,24,25]
private noncomputable def box734 : List (Fin 30) := [1,10,12,13,19,24,29]
private noncomputable def box735 : List (Fin 30) := [1,10,13,17,21,24,26]
private noncomputable def box736 : List (Fin 30) := [4,7,12,13,15,23,26]
private noncomputable def box737 : List (Fin 30) := [3,6,11,12,19,24,26]
private noncomputable def box738 : List (Fin 30) := [1,9,12,19,22,24,26]
private noncomputable def box739 : List (Fin 30) := [3,11,12,15,17,20,25]
private noncomputable def box740 : List (Fin 30) := [3,8,10,13,17,22,26]
private noncomputable def box741 : List (Fin 30) := [1,5,12,17,19,25,29]
private noncomputable def box742 : List (Fin 30) := [1,7,12,13,19,26,29]
private noncomputable def box743 : List (Fin 30) := [1,5,13,15,19,26,29]
private noncomputable def box744 : List (Fin 30) := [3,9,12,13,17,23,25]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(780,box732),(1890,box15),(2370,box731),(330,box733),(60,box734),(60,box735),(540,box736),(60,box737),(420,box738),(30,box739),(570,box740),(330,box741),(30,box742),(210,box743),(420,box744)] [] 1890
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box745 : List (Fin 30) := [2,6,8,11,15,19,25]
private noncomputable def pos104 := box745 :: pos102
private noncomputable def neg104 := box745 :: seedNeg
private noncomputable def mask104 := fullMask 1 box745 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box745 ||| a) eq102
private noncomputable def box746 : List (Fin 30) := [1,4,13,17,22,24,29]
private noncomputable def box747 : List (Fin 30) := [3,5,7,15,22,26,27]
private noncomputable def box748 : List (Fin 30) := [3,5,7,13,20,24,29]
private noncomputable def box749 : List (Fin 30) := [4,5,7,12,21,26,28]
private noncomputable def box750 : List (Fin 30) := [1,4,12,16,24,27,28]
private noncomputable def box751 : List (Fin 30) := [1,5,13,16,20,26,28]
private noncomputable def box752 : List (Fin 30) := [1,5,9,16,20,27,29]
private noncomputable def box753 : List (Fin 30) := [4,5,9,12,17,24,28]
private noncomputable def box754 : List (Fin 30) := [3,5,12,13,17,22,28]
private noncomputable def box755 : List (Fin 30) := [3,5,9,13,17,25,28]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(420,box15),(660,box745),(270,box746),(60,box747),(60,box748),(60,box749),(30,box750),(30,box751),(90,box752),(60,box753),(30,box754),(30,box755)] [] 420
private theorem checked105 : leaf105.checkCount tally 6 475020 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box756 : List (Fin 30) := [3,5,7,9,15,19,26]
private noncomputable def pos106 := box756 :: pos104
private noncomputable def neg106 := box756 :: seedNeg
private noncomputable def mask106 := fullMask 1 box756 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box756 ||| a) eq104
private noncomputable def box757 : List (Fin 30) := [2,8,11,13,17,22,28]
private noncomputable def box758 : List (Fin 30) := [1,4,12,16,21,25,29]
private noncomputable def box759 : List (Fin 30) := [1,4,12,17,22,24,29]
private noncomputable def box760 : List (Fin 30) := [1,6,13,14,23,24,28]
private noncomputable def box761 : List (Fin 30) := [2,6,11,16,22,24,25]
private noncomputable def box762 : List (Fin 30) := [1,6,11,13,21,25,29]
private noncomputable def box763 : List (Fin 30) := [2,6,8,13,20,23,29]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(210,box15),(270,box756),(120,box757),(120,box758),(30,box759),(30,box760),(60,box761),(30,box762),(30,box763)] [] 210
private theorem checked107 : leaf107.checkCount tally 6 475020 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box764 : List (Fin 30) := [0,8,14,17,19,22,28]
private noncomputable def pos108 := box764 :: pos106
private noncomputable def neg108 := box764 :: seedNeg
private noncomputable def mask108 := fullMask 1 box764 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box764 ||| a) eq106
private noncomputable def box765 : List (Fin 30) := [2,5,10,12,15,20,25]
private noncomputable def pos109 := box765 :: pos106
private noncomputable def neg109 := box765 :: neg108
private noncomputable def mask109 := fullMask 1 box765 ||| mask106
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box765 ||| a) eq106
private noncomputable def box766 : List (Fin 30) := [1,7,9,18,23,25,27]
private noncomputable def box767 : List (Fin 30) := [3,4,9,16,22,23,27]
private noncomputable def box768 : List (Fin 30) := [3,4,7,18,23,24,28]
private noncomputable def box769 : List (Fin 30) := [3,4,7,13,22,25,29]
private noncomputable def box770 : List (Fin 30) := [1,6,8,17,23,24,29]
private noncomputable def box771 : List (Fin 30) := [3,4,11,17,18,23,27]
private noncomputable def box772 : List (Fin 30) := [1,4,11,16,19,27,29]
private noncomputable def box773 : List (Fin 30) := [3,7,8,11,18,23,29]
private noncomputable def box774 : List (Fin 30) := [3,6,9,11,23,24,27]
private noncomputable def box775 : List (Fin 30) := [4,7,9,13,16,24,26]
private noncomputable def box776 : List (Fin 30) := [1,6,9,16,21,26,28]
private noncomputable def box777 : List (Fin 30) := [3,4,9,13,18,24,29]
private noncomputable def box778 : List (Fin 30) := [1,4,9,16,21,27,29]
private noncomputable def box779 : List (Fin 30) := [1,7,11,13,22,23,29]
private noncomputable def box780 : List (Fin 30) := [1,6,7,17,22,27,29]
private noncomputable def box781 : List (Fin 30) := [1,6,7,19,22,26,29]
private noncomputable def box782 : List (Fin 30) := [1,7,10,18,21,24,27]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(8430,box764),(1440,box15),(13740,box765),(600,box766),(120,box767),(840,box768),(600,box769),(1320,box770),(990,box771),(60,box772),(120,box773),(1290,box774),(2820,box775),(600,box776),(2040,box777),(2400,box778),(540,box779),(1410,box780),(1380,box781),(1560,box782)] [] 9870
private theorem checked110 : leaf110.checkCount tally 6 475020 mask106 pos106 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos106 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq106 checked110
private noncomputable def box783 : List (Fin 30) := [1,2,8,12,19,25,29]
private noncomputable def pos111 := box783 :: pos109
private noncomputable def neg111 := box783 :: neg108
private noncomputable def mask111 := fullMask 1 box783 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box783 ||| a) eq109
private noncomputable def box784 : List (Fin 30) := [3,6,10,15,19,21,26]
private noncomputable def box785 : List (Fin 30) := [5,7,11,14,16,22,24]
private noncomputable def box786 : List (Fin 30) := [4,6,10,13,16,24,26]
private noncomputable def box787 : List (Fin 30) := [3,6,10,13,17,22,27]
private noncomputable def box788 : List (Fin 30) := [4,5,10,15,18,22,26]
private noncomputable def box789 : List (Fin 30) := [4,5,10,13,17,23,27]
private noncomputable def box790 : List (Fin 30) := [4,5,9,13,21,23,26]
private noncomputable def box791 : List (Fin 30) := [4,6,10,11,16,23,28]
private noncomputable def box792 : List (Fin 30) := [4,7,10,11,15,23,28]
private noncomputable def box793 : List (Fin 30) := [4,6,9,11,18,24,27]
private noncomputable def box794 : List (Fin 30) := [4,6,11,15,16,21,26]
private noncomputable def box795 : List (Fin 30) := [3,5,10,13,20,24,26]
private noncomputable def box796 : List (Fin 30) := [3,5,7,16,21,24,27]
private noncomputable def box797 : List (Fin 30) := [3,6,11,13,18,21,27]
private noncomputable def box798 : List (Fin 30) := [3,7,9,13,18,23,26]
private noncomputable def box799 : List (Fin 30) := [4,6,7,13,18,23,28]
private noncomputable def box800 : List (Fin 30) := [3,5,11,16,17,24,26]
private noncomputable def box801 : List (Fin 30) := [3,5,10,14,17,24,27]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(2820,box764),(60,box784),(4200,box783),(1200,box785),(210,box786),(150,box787),(30,box788),(330,box789),(120,box790),(120,box791),(210,box792),(270,box793),(1380,box15),(1860,box794),(870,box795),(750,box796),(480,box797),(990,box798),(1050,box799),(60,box800),(840,box801)] [] 4200
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box802 : List (Fin 30) := [1,4,10,15,18,21,27]
private noncomputable def pos113 := box802 :: pos111
private noncomputable def neg113 := box802 :: neg108
private noncomputable def mask113 : Nat := unionDigits% 30 1 1 mask96 [2,5,7,13,15,19,22] [0,1,7,12,24,28,29] [2,4,6,8,16,21,28] [2,6,8,11,15,19,25] [3,5,7,9,15,19,26] [2,5,10,12,15,20,25] [1,2,8,12,19,25,29] [1,4,10,15,18,21,27]
private theorem cached113 : fullMask 1 box802 ||| mask111 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box802 ||| a) eq111).trans cached113
private noncomputable def box803 : List (Fin 30) := [2,5,8,12,20,25,29]
private noncomputable def box804 : List (Fin 30) := [3,6,11,13,16,24,26]
private noncomputable def box805 : List (Fin 30) := [3,6,7,12,16,26,29]
private noncomputable def box806 : List (Fin 30) := [4,5,7,11,21,23,29]
private noncomputable def box807 : List (Fin 30) := [2,6,7,13,20,24,29]
private noncomputable def box808 : List (Fin 30) := [2,7,11,13,20,22,26]
private noncomputable def box809 : List (Fin 30) := [2,6,9,16,20,23,26]
private noncomputable def box810 : List (Fin 30) := [3,7,9,12,23,24,25]
private noncomputable def box811 : List (Fin 30) := [5,7,10,13,15,23,25]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(120,box803),(210,box764),(210,box802),(120,box804),(30,box805),(30,box806),(30,box807),(30,box808),(30,box809),(60,box810),(30,box811)] [] 210
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box812 : List (Fin 30) := [1,4,10,15,21,24,27]
private noncomputable def pos115 := box812 :: pos113
private noncomputable def neg115 := box812 :: neg108
private noncomputable def mask115 := fullMask 1 box812 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box812 ||| a) eq113
private noncomputable def box813 : List (Fin 30) := [3,6,8,13,18,23,26]
private noncomputable def box814 : List (Fin 30) := [3,7,11,13,18,21,24]
private noncomputable def box815 : List (Fin 30) := [3,5,11,13,20,23,25]
private noncomputable def box816 : List (Fin 30) := [3,5,11,13,17,23,26]
private noncomputable def box817 : List (Fin 30) := [2,4,7,13,20,26,29]
private noncomputable def box818 : List (Fin 30) := [5,7,9,12,16,20,26]
private noncomputable def box819 : List (Fin 30) := [2,7,12,13,18,22,26]
private noncomputable def box820 : List (Fin 30) := [2,6,7,12,18,25,29]
private noncomputable def box821 : List (Fin 30) := [3,6,9,14,16,23,26]
private noncomputable def box822 : List (Fin 30) := [3,6,11,13,19,20,26]
private noncomputable def box823 : List (Fin 30) := [3,6,9,11,16,23,28]
private noncomputable def box824 : List (Fin 30) := [2,5,11,13,16,23,29]
private noncomputable def box825 : List (Fin 30) := [2,6,9,11,18,23,29]
private noncomputable def box826 : List (Fin 30) := [2,5,9,11,18,25,29]
private noncomputable def box827 : List (Fin 30) := [2,5,9,13,17,23,29]
private noncomputable def box828 : List (Fin 30) := [1,5,9,16,20,25,29]
private noncomputable def box829 : List (Fin 30) := [3,9,12,13,16,20,25]
private noncomputable def box830 : List (Fin 30) := [3,7,9,12,16,24,26]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(30,box15),(810,box764),(30,box813),(30,box814),(180,box815),(120,box816),(30,box817),(810,box812),(240,box818),(30,box819),(390,box820),(120,box821),(150,box822),(30,box823),(150,box824),(120,box825),(60,box826),(60,box827),(30,box828),(60,box829),(120,box830)] [] 840
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box831 : List (Fin 30) := [1,10,11,15,18,21,27]
private noncomputable def box832 : List (Fin 30) := [1,10,11,14,16,25,27]
private noncomputable def box833 : List (Fin 30) := [1,10,13,15,16,25,26]
private noncomputable def box834 : List (Fin 30) := [2,7,12,14,17,20,25]
private noncomputable def box835 : List (Fin 30) := [2,4,6,15,20,27,28]
private noncomputable def box836 : List (Fin 30) := [2,4,6,16,20,26,28]
private noncomputable def box837 : List (Fin 30) := [1,5,6,18,20,27,29]
private noncomputable def box838 : List (Fin 30) := [0,7,17,21,23,25,27]
private noncomputable def box839 : List (Fin 30) := [4,7,9,13,15,20,24]
private noncomputable def box840 : List (Fin 30) := [3,7,9,14,16,21,24]
private noncomputable def box841 : List (Fin 30) := [3,4,11,15,18,23,25]
private noncomputable def box842 : List (Fin 30) := [0,4,13,18,23,27,29]
private noncomputable def box843 : List (Fin 30) := [3,5,12,15,18,22,23]
private noncomputable def box844 : List (Fin 30) := [3,5,8,12,18,23,26]
private noncomputable def box845 : List (Fin 30) := [0,4,13,20,23,26,29]
private noncomputable def box846 : List (Fin 30) := [2,6,9,15,20,22,25]
private noncomputable def box847 : List (Fin 30) := [2,6,11,13,19,22,25]
private noncomputable def box848 : List (Fin 30) := [3,6,10,11,17,24,25]
private noncomputable def box849 : List (Fin 30) := [2,6,10,16,17,23,25]
private noncomputable def box850 : List (Fin 30) := [1,7,11,12,16,25,29]
private noncomputable def box851 : List (Fin 30) := [2,5,7,10,21,24,29]
private noncomputable def box852 : List (Fin 30) := [1,7,9,12,18,25,29]
private noncomputable def box853 : List (Fin 30) := [1,5,9,12,19,27,29]
private noncomputable def box854 : List (Fin 30) := [2,4,7,12,20,24,29]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(8910,box831),(1260,box832),(2760,box833),(60,box834),(4380,box835),(5040,box836),(570,box837),(990,box838),(7320,box839),(8100,box840),(270,box841),(2040,box842),(1830,box843),(11430,box844),(6390,box845),(150,box846),(7110,box847),(3990,box848),(4380,box849),(16200,box764),(4080,box850),(4320,box851),(570,box852),(7470,box853),(180,box854)] [] 25620
private theorem checked117 : leaf117.checkCount tally 6 475020 mask115 pos115 neg108 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq115 checked117
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg108 := SignCertificate.splitExcludes box812 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg108 := SignCertificate.splitExcludes box802 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg108 := SignCertificate.splitExcludes box783 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos106 neg108 := SignCertificate.splitExcludes box765 (by decide) ok111 ok110
private noncomputable def box855 : List (Fin 30) := [1,4,11,15,17,21,22]
private noncomputable def pos118 := box855 :: pos108
private noncomputable def neg118 := box855 :: seedNeg
private noncomputable def mask118 := fullMask 1 box855 ||| mask108
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box855 ||| a) eq108
private noncomputable def box856 : List (Fin 30) := [3,7,9,10,16,26,29]
private noncomputable def box857 : List (Fin 30) := [3,8,9,10,18,25,28]
private noncomputable def box858 : List (Fin 30) := [2,6,8,12,20,26,28]
private noncomputable def box859 : List (Fin 30) := [3,6,8,14,16,24,28]
private noncomputable def box860 : List (Fin 30) := [2,6,7,16,19,25,28]
private noncomputable def box861 : List (Fin 30) := [2,6,7,13,22,26,28]
private noncomputable def box862 : List (Fin 30) := [0,7,13,19,25,28,29]
private noncomputable def box863 : List (Fin 30) := [3,5,9,12,19,25,27]
private noncomputable def box864 : List (Fin 30) := [2,5,9,13,18,26,28]
private noncomputable def box865 : List (Fin 30) := [3,5,9,14,19,24,26]
private noncomputable def box866 : List (Fin 30) := [3,5,9,12,16,24,29]
private noncomputable def box867 : List (Fin 30) := [3,5,8,13,16,25,29]
private noncomputable def box868 : List (Fin 30) := [3,6,9,13,19,23,26]
private noncomputable def box869 : List (Fin 30) := [4,7,8,12,18,25,26]
private noncomputable def box870 : List (Fin 30) := [5,8,9,13,16,23,25]
private noncomputable def box871 : List (Fin 30) := [2,7,8,12,19,23,29]
private noncomputable def box872 : List (Fin 30) := [5,6,9,13,16,24,26]
private noncomputable def box873 : List (Fin 30) := [2,7,10,13,19,24,26]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(270,box856),(270,box857),(3780,box855),(3120,box15),(840,box858),(450,box859),(540,box860),(780,box861),(660,box862),(660,box863),(240,box864),(210,box865),(870,box866),(720,box867),(330,box868),(150,box869),(90,box870),(1260,box871),(840,box872),(120,box873)] [] 3780
private theorem checked119 : leaf119.checkCount tally 6 475020 mask108 pos108 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos108 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq108 checked119
private noncomputable def box874 : List (Fin 30) := [1,4,7,13,17,21,29]
private noncomputable def pos120 := box874 :: pos118
private noncomputable def neg120 := box874 :: seedNeg
private noncomputable def mask120 : Nat := unionDigits% 30 1 1 mask96 [2,5,7,13,15,19,22] [0,1,7,12,24,28,29] [2,4,6,8,16,21,28] [2,6,8,11,15,19,25] [3,5,7,9,15,19,26] [0,8,14,17,19,22,28] [1,4,11,15,17,21,22] [1,4,7,13,17,21,29]
private theorem cached120 : fullMask 1 box874 ||| mask118 = mask120 := by decide +kernel
private theorem eq120 : fullUnion 1 pos120 = mask120 := (congrArg (fun a => fullMask 1 box874 ||| a) eq118).trans cached120
private noncomputable def box875 : List (Fin 30) := [3,8,11,12,16,23,26]
private noncomputable def box876 : List (Fin 30) := [3,7,9,12,16,22,28]
private noncomputable def box877 : List (Fin 30) := [2,6,8,12,19,26,28]
private noncomputable def box878 : List (Fin 30) := [3,5,9,12,16,26,28]
private noncomputable def box879 : List (Fin 30) := [3,8,9,12,15,23,28]
private noncomputable def box880 : List (Fin 30) := [2,6,11,15,21,23,25]
private noncomputable def box881 : List (Fin 30) := [5,8,10,12,15,24,25]
private noncomputable def box882 : List (Fin 30) := [3,6,9,16,19,22,25]
private noncomputable def box883 : List (Fin 30) := [4,6,9,11,16,23,28]
private noncomputable def box884 : List (Fin 30) := [2,5,8,15,19,24,28]
private noncomputable def box885 : List (Fin 30) := [2,5,11,15,19,24,26]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(210,box15),(210,box874),(30,box875),(30,box876),(60,box877),(30,box878),(30,box879),(30,box880),(30,box881),(90,box882),(30,box883),(30,box884),(90,box885)] [] 210
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box886 : List (Fin 30) := [1,5,9,12,17,24,26]
private noncomputable def pos122 := box886 :: pos120
private noncomputable def neg122 := box886 :: seedNeg
private noncomputable def mask122 := fullMask 1 box886 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box886 ||| a) eq120
private noncomputable def box887 : List (Fin 30) := [2,4,11,14,19,22,29]
private noncomputable def box888 : List (Fin 30) := [3,6,7,14,20,22,28]
private noncomputable def box889 : List (Fin 30) := [4,7,8,15,16,20,28]
private noncomputable def box890 : List (Fin 30) := [4,6,11,15,16,21,25]
private noncomputable def box891 : List (Fin 30) := [2,4,8,13,20,25,29]
private noncomputable def box892 : List (Fin 30) := [3,6,8,13,16,22,29]
private noncomputable def box893 : List (Fin 30) := [3,6,8,11,19,25,27]
private noncomputable def box894 : List (Fin 30) := [3,4,7,16,19,25,28]
private noncomputable def box895 : List (Fin 30) := [2,6,7,15,19,25,28]
private noncomputable def box896 : List (Fin 30) := [3,7,11,14,16,22,25]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(210,box15),(60,box887),(210,box886),(30,box888),(30,box889),(30,box890),(60,box891),(90,box892),(30,box893),(30,box894),(30,box895),(60,box485),(30,box896)] [] 210
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box897 : List (Fin 30) := [1,4,7,9,15,28,29]
private noncomputable def pos124 := box897 :: pos122
private noncomputable def neg124 := box897 :: seedNeg
private noncomputable def mask124 := fullMask 1 box897 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box897 ||| a) eq122
private noncomputable def box898 : List (Fin 30) := [3,6,8,16,17,24,26]
private noncomputable def box899 : List (Fin 30) := [2,8,12,13,18,21,26]
private noncomputable def box900 : List (Fin 30) := [2,5,11,15,20,22,26]
private noncomputable def box901 : List (Fin 30) := [3,5,12,13,20,21,26]
private noncomputable def box902 : List (Fin 30) := [3,6,11,13,19,23,24]
private noncomputable def box903 : List (Fin 30) := [2,6,11,16,19,22,25]
private noncomputable def box904 : List (Fin 30) := [2,5,12,16,19,24,25]
private noncomputable def box905 : List (Fin 30) := [3,8,10,13,16,22,25]
private noncomputable def box906 : List (Fin 30) := [3,8,11,12,17,22,25]
private noncomputable def box907 : List (Fin 30) := [4,6,11,13,17,22,24]
private noncomputable def box908 : List (Fin 30) := [5,6,8,16,17,22,25]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(210,box15),(210,box897),(60,box898),(60,box899),(30,box900),(60,box901),(30,box902),(60,box903),(60,box904),(30,box905),(30,box906),(30,box907),(30,box908)] [] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box909 : List (Fin 30) := [1,2,11,15,19,25,28]
private noncomputable def pos126 := box909 :: pos124
private noncomputable def neg126 := box909 :: seedNeg
private noncomputable def mask126 := fullMask 1 box909 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box909 ||| a) eq124
private noncomputable def box910 : List (Fin 30) := [2,4,9,12,21,23,29]
private noncomputable def box911 : List (Fin 30) := [2,4,8,15,22,24,27]
private noncomputable def box912 : List (Fin 30) := [1,6,9,15,19,24,29]
private noncomputable def box913 : List (Fin 30) := [3,5,8,13,17,25,27]
private noncomputable def box914 : List (Fin 30) := [3,5,8,14,17,21,29]
private noncomputable def box915 : List (Fin 30) := [5,7,9,12,18,20,24]
private noncomputable def box916 : List (Fin 30) := [4,7,10,13,15,22,24]
private noncomputable def box917 : List (Fin 30) := [4,6,9,12,17,21,26]
private noncomputable def box918 : List (Fin 30) := [5,6,8,13,16,22,26]
private noncomputable def box919 : List (Fin 30) := [3,4,9,16,21,22,26]
private noncomputable def box920 : List (Fin 30) := [3,6,9,12,14,22,29]
private noncomputable def box921 : List (Fin 30) := [3,5,9,10,18,23,29]
private noncomputable def box922 : List (Fin 30) := [0,7,10,20,24,27,29]
private noncomputable def box923 : List (Fin 30) := [4,7,8,13,18,23,24]
private noncomputable def box924 : List (Fin 30) := [3,7,8,13,17,23,26]
private noncomputable def box925 : List (Fin 30) := [4,8,9,13,16,21,24]
private noncomputable def box926 : List (Fin 30) := [3,5,7,13,17,24,29]
private noncomputable def box927 : List (Fin 30) := [3,6,7,12,16,24,29]
private noncomputable def box928 : List (Fin 30) := [3,7,9,16,17,22,24]
private noncomputable def box929 : List (Fin 30) := [0,5,16,22,23,26,29]
private noncomputable def box930 : List (Fin 30) := [3,6,8,12,17,21,29]
private noncomputable def box931 : List (Fin 30) := [4,7,8,12,17,22,26]
private noncomputable def box932 : List (Fin 30) := [3,7,8,12,16,22,28]
private noncomputable def box933 : List (Fin 30) := [3,7,8,11,16,22,29]
private noncomputable def box934 : List (Fin 30) := [3,5,7,12,19,22,29]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(1110,box910),(2760,box911),(3870,box912),(78870,box909),(3870,box913),(5820,box914),(8370,box915),(6060,box916),(68730,box15),(32640,box917),(25110,box918),(9840,box919),(8190,box920),(570,box921),(7380,box922),(5070,box923),(630,box924),(17370,box925),(24630,box926),(6450,box927),(780,box928),(6630,box929),(6480,box930),(7890,box931),(3870,box932),(3870,box933),(7740,box934)] [] 82740
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box935 : List (Fin 30) := [0,4,12,19,24,27,29]
private noncomputable def pos128 := box935 :: pos126
private noncomputable def neg128 := box935 :: seedNeg
private noncomputable def mask128 := fullMask 1 box935 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box935 ||| a) eq126
private noncomputable def box936 : List (Fin 30) := [4,6,9,12,17,20,25]
private noncomputable def box937 : List (Fin 30) := [1,5,8,17,21,25,28]
private noncomputable def box938 : List (Fin 30) := [1,5,8,15,20,26,29]
private noncomputable def box939 : List (Fin 30) := [1,5,8,16,19,26,29]
private noncomputable def box940 : List (Fin 30) := [1,7,10,13,19,24,28]
private noncomputable def box941 : List (Fin 30) := [3,7,9,12,16,22,25]
private noncomputable def box942 : List (Fin 30) := [2,7,9,11,16,24,28]
private noncomputable def box943 : List (Fin 30) := [3,7,10,13,16,20,24]
private noncomputable def box944 : List (Fin 30) := [2,5,7,13,19,24,28]
private noncomputable def box945 : List (Fin 30) := [2,5,11,14,17,24,26]
private noncomputable def box946 : List (Fin 30) := [2,4,9,15,17,24,28]
private noncomputable def box947 : List (Fin 30) := [3,6,8,11,16,22,28]
private noncomputable def box948 : List (Fin 30) := [4,6,8,13,17,22,24]
private noncomputable def box949 : List (Fin 30) := [1,6,11,14,19,22,29]
private noncomputable def box950 : List (Fin 30) := [4,7,9,11,15,22,25]
private noncomputable def box951 : List (Fin 30) := [2,5,11,13,19,22,26]
private noncomputable def box952 : List (Fin 30) := [3,6,9,13,17,21,25]
private noncomputable def box953 : List (Fin 30) := [3,5,9,13,17,22,26]
private noncomputable def box954 : List (Fin 30) := [4,7,10,12,16,18,25]
private noncomputable def box955 : List (Fin 30) := [2,5,11,15,16,21,28]
private noncomputable def box956 : List (Fin 30) := [1,7,12,15,19,24,26]
private noncomputable def box957 : List (Fin 30) := [1,7,11,15,16,23,29]
private noncomputable def box958 : List (Fin 30) := [2,7,11,12,18,21,26]
private noncomputable def box959 : List (Fin 30) := [1,4,8,15,22,26,29]
private noncomputable def box960 : List (Fin 30) := [2,6,9,14,18,22,26]
private noncomputable def box961 : List (Fin 30) := [2,5,8,12,19,23,28]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(540,box936),(4680,box15),(660,box937),(300,box938),(420,box939),(30,box940),(630,box941),(630,box942),(780,box943),(1080,box944),(630,box945),(330,box946),(1020,box947),(270,box948),(870,box949),(180,box950),(270,box951),(1620,box935),(3480,box952),(390,box953),(810,box954),(1470,box955),(930,box956),(540,box957),(690,box958),(2550,box959),(120,box960),(1080,box961)] [] 6300
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box962 : List (Fin 30) := [1,2,13,16,18,22,26]
private noncomputable def box963 : List (Fin 30) := [1,2,13,15,20,22,25]
private noncomputable def box964 : List (Fin 30) := [1,6,7,11,18,20,26]
private noncomputable def box965 : List (Fin 30) := [0,6,15,16,21,23,27]
private noncomputable def box966 : List (Fin 30) := [0,6,12,18,20,25,27]
private noncomputable def box967 : List (Fin 30) := [4,5,7,9,10,16,27]
private noncomputable def box968 : List (Fin 30) := [3,4,5,10,17,21,24]
private noncomputable def leaf130 : SignCertificate.Tree 30 := .leaf [(90,box962),(330,box963),(150,box964),(90,box965),(1440,box966),(660,box967),(840,box968)] [] 840
private theorem checked130 : leaf130.checkCount tally 6 475020 mask128 pos128 seedNeg := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf130 thresholdOK eq128 checked130
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box935 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box909 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box897 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box886 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 seedNeg := SignCertificate.splitExcludes box874 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos108 seedNeg := SignCertificate.splitExcludes box855 (by decide) ok120 ok119
private theorem ok108 : SignCertificate.Excludes 29 6 pos106 seedNeg := SignCertificate.splitExcludes box764 (by decide) ok118 ok109
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 seedNeg := SignCertificate.splitExcludes box756 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 seedNeg := SignCertificate.splitExcludes box745 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 seedNeg := SignCertificate.splitExcludes box731 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 seedNeg := SignCertificate.splitExcludes box713 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 seedNeg := SignCertificate.splitExcludes box701 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos80 seedNeg := SignCertificate.splitExcludes box692 (by decide) ok98 ok97
private theorem ok80 : SignCertificate.Excludes 29 6 pos50 seedNeg := SignCertificate.splitExcludes box561 (by decide) ok96 ok81
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 seedNeg := SignCertificate.splitExcludes box328 (by decide) ok80 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 seedNeg := SignCertificate.splitExcludes box319 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 seedNeg := SignCertificate.splitExcludes box309 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 seedNeg := SignCertificate.splitExcludes box300 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box290 (by decide) ok44 ok43
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box16 (by decide) ok42 ok1

theorem region30 : SignCertificate.Excludes 29 6 [[1,3,5,8,16,21,29],[0,3,8,18,22,27,28],[2,5,8,11,13,17,24],[1,4,8,11,15,22,26],[0,7,9,11,22,26,28],[0,3,10,15,19,25,29],[0,6,13,16,20,25,27],[0,8,12,16,18,23,27],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,10,14,18,20,23,27]] := ok0

end MMSConjecture.N30K7
