import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00001
import MMSConjecture.Certificates.N30K7.Part00002

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [3,7,9,12,14,18,22]
private noncomputable def box1 : List (Fin 30) := [1,5,8,10,15,21,28]
private noncomputable def box2 : List (Fin 30) := [3,5,7,10,14,18,25]
private noncomputable def box3 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box4 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box5 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box6 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6]
private noncomputable def box7 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def seedNeg : List (List (Fin 30)) := [box7]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [3,5,7,10,14,18,25] [1,5,8,10,15,21,28] [3,7,9,12,14,18,22]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box8 : List (Fin 30) := [0,5,9,14,16,25,28]
private noncomputable def pos0 := box8 :: seedPos
private noncomputable def neg0 := box8 :: seedNeg
private noncomputable def mask0 := fullMask 1 box8 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box8 ||| a) seedEq
private noncomputable def box9 : List (Fin 30) := [1,5,9,14,17,21,25]
private noncomputable def pos1 := box9 :: seedPos
private noncomputable def neg1 := box9 :: neg0
private noncomputable def mask1 := fullMask 1 box9 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box9 ||| a) seedEq
private noncomputable def box10 : List (Fin 30) := [2,6,7,19,26,28,29]
private noncomputable def box11 : List (Fin 30) := [5,6,8,13,21,26,29]
private noncomputable def box12 : List (Fin 30) := [5,7,8,12,23,26,29]
private noncomputable def box13 : List (Fin 30) := [3,8,11,13,19,23,29]
private noncomputable def box14 : List (Fin 30) := [3,6,8,18,22,27,28]
private noncomputable def box15 : List (Fin 30) := [3,7,11,13,19,27,28]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(30,box10),(420,box7),(840,box9),(60,box11),(60,box12),(270,box13),(30,box14),(90,box15)] [] 420
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box16 : List (Fin 30) := [1,3,6,10,17,23,28]
private noncomputable def pos3 := box16 :: pos1
private noncomputable def neg3 := box16 :: neg0
private noncomputable def mask3 := fullMask 1 box16 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box16 ||| a) eq1
private noncomputable def box17 : List (Fin 30) := [5,8,12,14,20,22,27]
private noncomputable def box18 : List (Fin 30) := [5,9,13,15,19,21,27]
private noncomputable def box19 : List (Fin 30) := [2,8,13,18,20,22,28]
private noncomputable def box20 : List (Fin 30) := [8,11,13,14,19,22,26]
private noncomputable def box21 : List (Fin 30) := [8,12,13,15,21,22,25]
private noncomputable def box22 : List (Fin 30) := [7,9,13,15,18,21,27]
private noncomputable def box23 : List (Fin 30) := [7,9,14,18,19,22,25]
private noncomputable def box24 : List (Fin 30) := [2,8,14,15,19,22,29]
private noncomputable def box25 : List (Fin 30) := [2,8,12,15,21,25,27]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(330,box7),(630,box16),(90,box17),(120,box18),(60,box19),(90,box20),(30,box21),(90,box8),(120,box22),(90,box23),(60,box24),(90,box25)] [] 420
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box26 : List (Fin 30) := [3,6,10,12,18,20,23]
private noncomputable def pos5 := box26 :: pos3
private noncomputable def neg5 := box26 :: neg0
private noncomputable def mask5 := fullMask 1 box26 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box26 ||| a) eq3
private noncomputable def box27 : List (Fin 30) := [2,8,10,13,19,26,29]
private noncomputable def box28 : List (Fin 30) := [2,6,8,15,22,27,29]
private noncomputable def box29 : List (Fin 30) := [2,8,15,16,18,22,29]
private noncomputable def box30 : List (Fin 30) := [2,7,13,15,21,22,29]
private noncomputable def box31 : List (Fin 30) := [2,7,13,18,19,26,27]
private noncomputable def box32 : List (Fin 30) := [2,11,12,15,19,26,27]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(360,box7),(540,box26),(30,box27),(480,box8),(210,box28),(90,box29),(30,box30),(30,box31),(30,box32)] [] 420
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box33 : List (Fin 30) := [2,3,6,10,14,21,29]
private noncomputable def pos7 := box33 :: pos5
private noncomputable def neg7 := box33 :: neg0
private noncomputable def mask7 := fullMask 1 box33 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box33 ||| a) eq5
private noncomputable def box34 : List (Fin 30) := [1,8,16,19,22,23,28]
private noncomputable def box35 : List (Fin 30) := [7,9,12,17,19,23,25]
private noncomputable def box36 : List (Fin 30) := [6,7,12,17,18,22,27]
private noncomputable def box37 : List (Fin 30) := [5,8,11,15,19,22,27]
private noncomputable def box38 : List (Fin 30) := [5,8,13,15,17,23,27]
private noncomputable def box39 : List (Fin 30) := [8,11,12,13,19,22,27]
private noncomputable def box40 : List (Fin 30) := [5,8,11,13,22,23,27]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(210,box7),(210,box33),(150,box8),(60,box34),(60,box35),(60,box36),(30,box37),(30,box38),(60,box39),(30,box40)] [] 210
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box41 : List (Fin 30) := [0,4,10,17,19,22,27]
private noncomputable def pos9 := box41 :: pos7
private noncomputable def neg9 := box41 :: neg0
private noncomputable def mask9 := fullMask 1 box41 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box41 ||| a) eq7
private noncomputable def box42 : List (Fin 30) := [2,6,8,12,15,24,26]
private noncomputable def pos10 := box42 :: pos7
private noncomputable def neg10 := box42 :: neg9
private noncomputable def mask10 := fullMask 1 box42 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box42 ||| a) eq7
private noncomputable def box43 : List (Fin 30) := [7,10,14,17,20,21,25]
private noncomputable def box44 : List (Fin 30) := [7,11,14,16,20,21,25]
private noncomputable def box45 : List (Fin 30) := [3,9,12,15,18,21,29]
private noncomputable def box46 : List (Fin 30) := [3,6,12,14,19,23,29]
private noncomputable def box47 : List (Fin 30) := [3,9,13,14,19,21,29]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(360,box41),(60,box8),(300,box42),(30,box43),(30,box44),(30,box45),(60,box46),(30,box47)] [] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box48 : List (Fin 30) := [2,3,7,12,20,24,26]
private noncomputable def pos12 := box48 :: pos10
private noncomputable def neg12 := box48 :: neg9
private noncomputable def mask12 := fullMask 1 box48 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box48 ||| a) eq10
private noncomputable def box49 : List (Fin 30) := [5,6,12,13,18,23,29]
private noncomputable def box50 : List (Fin 30) := [8,11,14,15,21,23,24]
private noncomputable def box51 : List (Fin 30) := [7,8,13,14,16,21,29]
private noncomputable def box52 : List (Fin 30) := [5,8,11,15,18,20,29]
private noncomputable def box53 : List (Fin 30) := [6,9,11,15,16,21,29]
private noncomputable def box54 : List (Fin 30) := [9,12,13,15,18,22,25]
private noncomputable def box55 : List (Fin 30) := [3,7,12,15,18,23,28]
private noncomputable def box56 : List (Fin 30) := [7,9,11,15,21,23,25]
private noncomputable def box57 : List (Fin 30) := [6,9,11,15,18,23,26]
private noncomputable def box58 : List (Fin 30) := [1,8,13,15,21,23,29]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(480,box41),(330,box8),(120,box49),(390,box48),(30,box50),(60,box51),(150,box52),(30,box53),(30,box54),(30,box55),(60,box56),(30,box57),(60,box58)] [] 420
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box59 : List (Fin 30) := [3,8,12,13,15,21,23]
private noncomputable def pos14 := box59 :: pos12
private noncomputable def neg14 := box59 :: neg9
private noncomputable def mask14 := fullMask 1 box59 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box59 ||| a) eq12
private noncomputable def box60 : List (Fin 30) := [2,6,7,18,22,27,29]
private noncomputable def box61 : List (Fin 30) := [5,7,11,13,16,24,29]
private noncomputable def box62 : List (Fin 30) := [2,6,11,13,20,26,29]
private noncomputable def box63 : List (Fin 30) := [2,7,11,12,21,26,29]
private noncomputable def box64 : List (Fin 30) := [3,6,8,18,20,24,29]
private noncomputable def box65 : List (Fin 30) := [2,7,8,18,20,25,29]
private noncomputable def box66 : List (Fin 30) := [4,6,7,14,23,26,29]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(30,box60),(210,box41),(180,box59),(30,box61),(180,box8),(30,box62),(30,box63),(30,box64),(30,box65),(30,box66),(120,box7)] [] 210
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box67 : List (Fin 30) := [2,6,7,13,15,21,29]
private noncomputable def pos16 := box67 :: pos14
private noncomputable def neg16 := box67 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,5,9,14,17,21,25] [1,3,6,10,17,23,28] [3,6,10,12,18,20,23] [2,3,6,10,14,21,29] [2,6,8,12,15,24,26] [2,3,7,12,20,24,26] [3,8,12,13,15,21,23] [2,6,7,13,15,21,29]
private theorem cached16 : fullMask 1 box67 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box67 ||| a) eq14).trans cached16
private noncomputable def box68 : List (Fin 30) := [3,11,12,19,22,23,25]
private noncomputable def box69 : List (Fin 30) := [2,9,12,14,23,24,27]
private noncomputable def box70 : List (Fin 30) := [3,8,12,14,20,22,28]
private noncomputable def box71 : List (Fin 30) := [3,8,11,18,21,23,26]
private noncomputable def box72 : List (Fin 30) := [6,8,11,12,18,24,28]
private noncomputable def box73 : List (Fin 30) := [7,10,12,15,18,23,25]
private noncomputable def box74 : List (Fin 30) := [3,9,11,18,20,23,26]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(180,box41),(150,box8),(210,box67),(30,box68),(150,box7),(30,box69),(30,box70),(30,box71),(30,box72),(30,box73),(30,box74)] [] 210
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box75 : List (Fin 30) := [3,7,8,12,20,23,24]
private noncomputable def pos18 := box75 :: pos16
private noncomputable def neg18 := box75 :: neg9
private noncomputable def mask18 := fullMask 1 box75 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box75 ||| a) eq16
private noncomputable def box76 : List (Fin 30) := [2,10,12,15,21,25,26]
private noncomputable def box77 : List (Fin 30) := [5,6,11,15,18,21,29]
private noncomputable def box78 : List (Fin 30) := [2,11,12,15,19,21,29]
private noncomputable def box79 : List (Fin 30) := [6,9,12,15,18,21,26]
private noncomputable def box80 : List (Fin 30) := [2,6,10,13,21,25,29]
private noncomputable def box81 : List (Fin 30) := [2,9,13,17,18,21,29]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(210,box41),(210,box75),(300,box8),(30,box76),(30,box77),(30,box78),(30,box79),(30,box80),(30,box81)] [] 210
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box82 : List (Fin 30) := [2,8,12,13,18,21,24]
private noncomputable def pos20 := box82 :: pos18
private noncomputable def neg20 := box82 :: neg9
private noncomputable def mask20 := fullMask 1 box82 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box82 ||| a) eq18
private noncomputable def box83 : List (Fin 30) := [2,7,11,15,20,23,28]
private noncomputable def box84 : List (Fin 30) := [5,7,11,14,20,24,26]
private noncomputable def box85 : List (Fin 30) := [3,5,7,15,22,26,29]
private noncomputable def box86 : List (Fin 30) := [5,6,10,11,20,25,29]
private noncomputable def box87 : List (Fin 30) := [3,6,11,13,20,23,29]
private noncomputable def box88 : List (Fin 30) := [3,7,9,14,20,23,29]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(60,box83),(210,box82),(210,box41),(180,box8),(30,box84),(30,box7),(90,box85),(30,box86),(30,box87),(30,box88)] [] 210
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box89 : List (Fin 30) := [2,3,12,15,20,23,24]
private noncomputable def pos22 := box89 :: pos20
private noncomputable def neg22 := box89 :: neg9
private noncomputable def mask22 := fullMask 1 box89 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box89 ||| a) eq20
private noncomputable def box90 : List (Fin 30) := [5,8,10,13,18,21,29]
private noncomputable def box91 : List (Fin 30) := [5,7,8,13,21,23,29]
private noncomputable def box92 : List (Fin 30) := [5,7,11,13,17,26,27]
private noncomputable def box93 : List (Fin 30) := [7,8,11,15,19,21,26]
private noncomputable def box94 : List (Fin 30) := [5,6,8,11,21,26,29]
private noncomputable def box95 : List (Fin 30) := [3,7,8,12,21,26,29]
private noncomputable def box96 : List (Fin 30) := [5,6,11,13,18,22,29]
private noncomputable def box97 : List (Fin 30) := [6,8,13,15,18,21,26]
private noncomputable def box98 : List (Fin 30) := [2,7,11,13,18,25,29]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(210,box8),(180,box41),(60,box90),(30,box91),(30,box7),(180,box89),(30,box92),(30,box93),(30,box94),(30,box95),(30,box96),(30,box97),(30,box98)] [] 210
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box99 : List (Fin 30) := [1,3,8,11,18,24,29]
private noncomputable def pos24 := box99 :: pos22
private noncomputable def neg24 := box99 :: neg9
private noncomputable def mask24 := fullMask 1 box99 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box99 ||| a) eq22
private noncomputable def box100 : List (Fin 30) := [2,6,11,15,21,23,28]
private noncomputable def box101 : List (Fin 30) := [6,8,10,15,19,22,26]
private noncomputable def box102 : List (Fin 30) := [6,7,13,15,17,23,26]
private noncomputable def box103 : List (Fin 30) := [7,9,12,15,19,21,25]
private noncomputable def box104 : List (Fin 30) := [5,10,13,15,19,21,25]
private noncomputable def box105 : List (Fin 30) := [6,10,12,13,16,21,28]
private noncomputable def box106 : List (Fin 30) := [6,9,12,13,18,23,26]
private noncomputable def box107 : List (Fin 30) := [5,7,12,13,19,21,28]
private noncomputable def box108 : List (Fin 30) := [2,7,13,16,19,23,27]
private noncomputable def box109 : List (Fin 30) := [4,6,13,16,21,22,26]
private noncomputable def box110 : List (Fin 30) := [5,6,11,15,21,23,26]
private noncomputable def box111 : List (Fin 30) := [4,6,13,15,21,23,26]
private noncomputable def box112 : List (Fin 30) := [5,9,12,14,20,21,26]
private noncomputable def box113 : List (Fin 30) := [6,7,13,14,19,22,26]
private noncomputable def box114 : List (Fin 30) := [5,7,12,14,19,23,26]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(600,box100),(1590,box41),(1260,box8),(240,box7),(150,box101),(510,box102),(2100,box99),(390,box103),(210,box104),(30,box105),(60,box106),(210,box107),(510,box108),(60,box109),(30,box110),(210,box111),(360,box112),(300,box113),(180,box114)] [] 2100
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box115 : List (Fin 30) := [3,7,8,13,15,21,29]
private noncomputable def pos26 := box115 :: pos24
private noncomputable def neg26 := box115 :: neg9
private noncomputable def mask26 := fullMask 1 box115 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box115 ||| a) eq24
private noncomputable def box116 : List (Fin 30) := [2,6,9,15,21,23,29]
private noncomputable def box117 : List (Fin 30) := [3,6,12,14,18,23,28]
private noncomputable def box118 : List (Fin 30) := [5,9,12,14,18,23,25]
private noncomputable def box119 : List (Fin 30) := [2,9,11,12,20,25,28]
private noncomputable def box120 : List (Fin 30) := [2,8,12,13,21,23,28]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(30,box116),(210,box41),(210,box7),(30,box117),(180,box115),(120,box8),(60,box118),(30,box119),(30,box120)] [] 210
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box121 : List (Fin 30) := [6,7,9,13,15,21,25]
private noncomputable def pos28 := box121 :: pos26
private noncomputable def neg28 := box121 :: neg9
private noncomputable def mask28 := fullMask 1 box121 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box121 ||| a) eq26
private noncomputable def box122 : List (Fin 30) := [2,5,8,15,21,24,29]
private noncomputable def box123 : List (Fin 30) := [2,3,12,18,22,24,28]
private noncomputable def box124 : List (Fin 30) := [3,7,8,14,19,24,29]
private noncomputable def box125 : List (Fin 30) := [3,8,11,12,18,23,29]
private noncomputable def box126 : List (Fin 30) := [2,7,12,14,18,23,28]
private noncomputable def box127 : List (Fin 30) := [2,3,13,17,22,23,29]
private noncomputable def box128 : List (Fin 30) := [2,3,12,14,22,25,29]
private noncomputable def box129 : List (Fin 30) := [2,3,8,18,20,28,29]
private noncomputable def box130 : List (Fin 30) := [3,7,8,13,18,26,29]
private noncomputable def box131 : List (Fin 30) := [2,6,10,13,19,24,29]
private noncomputable def box132 : List (Fin 30) := [3,6,11,14,20,23,27]
private noncomputable def box133 : List (Fin 30) := [3,6,11,14,17,23,29]
private noncomputable def box134 : List (Fin 30) := [3,6,10,13,21,23,28]
private noncomputable def box135 : List (Fin 30) := [1,3,12,15,21,26,29]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(150,box122),(1110,box41),(360,box8),(930,box121),(60,box123),(60,box124),(270,box125),(900,box7),(600,box126),(90,box127),(30,box128),(210,box129),(120,box130),(90,box131),(150,box132),(60,box133),(30,box134),(180,box135)] [] 1260
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box136 : List (Fin 30) := [1,7,13,14,20,21,27]
private noncomputable def pos30 := box136 :: pos28
private noncomputable def neg30 := box136 :: neg9
private noncomputable def mask30 := fullMask 1 box136 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box136 ||| a) eq28
private noncomputable def box137 : List (Fin 30) := [2,7,8,15,19,24,28]
private noncomputable def box138 : List (Fin 30) := [2,8,11,15,18,24,26]
private noncomputable def box139 : List (Fin 30) := [3,7,11,12,17,23,29]
private noncomputable def box140 : List (Fin 30) := [3,7,8,14,21,24,27]
private noncomputable def box141 : List (Fin 30) := [6,7,12,14,18,21,26]
private noncomputable def box142 : List (Fin 30) := [2,5,9,13,21,23,29]
private noncomputable def box143 : List (Fin 30) := [2,6,9,12,18,25,29]
private noncomputable def box144 : List (Fin 30) := [1,6,8,15,21,24,29]
private noncomputable def box145 : List (Fin 30) := [3,6,9,13,17,24,29]
private noncomputable def box146 : List (Fin 30) := [3,6,12,15,18,23,26]
private noncomputable def box147 : List (Fin 30) := [2,6,10,14,18,22,29]
private noncomputable def box148 : List (Fin 30) := [3,7,11,17,20,22,25]
private noncomputable def box149 : List (Fin 30) := [3,6,8,12,19,25,29]
private noncomputable def box150 : List (Fin 30) := [3,8,11,15,20,21,26]
private noncomputable def box151 : List (Fin 30) := [2,7,12,13,18,23,28]
private noncomputable def box152 : List (Fin 30) := [5,7,12,15,18,22,25]
private noncomputable def box153 : List (Fin 30) := [5,7,12,17,18,21,25]
private noncomputable def box154 : List (Fin 30) := [2,5,8,15,21,24,28]
private noncomputable def box155 : List (Fin 30) := [2,8,10,13,17,23,29]
private noncomputable def box156 : List (Fin 30) := [2,6,10,13,20,23,28]
private noncomputable def box157 : List (Fin 30) := [3,7,11,16,18,22,26]
private noncomputable def box158 : List (Fin 30) := [6,8,12,16,18,22,24]
private noncomputable def box159 : List (Fin 30) := [3,7,9,12,18,24,29]
private noncomputable def box160 : List (Fin 30) := [2,6,11,13,19,23,28]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(840,box8),(960,box41),(60,box137),(150,box138),(90,box139),(90,box140),(60,box141),(420,box136),(240,box142),(90,box143),(210,box144),(510,box7),(30,box145),(360,box146),(60,box147),(60,box148),(180,box149),(330,box150),(60,box151),(270,box152),(30,box153),(90,box154),(300,box155),(150,box156),(60,box157),(60,box158),(270,box159),(270,box160)] [] 1470
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box161 : List (Fin 30) := [1,8,9,13,16,25,28]
private noncomputable def box162 : List (Fin 30) := [1,8,10,13,17,26,27]
private noncomputable def box163 : List (Fin 30) := [3,4,6,12,17,26,29]
private noncomputable def box164 : List (Fin 30) := [3,4,6,10,21,25,29]
private noncomputable def box165 : List (Fin 30) := [3,4,5,13,20,25,29]
private noncomputable def box166 : List (Fin 30) := [0,5,11,16,18,23,29]
private noncomputable def box167 : List (Fin 30) := [0,5,12,15,19,26,27]
private noncomputable def box168 : List (Fin 30) := [6,9,12,13,16,22,24]
private noncomputable def box169 : List (Fin 30) := [3,9,11,16,19,20,24]
private noncomputable def box170 : List (Fin 30) := [3,10,11,14,17,19,27]
private noncomputable def box171 : List (Fin 30) := [3,4,10,14,18,24,27]
private noncomputable def box172 : List (Fin 30) := [4,9,12,15,18,19,24]
private noncomputable def box173 : List (Fin 30) := [2,5,11,15,21,24,25]
private noncomputable def box174 : List (Fin 30) := [1,5,11,15,21,24,26]
private noncomputable def box175 : List (Fin 30) := [1,2,9,13,20,26,29]
private noncomputable def box176 : List (Fin 30) := [2,5,7,15,22,25,26]
private noncomputable def box177 : List (Fin 30) := [7,8,12,14,18,20,23]
private noncomputable def box178 : List (Fin 30) := [3,6,8,14,17,23,28]
private noncomputable def box179 : List (Fin 30) := [3,6,7,15,17,23,28]
private noncomputable def box180 : List (Fin 30) := [2,6,7,14,18,23,29]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(1050,box161),(180,box162),(150,box163),(450,box164),(630,box165),(840,box166),(1110,box167),(600,box168),(720,box169),(690,box170),(630,box171),(90,box172),(2250,box41),(720,box173),(1230,box174),(1740,box175),(1350,box176),(2250,box177),(720,box178),(210,box179),(390,box180)] [] 4200
private theorem checked32 : leaf32.checkCount tally 6 475020 mask30 pos30 neg9 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq30 checked32
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg9 := SignCertificate.splitExcludes box136 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg9 := SignCertificate.splitExcludes box121 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg9 := SignCertificate.splitExcludes box115 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg9 := SignCertificate.splitExcludes box99 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg9 := SignCertificate.splitExcludes box89 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg9 := SignCertificate.splitExcludes box82 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg9 := SignCertificate.splitExcludes box75 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg9 := SignCertificate.splitExcludes box67 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg9 := SignCertificate.splitExcludes box59 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg9 := SignCertificate.splitExcludes box48 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.splitExcludes box42 (by decide) ok12 ok11
private noncomputable def box181 : List (Fin 30) := [2,7,10,14,18,19,23]
private noncomputable def pos33 := box181 :: pos9
private noncomputable def neg33 := box181 :: neg0
private noncomputable def mask33 := fullMask 1 box181 ||| mask9
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box181 ||| a) eq9
private noncomputable def box182 : List (Fin 30) := [3,6,8,13,21,26,29]
private noncomputable def box183 : List (Fin 30) := [3,6,9,13,22,27,28]
private noncomputable def box184 : List (Fin 30) := [6,8,12,13,20,22,27]
private noncomputable def box185 : List (Fin 30) := [3,6,12,17,21,22,28]
private noncomputable def box186 : List (Fin 30) := [1,10,12,13,22,25,29]
private noncomputable def box187 : List (Fin 30) := [5,8,10,12,21,22,29]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(210,box7),(180,box8),(240,box181),(120,box182),(30,box183),(30,box184),(30,box185),(30,box186),(30,box187)] [] 210
private theorem checked34 : leaf34.checkCount tally 6 475020 mask9 pos9 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos9 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq9 checked34
private noncomputable def box188 : List (Fin 30) := [2,6,10,13,19,22,23]
private noncomputable def pos35 := box188 :: pos33
private noncomputable def neg35 := box188 :: neg0
private noncomputable def mask35 := fullMask 1 box188 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box188 ||| a) eq33
private noncomputable def box189 : List (Fin 30) := [5,8,12,17,18,21,27]
private noncomputable def box190 : List (Fin 30) := [3,8,11,15,19,21,29]
private noncomputable def box191 : List (Fin 30) := [3,8,12,15,18,21,29]
private noncomputable def box192 : List (Fin 30) := [5,7,8,15,18,24,29]
private noncomputable def box193 : List (Fin 30) := [4,7,8,14,17,27,29]
private noncomputable def box194 : List (Fin 30) := [3,7,12,15,18,26,27]
private noncomputable def box195 : List (Fin 30) := [3,7,10,12,18,26,29]
private noncomputable def box196 : List (Fin 30) := [2,7,8,14,21,26,29]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(600,box7),(120,box189),(630,box188),(90,box190),(150,box191),(660,box8),(30,box192),(30,box193),(90,box194),(90,box195),(210,box196)] [] 630
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box197 : List (Fin 30) := [1,6,8,13,15,19,28]
private noncomputable def pos37 := box197 :: pos35
private noncomputable def neg37 := box197 :: neg0
private noncomputable def mask37 : Nat := unionDigits% 30 1 1 seedMask [1,5,9,14,17,21,25] [1,3,6,10,17,23,28] [3,6,10,12,18,20,23] [2,3,6,10,14,21,29] [0,4,10,17,19,22,27] [2,7,10,14,18,19,23] [2,6,10,13,19,22,23] [1,6,8,13,15,19,28]
private theorem cached37 : fullMask 1 box197 ||| mask35 = mask37 := by decide +kernel
private theorem eq37 : fullUnion 1 pos37 = mask37 := (congrArg (fun a => fullMask 1 box197 ||| a) eq35).trans cached37
private noncomputable def box198 : List (Fin 30) := [3,7,10,18,22,23,27]
private noncomputable def box199 : List (Fin 30) := [3,9,10,12,21,23,29]
private noncomputable def box200 : List (Fin 30) := [5,10,12,16,20,22,25]
private noncomputable def box201 : List (Fin 30) := [3,8,12,14,21,23,27]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(240,box7),(270,box197),(150,box198),(30,box199),(60,box200),(120,box8),(30,box201)] [] 210
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box202 : List (Fin 30) := [2,8,11,13,18,19,22]
private noncomputable def pos39 := box202 :: pos37
private noncomputable def neg39 := box202 :: neg0
private noncomputable def mask39 := fullMask 1 box202 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box202 ||| a) eq37
private noncomputable def box203 : List (Fin 30) := [4,7,9,17,22,23,27]
private noncomputable def box204 : List (Fin 30) := [3,7,9,19,21,24,27]
private noncomputable def box205 : List (Fin 30) := [3,6,7,15,21,26,29]
private noncomputable def box206 : List (Fin 30) := [3,6,9,15,21,23,29]
private noncomputable def box207 : List (Fin 30) := [5,7,10,12,22,26,27]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(180,box7),(240,box8),(210,box202),(30,box203),(30,box204),(90,box205),(90,box206),(30,box207)] [] 210
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box208 : List (Fin 30) := [0,5,8,14,20,24,27]
private noncomputable def pos41 := box208 :: pos39
private noncomputable def neg41 := box208 :: neg0
private noncomputable def mask41 := fullMask 1 box208 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box208 ||| a) eq39
private noncomputable def box209 : List (Fin 30) := [0,4,7,13,18,26,28]
private noncomputable def pos42 := box209 :: pos39
private noncomputable def neg42 := box209 :: neg41
private noncomputable def mask42 := fullMask 1 box209 ||| mask39
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box209 ||| a) eq39
private noncomputable def box210 : List (Fin 30) := [2,10,11,16,19,21,23]
private noncomputable def pos43 := box210 :: pos39
private noncomputable def neg43 := box210 :: neg42
private noncomputable def mask43 := fullMask 1 box210 ||| mask39
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box210 ||| a) eq39
private noncomputable def box211 : List (Fin 30) := [3,6,9,14,22,23,29]
private noncomputable def box212 : List (Fin 30) := [6,9,12,14,15,22,29]
private noncomputable def box213 : List (Fin 30) := [6,9,11,12,17,22,29]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(210,box209),(270,box210),(30,box211),(120,box8),(210,box208),(30,box212),(30,box213)] [] 210
private theorem checked44 : leaf44.checkCount tally 6 475020 mask39 pos39 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos39 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq39 checked44
private noncomputable def box214 : List (Fin 30) := [6,9,10,12,15,17,23]
private noncomputable def pos45 := box214 :: pos43
private noncomputable def neg45 := box214 :: neg42
private noncomputable def mask45 := fullMask 1 box214 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box214 ||| a) eq43
private noncomputable def box215 : List (Fin 30) := [2,3,12,18,22,25,29]
private noncomputable def box216 : List (Fin 30) := [3,7,11,15,20,21,29]
private noncomputable def box217 : List (Fin 30) := [3,8,11,16,18,21,29]
private noncomputable def box218 : List (Fin 30) := [2,7,15,16,20,22,28]
private noncomputable def box219 : List (Fin 30) := [2,9,11,17,21,22,28]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(210,box214),(150,box209),(150,box215),(180,box208),(90,box7),(30,box216),(30,box217),(30,box218),(30,box219)] [] 210
private theorem checked46 : leaf46.checkCount tally 6 475020 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box220 : List (Fin 30) := [3,9,11,16,19,21,23]
private noncomputable def pos47 := box220 :: pos45
private noncomputable def neg47 := box220 :: neg42
private noncomputable def mask47 := fullMask 1 box220 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box220 ||| a) eq45
private noncomputable def box221 : List (Fin 30) := [2,11,12,15,17,22,29]
private noncomputable def box222 : List (Fin 30) := [2,9,12,13,20,22,29]
private noncomputable def box223 : List (Fin 30) := [5,7,10,12,18,22,29]
private noncomputable def box224 : List (Fin 30) := [5,11,12,15,20,22,25]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(180,box209),(150,box8),(30,box7),(210,box208),(210,box220),(30,box221),(30,box222),(30,box223),(30,box224)] [] 210
private theorem checked48 : leaf48.checkCount tally 6 475020 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box225 : List (Fin 30) := [2,7,10,13,17,18,27]
private noncomputable def pos49 := box225 :: pos47
private noncomputable def neg49 := box225 :: neg42
private noncomputable def mask49 := fullMask 1 box225 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box225 ||| a) eq47
private noncomputable def box226 : List (Fin 30) := [4,6,12,18,19,23,26]
private noncomputable def box227 : List (Fin 30) := [3,10,12,18,21,23,25]
private noncomputable def box228 : List (Fin 30) := [4,9,12,15,21,23,25]
private noncomputable def box229 : List (Fin 30) := [3,6,12,17,21,23,26]
private noncomputable def box230 : List (Fin 30) := [1,8,12,15,19,23,29]
private noncomputable def box231 : List (Fin 30) := [3,6,11,12,19,23,29]
private noncomputable def box232 : List (Fin 30) := [3,6,9,14,21,22,29]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(30,box226),(210,box225),(150,box208),(30,box227),(60,box8),(150,box7),(30,box228),(30,box229),(60,box230),(30,box231),(120,box232)] [] 210
private theorem checked50 : leaf50.checkCount tally 6 475020 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box233 : List (Fin 30) := [2,6,9,12,17,19,29]
private noncomputable def pos51 := box233 :: pos49
private noncomputable def neg51 := box233 :: neg42
private noncomputable def mask51 := fullMask 1 box233 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box233 ||| a) eq49
private noncomputable def box234 : List (Fin 30) := [3,10,13,15,22,23,25]
private noncomputable def box235 : List (Fin 30) := [3,8,11,15,21,22,27]
private noncomputable def box236 : List (Fin 30) := [1,7,11,17,22,23,28]
private noncomputable def box237 : List (Fin 30) := [3,6,10,16,18,23,28]
private noncomputable def box238 : List (Fin 30) := [1,7,14,15,21,23,28]
private noncomputable def box239 : List (Fin 30) := [5,8,15,17,18,22,25]
private noncomputable def box240 : List (Fin 30) := [4,7,13,18,21,22,25]
private noncomputable def box241 : List (Fin 30) := [3,7,10,18,22,23,26]
private noncomputable def box242 : List (Fin 30) := [4,9,11,15,18,23,26]
private noncomputable def box243 : List (Fin 30) := [5,7,11,13,21,23,26]
private noncomputable def box244 : List (Fin 30) := [3,10,11,18,21,22,26]
private noncomputable def box245 : List (Fin 30) := [3,10,12,15,18,22,27]
private noncomputable def box246 : List (Fin 30) := [3,8,12,18,21,23,25]
private noncomputable def box247 : List (Fin 30) := [1,8,11,18,20,23,28]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(1590,box208),(690,box8),(660,box209),(1380,box7),(2520,box233),(810,box234),(630,box235),(60,box236),(450,box237),(480,box238),(30,box239),(450,box240),(210,box241),(30,box242),(210,box243),(30,box244),(300,box245),(90,box246),(180,box247)] [] 2520
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box248 : List (Fin 30) := [1,3,11,17,18,23,26]
private noncomputable def pos53 := box248 :: pos51
private noncomputable def neg53 := box248 :: neg42
private noncomputable def mask53 := fullMask 1 box248 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box248 ||| a) eq51
private noncomputable def box249 : List (Fin 30) := [4,7,10,15,19,21,28]
private noncomputable def box250 : List (Fin 30) := [4,8,12,15,21,22,25]
private noncomputable def box251 : List (Fin 30) := [4,9,12,13,15,22,29]
private noncomputable def box252 : List (Fin 30) := [4,9,10,12,20,21,29]
private noncomputable def box253 : List (Fin 30) := [2,7,11,14,19,22,29]
private noncomputable def box254 : List (Fin 30) := [4,6,9,13,19,22,29]
private noncomputable def box255 : List (Fin 30) := [6,7,12,13,16,21,29]
private noncomputable def box256 : List (Fin 30) := [2,7,9,13,20,24,28]
private noncomputable def box257 : List (Fin 30) := [2,7,12,16,21,22,27]
private noncomputable def box258 : List (Fin 30) := [2,7,13,15,19,21,29]
private noncomputable def box259 : List (Fin 30) := [2,8,10,12,19,25,28]
private noncomputable def box260 : List (Fin 30) := [6,10,12,16,18,21,25]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(420,box248),(360,box208),(240,box8),(60,box249),(90,box250),(30,box251),(30,box252),(30,box253),(210,box254),(90,box255),(60,box256),(60,box257),(30,box258),(60,box259),(30,box260)] [] 420
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box261 : List (Fin 30) := [3,6,10,12,15,22,27]
private noncomputable def pos55 := box261 :: pos53
private noncomputable def neg55 := box261 :: neg42
private noncomputable def mask55 : Nat := unionDigits% 30 1 1 mask37 [2,8,11,13,18,19,22] [2,10,11,16,19,21,23] [6,9,10,12,15,17,23] [3,9,11,16,19,21,23] [2,7,10,13,17,18,27] [2,6,9,12,17,19,29] [1,3,11,17,18,23,26] [3,6,10,12,15,22,27]
private theorem cached55 : fullMask 1 box261 ||| mask53 = mask55 := by decide +kernel
private theorem eq55 : fullUnion 1 pos55 = mask55 := (congrArg (fun a => fullMask 1 box261 ||| a) eq53).trans cached55
private noncomputable def box262 : List (Fin 30) := [1,8,11,14,19,23,29]
private noncomputable def box263 : List (Fin 30) := [2,7,9,17,19,22,29]
private noncomputable def box264 : List (Fin 30) := [2,6,9,15,19,23,29]
private noncomputable def box265 : List (Fin 30) := [2,5,11,16,18,23,29]
private noncomputable def box266 : List (Fin 30) := [2,5,10,13,21,23,29]
private noncomputable def box267 : List (Fin 30) := [7,9,13,15,17,21,25]
private noncomputable def box268 : List (Fin 30) := [6,9,12,15,18,21,25]
private noncomputable def box269 : List (Fin 30) := [5,8,13,17,18,21,25]
private noncomputable def box270 : List (Fin 30) := [3,7,14,17,19,23,25]
private noncomputable def box271 : List (Fin 30) := [2,7,12,17,20,21,28]
private noncomputable def box272 : List (Fin 30) := [2,10,12,17,18,21,28]
private noncomputable def box273 : List (Fin 30) := [1,9,11,17,19,23,28]
private noncomputable def box274 : List (Fin 30) := [1,3,9,19,21,25,29]
private noncomputable def box275 : List (Fin 30) := [2,8,12,17,19,21,28]
private noncomputable def box276 : List (Fin 30) := [2,8,13,17,21,23,25]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(780,box7),(480,box208),(960,box261),(300,box262),(390,box263),(180,box264),(480,box209),(90,box265),(180,box266),(150,box267),(60,box268),(270,box269),(180,box270),(60,box271),(150,box272),(60,box273),(120,box274),(30,box275),(180,box276),(300,box8)] [] 1260
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box277 : List (Fin 30) := [2,5,7,10,21,22,29]
private noncomputable def pos57 := box277 :: pos55
private noncomputable def neg57 := box277 :: neg42
private noncomputable def mask57 := fullMask 1 box277 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box277 ||| a) eq55
private noncomputable def box278 : List (Fin 30) := [3,6,10,12,18,23,29]
private noncomputable def box279 : List (Fin 30) := [4,9,13,14,17,23,25]
private noncomputable def box280 : List (Fin 30) := [3,9,12,15,17,23,26]
private noncomputable def box281 : List (Fin 30) := [1,8,12,17,19,23,27]
private noncomputable def box282 : List (Fin 30) := [3,6,13,15,18,21,28]
private noncomputable def box283 : List (Fin 30) := [3,11,12,16,19,22,25]
private noncomputable def box284 : List (Fin 30) := [9,10,13,15,17,19,25]
private noncomputable def box285 : List (Fin 30) := [3,9,13,15,18,19,29]
private noncomputable def box286 : List (Fin 30) := [2,8,12,15,18,23,27]
private noncomputable def box287 : List (Fin 30) := [2,7,11,15,19,23,27]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(60,box209),(90,box208),(90,box8),(150,box277),(30,box278),(30,box279),(30,box280),(60,box281),(120,box7),(60,box282),(60,box283),(30,box284),(30,box285),(30,box286),(30,box287)] [] 210
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box288 : List (Fin 30) := [1,10,11,15,18,21,29]
private noncomputable def box289 : List (Fin 30) := [3,6,12,15,17,23,27]
private noncomputable def box290 : List (Fin 30) := [3,6,11,15,19,23,26]
private noncomputable def box291 : List (Fin 30) := [3,4,13,16,19,23,27]
private noncomputable def box292 : List (Fin 30) := [2,4,8,12,19,25,29]
private noncomputable def box293 : List (Fin 30) := [1,4,9,12,23,24,29]
private noncomputable def box294 : List (Fin 30) := [2,5,10,12,20,24,28]
private noncomputable def box295 : List (Fin 30) := [4,7,9,11,18,23,28]
private noncomputable def box296 : List (Fin 30) := [2,8,12,16,21,22,25]
private noncomputable def box297 : List (Fin 30) := [3,9,10,17,21,22,25]
private noncomputable def box298 : List (Fin 30) := [3,6,12,17,20,22,25]
private noncomputable def box299 : List (Fin 30) := [2,7,12,17,21,22,25]
private noncomputable def box300 : List (Fin 30) := [2,8,10,13,18,24,27]
private noncomputable def box301 : List (Fin 30) := [2,7,8,13,19,23,29]
private noncomputable def box302 : List (Fin 30) := [2,7,10,13,19,22,29]
private noncomputable def box303 : List (Fin 30) := [2,8,10,14,17,23,28]
private noncomputable def box304 : List (Fin 30) := [2,6,9,13,19,23,29]
private noncomputable def box305 : List (Fin 30) := [2,6,9,15,17,23,29]
private noncomputable def box306 : List (Fin 30) := [4,9,12,16,19,21,24]
private noncomputable def box307 : List (Fin 30) := [4,8,10,12,19,22,27]
private noncomputable def box308 : List (Fin 30) := [5,9,11,14,17,19,27]
private noncomputable def box309 : List (Fin 30) := [2,8,11,17,18,22,27]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(27390,box288),(20970,box289),(21150,box290),(1290,box291),(1770,box292),(660,box293),(3450,box294),(4530,box295),(14310,box7),(42150,box208),(23670,box8),(37980,box209),(15420,box296),(13950,box297),(15720,box298),(2550,box299),(1290,box300),(5790,box301),(22230,box302),(3450,box303),(4500,box304),(10740,box305),(11220,box306),(1320,box307),(3810,box308),(1890,box309)] [] 73080
private theorem checked59 : leaf59.checkCount tally 6 475020 mask57 pos57 neg42 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq57 checked59
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg42 := SignCertificate.splitExcludes box277 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg42 := SignCertificate.splitExcludes box261 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg42 := SignCertificate.splitExcludes box248 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg42 := SignCertificate.splitExcludes box233 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos47 neg42 := SignCertificate.splitExcludes box225 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg42 := SignCertificate.splitExcludes box220 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg42 := SignCertificate.splitExcludes box214 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 29 6 pos39 neg42 := SignCertificate.splitExcludes box210 (by decide) ok45 ok44
private noncomputable def box310 : List (Fin 30) := [2,3,10,13,19,23,25]
private noncomputable def pos60 := box310 :: pos42
private noncomputable def neg60 := box310 :: neg41
private noncomputable def mask60 := fullMask 1 box310 ||| mask42
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box310 ||| a) eq42
private noncomputable def box311 : List (Fin 30) := [4,8,9,14,18,22,29]
private noncomputable def box312 : List (Fin 30) := [5,9,11,12,19,22,28]
private noncomputable def box313 : List (Fin 30) := [1,9,13,16,21,22,29]
private noncomputable def box314 : List (Fin 30) := [5,7,11,15,18,21,28]
private noncomputable def box315 : List (Fin 30) := [4,7,12,16,18,22,27]
private noncomputable def box316 : List (Fin 30) := [6,7,12,15,17,22,27]
private noncomputable def box317 : List (Fin 30) := [2,7,12,17,18,22,29]
private noncomputable def box318 : List (Fin 30) := [3,7,11,14,18,22,29]
private noncomputable def box319 : List (Fin 30) := [4,7,12,15,18,21,28]
private noncomputable def box320 : List (Fin 30) := [6,8,11,12,19,21,29]
private noncomputable def box321 : List (Fin 30) := [4,7,10,12,21,22,29]
private noncomputable def box322 : List (Fin 30) := [6,8,12,16,18,21,26]
private noncomputable def box323 : List (Fin 30) := [1,8,11,16,21,23,29]
private noncomputable def box324 : List (Fin 30) := [4,6,11,16,18,21,29]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(210,box7),(540,box310),(30,box311),(420,box208),(450,box8),(30,box312),(90,box313),(60,box314),(120,box315),(90,box316),(90,box317),(90,box318),(30,box79),(90,box319),(60,box320),(90,box321),(30,box322),(90,box323),(90,box324)] [] 630
private theorem checked61 : leaf61.checkCount tally 6 475020 mask42 pos42 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos42 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq42 checked61
private noncomputable def box325 : List (Fin 30) := [3,6,9,10,12,19,29]
private noncomputable def pos62 := box325 :: pos60
private noncomputable def neg62 := box325 :: neg41
private noncomputable def mask62 := fullMask 1 box325 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box325 ||| a) eq60
private noncomputable def box326 : List (Fin 30) := [2,8,14,15,18,23,28]
private noncomputable def box327 : List (Fin 30) := [7,13,15,18,21,22,23]
private noncomputable def box328 : List (Fin 30) := [2,7,12,17,20,22,28]
private noncomputable def box329 : List (Fin 30) := [2,8,13,17,21,22,27]
private noncomputable def box330 : List (Fin 30) := [2,7,13,17,18,23,28]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(30,box326),(210,box325),(210,box7),(60,box327),(30,box328),(30,box329),(180,box208),(120,box330),(30,box8)] [] 210
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box331 : List (Fin 30) := [2,3,7,15,18,23,26]
private noncomputable def pos64 := box331 :: pos62
private noncomputable def neg64 := box331 :: neg41
private noncomputable def mask64 := fullMask 1 box331 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box331 ||| a) eq62
private noncomputable def box332 : List (Fin 30) := [1,6,11,18,21,23,29]
private noncomputable def box333 : List (Fin 30) := [1,6,12,16,22,23,29]
private noncomputable def box334 : List (Fin 30) := [4,8,10,12,19,22,29]
private noncomputable def box335 : List (Fin 30) := [4,8,9,13,19,22,29]
private noncomputable def box336 : List (Fin 30) := [1,8,11,13,21,25,29]
private noncomputable def box337 : List (Fin 30) := [1,10,11,17,21,22,29]
private noncomputable def box338 : List (Fin 30) := [6,8,12,13,17,21,28]
private noncomputable def box339 : List (Fin 30) := [4,10,12,13,18,21,28]
private noncomputable def box340 : List (Fin 30) := [6,9,11,13,19,21,27]
private noncomputable def box341 : List (Fin 30) := [2,6,12,16,19,22,29]
private noncomputable def box342 : List (Fin 30) := [3,9,11,13,18,22,29]
private noncomputable def box343 : List (Fin 30) := [5,7,12,13,17,21,29]
private noncomputable def box344 : List (Fin 30) := [6,7,13,17,19,22,25]
private noncomputable def box345 : List (Fin 30) := [6,9,10,13,17,22,28]
private noncomputable def box346 : List (Fin 30) := [2,9,12,13,21,22,29]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(2880,box331),(150,box332),(330,box333),(1680,box7),(780,box334),(390,box335),(1680,box208),(90,box336),(2310,box8),(480,box337),(420,box338),(510,box339),(660,box260),(480,box340),(90,box341),(480,box342),(180,box343),(300,box344),(120,box345),(390,box346)] [] 3360
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box347 : List (Fin 30) := [2,4,12,17,18,22,23]
private noncomputable def pos66 := box347 :: pos64
private noncomputable def neg66 := box347 :: neg41
private noncomputable def mask66 := fullMask 1 box347 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box347 ||| a) eq64
private noncomputable def box348 : List (Fin 30) := [3,9,11,15,17,21,29]
private noncomputable def box349 : List (Fin 30) := [3,7,11,13,19,24,28]
private noncomputable def box350 : List (Fin 30) := [6,7,10,13,18,21,29]
private noncomputable def box351 : List (Fin 30) := [3,7,10,11,19,26,29]
private noncomputable def box352 : List (Fin 30) := [3,10,13,16,20,21,26]
private noncomputable def box353 : List (Fin 30) := [1,8,10,13,21,26,29]
private noncomputable def box354 : List (Fin 30) := [3,10,12,13,21,25,26]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(30,box348),(210,box347),(180,box8),(210,box208),(30,box349),(60,box350),(90,box351),(30,box352),(30,box353),(30,box354)] [] 210
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box355 : List (Fin 30) := [1,7,9,12,17,21,27]
private noncomputable def pos68 := box355 :: pos66
private noncomputable def neg68 := box355 :: neg41
private noncomputable def mask68 := fullMask 1 box355 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box355 ||| a) eq66
private noncomputable def box356 : List (Fin 30) := [3,8,14,18,21,22,25]
private noncomputable def box357 : List (Fin 30) := [3,6,12,13,18,23,29]
private noncomputable def box358 : List (Fin 30) := [2,6,10,14,21,23,29]
private noncomputable def box359 : List (Fin 30) := [3,6,11,14,19,22,29]
private noncomputable def box360 : List (Fin 30) := [5,6,13,15,19,23,26]
private noncomputable def box361 : List (Fin 30) := [4,8,11,15,22,23,25]
private noncomputable def box362 : List (Fin 30) := [3,5,8,15,19,25,29]
private noncomputable def box363 : List (Fin 30) := [2,6,12,18,19,23,28]
private noncomputable def box364 : List (Fin 30) := [3,6,13,15,19,22,28]
private noncomputable def box365 : List (Fin 30) := [5,7,14,15,19,23,25]
private noncomputable def box366 : List (Fin 30) := [3,9,13,18,19,23,25]
private noncomputable def box367 : List (Fin 30) := [4,9,12,15,19,23,25]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(720,box7),(1080,box355),(270,box8),(60,box356),(210,box357),(240,box358),(60,box359),(90,box360),(60,box361),(120,box208),(330,box362),(90,box363),(120,box364),(30,box226),(30,box365),(60,box366),(30,box367)] [] 840
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box368 : List (Fin 30) := [1,4,10,11,17,22,29]
private noncomputable def pos70 := box368 :: pos68
private noncomputable def neg70 := box368 :: neg41
private noncomputable def mask70 : Nat := unionDigits% 30 1 1 mask37 [2,8,11,13,18,19,22] [0,4,7,13,18,26,28] [2,3,10,13,19,23,25] [3,6,9,10,12,19,29] [2,3,7,15,18,23,26] [2,4,12,17,18,22,23] [1,7,9,12,17,21,27] [1,4,10,11,17,22,29]
private theorem cached70 : fullMask 1 box368 ||| mask68 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box368 ||| a) eq68).trans cached70
private noncomputable def box369 : List (Fin 30) := [2,7,12,15,19,23,28]
private noncomputable def box370 : List (Fin 30) := [3,7,13,16,19,23,26]
private noncomputable def box371 : List (Fin 30) := [3,9,13,17,19,23,25]
private noncomputable def box372 : List (Fin 30) := [3,8,12,18,19,21,27]
private noncomputable def box373 : List (Fin 30) := [6,8,13,15,19,21,25]
private noncomputable def box374 : List (Fin 30) := [7,10,12,13,18,21,26]
private noncomputable def box375 : List (Fin 30) := [2,7,13,18,21,23,26]
private noncomputable def box376 : List (Fin 30) := [3,7,12,15,20,21,28]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(30,box369),(180,box208),(150,box8),(30,box7),(210,box368),(90,box370),(30,box371),(30,box372),(30,box373),(30,box374),(30,box375),(30,box376),(30,box229)] [] 210
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box377 : List (Fin 30) := [2,3,9,13,19,22,29]
private noncomputable def pos72 := box377 :: pos70
private noncomputable def neg72 := box377 :: neg41
private noncomputable def mask72 := fullMask 1 box377 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box377 ||| a) eq70
private noncomputable def box378 : List (Fin 30) := [4,7,12,15,18,21,27]
private noncomputable def box379 : List (Fin 30) := [5,7,10,12,18,23,28]
private noncomputable def box380 : List (Fin 30) := [1,8,12,16,21,23,28]
private noncomputable def box381 : List (Fin 30) := [6,7,12,15,18,23,25]
private noncomputable def box382 : List (Fin 30) := [5,7,11,15,18,22,26]
private noncomputable def box383 : List (Fin 30) := [6,8,10,15,17,21,27]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(120,box8),(150,box7),(210,box377),(90,box208),(60,box378),(30,box379),(60,box380),(60,box381),(60,box382),(60,box383)] [] 210
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box384 : List (Fin 30) := [1,2,7,15,21,23,29]
private noncomputable def pos74 := box384 :: pos72
private noncomputable def neg74 := box384 :: neg41
private noncomputable def mask74 := fullMask 1 box384 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box384 ||| a) eq72
private noncomputable def box385 : List (Fin 30) := [4,8,11,13,18,22,27]
private noncomputable def box386 : List (Fin 30) := [6,7,11,13,19,22,26]
private noncomputable def box387 : List (Fin 30) := [3,6,10,12,18,25,29]
private noncomputable def box388 : List (Fin 30) := [4,7,10,16,19,22,26]
private noncomputable def box389 : List (Fin 30) := [6,10,12,15,17,19,26]
private noncomputable def box390 : List (Fin 30) := [6,9,12,16,17,19,26]
private noncomputable def box391 : List (Fin 30) := [4,6,9,13,18,24,28]
private noncomputable def box392 : List (Fin 30) := [4,8,10,16,18,22,26]
private noncomputable def box393 : List (Fin 30) := [3,9,12,17,19,22,25]
private noncomputable def box394 : List (Fin 30) := [3,8,12,16,18,20,28]
private noncomputable def box395 : List (Fin 30) := [3,9,11,13,18,22,28]
private noncomputable def box396 : List (Fin 30) := [4,10,12,13,17,21,27]
private noncomputable def box397 : List (Fin 30) := [3,6,10,13,19,25,28]
private noncomputable def box398 : List (Fin 30) := [4,6,11,17,18,23,26]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(360,box384),(270,box208),(150,box8),(120,box7),(90,box385),(30,box386),(60,box387),(30,box388),(60,box389),(90,box390),(30,box391),(30,box392),(120,box393),(30,box394),(120,box395),(60,box396),(90,box397),(60,box398)] [] 420
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box399 : List (Fin 30) := [2,6,8,13,18,23,27]
private noncomputable def pos76 := box399 :: pos74
private noncomputable def neg76 := box399 :: neg41
private noncomputable def mask76 := fullMask 1 box399 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box399 ||| a) eq74
private noncomputable def box400 : List (Fin 30) := [1,10,12,15,19,23,28]
private noncomputable def box401 : List (Fin 30) := [3,7,10,12,19,23,29]
private noncomputable def box402 : List (Fin 30) := [3,7,9,15,18,23,28]
private noncomputable def box403 : List (Fin 30) := [3,7,11,15,18,21,28]
private noncomputable def box404 : List (Fin 30) := [3,7,10,14,18,22,29]
private noncomputable def box405 : List (Fin 30) := [3,6,10,15,20,21,29]
private noncomputable def box406 : List (Fin 30) := [3,7,10,16,19,22,27]
private noncomputable def box407 : List (Fin 30) := [4,7,12,14,20,22,25]
private noncomputable def box408 : List (Fin 30) := [3,10,11,15,21,22,25]
private noncomputable def box409 : List (Fin 30) := [3,8,12,15,18,22,26]
private noncomputable def box410 : List (Fin 30) := [3,9,11,15,18,22,26]
private noncomputable def box411 : List (Fin 30) := [3,10,14,15,17,21,26]
private noncomputable def box412 : List (Fin 30) := [1,6,12,19,21,22,29]
private noncomputable def box413 : List (Fin 30) := [2,9,12,15,17,21,29]
private noncomputable def box414 : List (Fin 30) := [4,7,10,12,17,22,29]
private noncomputable def box415 : List (Fin 30) := [5,10,11,15,19,21,24]
private noncomputable def box416 : List (Fin 30) := [3,7,12,13,19,21,29]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(1230,box7),(60,box400),(30,box401),(60,box402),(1320,box399),(120,box403),(1230,box8),(360,box404),(210,box405),(90,box406),(30,box407),(210,box408),(90,box409),(120,box410),(30,box411),(360,box412),(150,box413),(210,box414),(60,box208),(180,box415),(150,box416)] [] 1470
private theorem checked77 : leaf77.checkCount tally 6 475020 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box417 : List (Fin 30) := [1,7,9,12,17,23,29]
private noncomputable def pos78 := box417 :: pos76
private noncomputable def neg78 := box417 :: neg41
private noncomputable def mask78 := fullMask 1 box417 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box417 ||| a) eq76
private noncomputable def box418 : List (Fin 30) := [3,8,12,13,21,22,26]
private noncomputable def box419 : List (Fin 30) := [3,7,11,15,19,22,26]
private noncomputable def box420 : List (Fin 30) := [2,6,13,18,19,21,28]
private noncomputable def box421 : List (Fin 30) := [4,6,12,13,19,22,27]
private noncomputable def box422 : List (Fin 30) := [4,6,13,15,17,22,26]
private noncomputable def box423 : List (Fin 30) := [3,6,13,16,21,22,25]
private noncomputable def box424 : List (Fin 30) := [3,6,10,15,19,22,28]
private noncomputable def box425 : List (Fin 30) := [2,8,13,15,18,22,27]
private noncomputable def box426 : List (Fin 30) := [3,10,13,15,18,19,27]
private noncomputable def box427 : List (Fin 30) := [4,8,13,14,17,21,25]
private noncomputable def box428 : List (Fin 30) := [3,8,11,15,18,21,27]
private noncomputable def box429 : List (Fin 30) := [4,9,10,13,17,21,27]
private noncomputable def box430 : List (Fin 30) := [5,8,10,13,17,22,26]
private noncomputable def box431 : List (Fin 30) := [4,6,12,15,19,22,25]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(1380,box7),(720,box8),(1140,box208),(90,box418),(240,box419),(450,box420),(1890,box417),(60,box421),(150,box422),(330,box423),(720,box424),(90,box425),(240,box426),(30,box427),(270,box428),(90,box429),(30,box430),(180,box431)] [] 1890
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box432 : List (Fin 30) := [2,3,8,12,19,27,29]
private noncomputable def pos80 := box432 :: pos78
private noncomputable def neg80 := box432 :: neg41
private noncomputable def mask80 := fullMask 1 box432 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box432 ||| a) eq78
private noncomputable def box433 : List (Fin 30) := [6,9,11,13,19,22,23]
private noncomputable def box434 : List (Fin 30) := [2,6,11,13,20,23,29]
private noncomputable def box435 : List (Fin 30) := [4,7,10,13,18,21,27]
private noncomputable def box436 : List (Fin 30) := [6,7,12,17,18,21,23]
private noncomputable def box437 : List (Fin 30) := [2,6,10,15,19,23,29]
private noncomputable def box438 : List (Fin 30) := [4,10,13,15,17,21,23]
private noncomputable def box439 : List (Fin 30) := [6,8,13,17,18,21,22]
private noncomputable def box440 : List (Fin 30) := [2,7,10,15,20,22,28]
private noncomputable def box441 : List (Fin 30) := [3,7,12,14,18,22,26]
private noncomputable def box442 : List (Fin 30) := [5,8,10,13,15,22,26]
private noncomputable def box443 : List (Fin 30) := [3,6,10,15,18,21,29]
private noncomputable def box444 : List (Fin 30) := [7,9,12,13,17,22,23]
private noncomputable def box445 : List (Fin 30) := [7,10,12,13,17,21,23]
private noncomputable def box446 : List (Fin 30) := [1,7,13,18,22,23,25]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(270,box208),(780,box7),(840,box8),(630,box432),(240,box433),(30,box434),(150,box435),(180,box436),(180,box437),(120,box438),(90,box439),(210,box440),(210,box441),(60,box442),(210,box443),(30,box444),(60,box445),(210,box446)] [] 1050
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box447 : List (Fin 30) := [1,8,11,16,20,21,26]
private noncomputable def box448 : List (Fin 30) := [1,8,11,15,19,24,25]
private noncomputable def box449 : List (Fin 30) := [1,8,11,14,19,22,27]
private noncomputable def box450 : List (Fin 30) := [2,3,11,16,23,25,26]
private noncomputable def box451 : List (Fin 30) := [2,8,10,15,17,22,27]
private noncomputable def box452 : List (Fin 30) := [5,6,7,13,16,21,29]
private noncomputable def box453 : List (Fin 30) := [4,5,7,13,20,21,29]
private noncomputable def box454 : List (Fin 30) := [0,6,11,14,23,25,27]
private noncomputable def box455 : List (Fin 30) := [3,6,10,16,21,22,24]
private noncomputable def box456 : List (Fin 30) := [3,6,7,10,19,26,29]
private noncomputable def box457 : List (Fin 30) := [4,7,9,10,19,20,29]
private noncomputable def box458 : List (Fin 30) := [1,3,9,18,20,25,29]
private noncomputable def box459 : List (Fin 30) := [4,12,13,15,17,18,22]
private noncomputable def box460 : List (Fin 30) := [4,7,11,14,17,22,23]
private noncomputable def box461 : List (Fin 30) := [4,6,10,17,18,19,25]
private noncomputable def box462 : List (Fin 30) := [4,6,10,14,16,18,28]
private noncomputable def box463 : List (Fin 30) := [4,7,11,13,17,18,26]
private noncomputable def box464 : List (Fin 30) := [1,3,7,19,23,25,28]
private noncomputable def box465 : List (Fin 30) := [2,7,11,13,19,21,28]
private noncomputable def box466 : List (Fin 30) := [1,2,12,16,23,25,28]
private noncomputable def box467 : List (Fin 30) := [1,7,12,13,19,23,28]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(4710,box447),(570,box448),(510,box449),(3240,box450),(5310,box451),(2670,box452),(960,box453),(2310,box454),(1740,box455),(14190,box456),(990,box457),(22680,box208),(5580,box458),(11610,box459),(5820,box460),(1590,box461),(1170,box462),(2850,box463),(240,box464),(4980,box465),(11460,box466),(1920,box467)] [] 24990
private theorem checked82 : leaf82.checkCount tally 6 475020 mask80 pos80 neg41 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq80 checked82
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg41 := SignCertificate.splitExcludes box432 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg41 := SignCertificate.splitExcludes box417 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg41 := SignCertificate.splitExcludes box399 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg41 := SignCertificate.splitExcludes box384 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg41 := SignCertificate.splitExcludes box377 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg41 := SignCertificate.splitExcludes box368 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg41 := SignCertificate.splitExcludes box355 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg41 := SignCertificate.splitExcludes box347 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg41 := SignCertificate.splitExcludes box331 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg41 := SignCertificate.splitExcludes box325 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos42 neg41 := SignCertificate.splitExcludes box310 (by decide) ok62 ok61
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.splitExcludes box209 (by decide) ok60 ok43
private noncomputable def box468 : List (Fin 30) := [1,3,7,12,19,22,29]
private noncomputable def pos83 := box468 :: pos41
private noncomputable def neg83 := box468 :: neg0
private noncomputable def mask83 := fullMask 1 box468 ||| mask41
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box468 ||| a) eq41
private noncomputable def box469 : List (Fin 30) := [2,8,13,15,21,23,27]
private noncomputable def box470 : List (Fin 30) := [6,8,11,15,18,21,27]
private noncomputable def box471 : List (Fin 30) := [6,8,12,14,18,21,27]
private noncomputable def box472 : List (Fin 30) := [6,8,10,15,18,22,27]
private noncomputable def box473 : List (Fin 30) := [6,10,13,15,21,23,24]
private noncomputable def box474 : List (Fin 30) := [6,8,10,13,17,23,28]
private noncomputable def box475 : List (Fin 30) := [5,10,12,15,18,23,25]
private noncomputable def box476 : List (Fin 30) := [5,9,12,16,18,21,26]
private noncomputable def box477 : List (Fin 30) := [4,9,10,15,18,23,27]
private noncomputable def box478 : List (Fin 30) := [6,8,10,16,19,21,27]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(60,box469),(180,box7),(210,box468),(180,box8),(30,box470),(30,box471),(30,box472),(30,box473),(30,box474),(30,box475),(30,box476),(30,box477),(30,box478)] [] 210
private theorem checked84 : leaf84.checkCount tally 6 475020 mask41 pos41 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos41 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq41 checked84
private noncomputable def box479 : List (Fin 30) := [0,2,9,14,19,25,29]
private noncomputable def pos85 := box479 :: pos83
private noncomputable def neg85 := box479 :: neg0
private noncomputable def mask85 := fullMask 1 box479 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box479 ||| a) eq83
private noncomputable def box480 : List (Fin 30) := [5,7,8,10,13,21,25]
private noncomputable def pos86 := box480 :: pos83
private noncomputable def neg86 := box480 :: neg85
private noncomputable def mask86 := fullMask 1 box480 ||| mask83
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box480 ||| a) eq83
private noncomputable def box481 : List (Fin 30) := [3,7,12,15,18,22,28]
private noncomputable def box482 : List (Fin 30) := [3,6,10,15,18,23,29]
private noncomputable def box483 : List (Fin 30) := [2,9,11,18,19,22,28]
private noncomputable def box484 : List (Fin 30) := [2,6,12,16,20,23,28]
private noncomputable def box485 : List (Fin 30) := [3,6,13,14,19,23,28]
private noncomputable def box486 : List (Fin 30) := [1,9,14,18,22,23,27]
private noncomputable def box487 : List (Fin 30) := [3,11,12,16,17,21,28]
private noncomputable def box488 : List (Fin 30) := [1,11,14,16,18,23,29]
private noncomputable def box489 : List (Fin 30) := [1,11,15,17,21,23,27]
private noncomputable def box490 : List (Fin 30) := [3,8,12,17,18,22,27]
private noncomputable def box491 : List (Fin 30) := [3,6,14,17,18,22,28]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(30,box8),(630,box7),(600,box480),(30,box481),(150,box482),(60,box483),(420,box479),(150,box484),(150,box485),(60,box486),(30,box487),(60,box488),(60,box489),(90,box490),(180,box491)] [] 630
private theorem checked87 : leaf87.checkCount tally 6 475020 mask83 pos83 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos83 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq83 checked87
private noncomputable def box492 : List (Fin 30) := [6,8,10,13,17,18,22]
private noncomputable def pos88 := box492 :: pos86
private noncomputable def neg88 := box492 :: neg85
private noncomputable def mask88 := fullMask 1 box492 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box492 ||| a) eq86
private noncomputable def box493 : List (Fin 30) := [3,6,7,12,22,28,29]
private noncomputable def box494 : List (Fin 30) := [5,7,11,12,19,23,28]
private noncomputable def box495 : List (Fin 30) := [3,6,12,15,20,23,27]
private noncomputable def box496 : List (Fin 30) := [3,5,7,15,21,26,29]
private noncomputable def box497 : List (Fin 30) := [3,5,12,15,20,23,28]
private noncomputable def box498 : List (Fin 30) := [2,5,8,17,23,26,28]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(150,box479),(180,box492),(210,box7),(90,box8),(30,box493),(30,box494),(120,box495),(30,box496),(30,box497),(30,box498)] [] 210
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box499 : List (Fin 30) := [3,5,8,10,15,23,28]
private noncomputable def pos90 := box499 :: pos88
private noncomputable def neg90 := box499 :: neg85
private noncomputable def mask90 := fullMask 1 box499 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box499 ||| a) eq88
private noncomputable def box500 : List (Fin 30) := [6,7,11,16,18,21,27]
private noncomputable def box501 : List (Fin 30) := [2,7,13,16,21,22,27]
private noncomputable def box502 : List (Fin 30) := [1,9,13,17,21,22,28]
private noncomputable def box503 : List (Fin 30) := [1,7,13,17,20,22,29]
private noncomputable def box504 : List (Fin 30) := [5,7,11,13,21,22,27]
private noncomputable def box505 : List (Fin 30) := [4,9,12,13,18,22,27]
private noncomputable def box506 : List (Fin 30) := [6,12,13,16,18,22,24]
private noncomputable def box507 : List (Fin 30) := [3,6,12,18,19,22,27]
private noncomputable def box508 : List (Fin 30) := [1,11,13,19,22,23,26]
private noncomputable def box509 : List (Fin 30) := [5,8,13,14,18,22,26]
private noncomputable def box510 : List (Fin 30) := [6,10,12,14,19,22,25]
private noncomputable def box511 : List (Fin 30) := [4,7,13,14,18,22,27]
private noncomputable def box512 : List (Fin 30) := [6,10,13,15,18,21,25]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(510,box479),(570,box7),(600,box499),(330,box500),(120,box501),(30,box502),(120,box503),(30,box504),(90,box505),(60,box506),(30,box507),(30,box508),(30,box509),(60,box510),(30,box511),(60,box512)] [] 630
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box513 : List (Fin 30) := [5,6,8,12,15,19,28]
private noncomputable def pos92 := box513 :: pos90
private noncomputable def neg92 := box513 :: neg85
private noncomputable def mask92 := fullMask 1 box513 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box513 ||| a) eq90
private noncomputable def box514 : List (Fin 30) := [3,7,12,14,18,23,27]
private noncomputable def box515 : List (Fin 30) := [3,7,10,13,18,23,29]
private noncomputable def box516 : List (Fin 30) := [2,7,10,17,21,23,27]
private noncomputable def box517 : List (Fin 30) := [3,9,13,16,18,23,25]
private noncomputable def box518 : List (Fin 30) := [1,10,13,18,20,22,27]
private noncomputable def box519 : List (Fin 30) := [3,7,10,15,17,22,29]
private noncomputable def box520 : List (Fin 30) := [3,7,10,17,20,22,27]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(210,box513),(210,box7),(60,box514),(30,box515),(60,box516),(150,box479),(60,box517),(60,box518),(30,box519),(30,box520)] [] 210
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box521 : List (Fin 30) := [2,8,10,15,17,18,24]
private noncomputable def pos94 := box521 :: pos92
private noncomputable def neg94 := box521 :: neg85
private noncomputable def mask94 : Nat := unionDigits% 30 1 1 mask37 [2,8,11,13,18,19,22] [0,5,8,14,20,24,27] [1,3,7,12,19,22,29] [5,7,8,10,13,21,25] [6,8,10,13,17,18,22] [3,5,8,10,15,23,28] [5,6,8,12,15,19,28] [2,8,10,15,17,18,24]
private theorem cached94 : fullMask 1 box521 ||| mask92 = mask94 := by decide +kernel
private theorem eq94 : fullUnion 1 pos94 = mask94 := (congrArg (fun a => fullMask 1 box521 ||| a) eq92).trans cached94
private noncomputable def box522 : List (Fin 30) := [1,7,12,17,21,23,27]
private noncomputable def box523 : List (Fin 30) := [3,7,11,13,20,22,28]
private noncomputable def box524 : List (Fin 30) := [3,5,7,12,21,27,29]
private noncomputable def box525 : List (Fin 30) := [3,6,10,12,21,23,29]
private noncomputable def box526 : List (Fin 30) := [4,6,12,16,19,22,26]
private noncomputable def box527 : List (Fin 30) := [4,6,8,13,21,23,29]
private noncomputable def box528 : List (Fin 30) := [5,7,11,13,20,22,27]
private noncomputable def box529 : List (Fin 30) := [3,6,13,15,19,22,27]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(60,box479),(150,box521),(150,box8),(120,box7),(90,box522),(60,box523),(30,box524),(60,box525),(30,box526),(60,box527),(30,box528),(60,box529)] [] 210
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box530 : List (Fin 30) := [1,5,6,9,17,25,29]
private noncomputable def pos96 := box530 :: pos94
private noncomputable def neg96 := box530 :: neg85
private noncomputable def mask96 := fullMask 1 box530 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box530 ||| a) eq94
private noncomputable def box531 : List (Fin 30) := [8,11,13,16,19,21,23]
private noncomputable def box532 : List (Fin 30) := [3,8,13,15,17,23,26]
private noncomputable def box533 : List (Fin 30) := [2,8,10,15,21,23,27]
private noncomputable def box534 : List (Fin 30) := [2,8,13,15,18,21,28]
private noncomputable def box535 : List (Fin 30) := [2,7,12,15,18,22,28]
private noncomputable def box536 : List (Fin 30) := [2,8,12,14,21,22,27]
private noncomputable def box537 : List (Fin 30) := [3,6,10,14,19,23,28]
private noncomputable def box538 : List (Fin 30) := [2,8,12,13,19,23,28]
private noncomputable def box539 : List (Fin 30) := [4,8,10,13,19,23,27]
private noncomputable def box540 : List (Fin 30) := [5,10,13,15,20,21,24]
private noncomputable def box541 : List (Fin 30) := [3,7,10,14,20,23,27]
private noncomputable def box542 : List (Fin 30) := [7,10,14,17,18,22,23]
private noncomputable def box543 : List (Fin 30) := [3,10,12,15,17,21,27]
private noncomputable def box544 : List (Fin 30) := [3,7,10,15,18,22,28]
private noncomputable def box545 : List (Fin 30) := [3,7,12,14,19,22,27]
private noncomputable def box546 : List (Fin 30) := [1,10,13,15,19,22,28]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(30,box531),(30,box479),(30,box532),(390,box530),(390,box7),(30,box533),(120,box534),(60,box535),(60,box536),(30,box537),(120,box538),(30,box539),(30,box540),(90,box541),(60,box542),(60,box543),(60,box544),(150,box545),(30,box546)] [] 420
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box547 : List (Fin 30) := [3,6,10,13,18,22,26]
private noncomputable def pos98 := box547 :: pos96
private noncomputable def neg98 := box547 :: neg85
private noncomputable def mask98 := fullMask 1 box547 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box547 ||| a) eq96
private noncomputable def box548 : List (Fin 30) := [1,5,12,15,21,24,28]
private noncomputable def box549 : List (Fin 30) := [5,7,8,15,20,23,27]
private noncomputable def box550 : List (Fin 30) := [2,6,8,15,21,23,29]
private noncomputable def box551 : List (Fin 30) := [4,7,12,16,20,23,24]
private noncomputable def box552 : List (Fin 30) := [2,8,10,15,19,22,28]
private noncomputable def box553 : List (Fin 30) := [3,8,11,12,18,23,28]
private noncomputable def box554 : List (Fin 30) := [1,6,12,17,19,23,28]
private noncomputable def box555 : List (Fin 30) := [1,8,11,17,19,21,29]
private noncomputable def box556 : List (Fin 30) := [4,8,11,12,17,21,29]
private noncomputable def box557 : List (Fin 30) := [5,8,11,13,17,21,28]
private noncomputable def box558 : List (Fin 30) := [5,8,12,14,21,23,24]
private noncomputable def box559 : List (Fin 30) := [5,8,12,15,20,22,24]
private noncomputable def box560 : List (Fin 30) := [4,8,11,15,17,21,27]
private noncomputable def box561 : List (Fin 30) := [4,8,10,15,17,21,28]
private noncomputable def box562 : List (Fin 30) := [5,7,12,14,17,21,27]
private noncomputable def box563 : List (Fin 30) := [2,6,12,17,19,21,28]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(60,box548),(660,box479),(150,box549),(690,box7),(960,box547),(300,box550),(390,box8),(150,box551),(30,box552),(90,box553),(270,box554),(30,box555),(60,box556),(90,box557),(90,box558),(60,box559),(90,box560),(60,box561),(210,box562),(60,box563)] [] 1050
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box564 : List (Fin 30) := [1,3,11,13,17,24,29]
private noncomputable def pos100 := box564 :: pos98
private noncomputable def neg100 := box564 :: neg85
private noncomputable def mask100 := fullMask 1 box564 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box564 ||| a) eq98
private noncomputable def box565 : List (Fin 30) := [5,7,8,17,19,22,27]
private noncomputable def box566 : List (Fin 30) := [1,6,12,13,18,26,28]
private noncomputable def box567 : List (Fin 30) := [4,6,10,15,18,23,27]
private noncomputable def box568 : List (Fin 30) := [2,6,8,15,21,23,28]
private noncomputable def box569 : List (Fin 30) := [6,7,10,12,21,22,27]
private noncomputable def box570 : List (Fin 30) := [2,5,13,18,20,22,26]
private noncomputable def box571 : List (Fin 30) := [6,9,12,15,18,21,23]
private noncomputable def box572 : List (Fin 30) := [3,7,12,15,19,21,26]
private noncomputable def box573 : List (Fin 30) := [6,10,12,15,19,20,23]
private noncomputable def box574 : List (Fin 30) := [4,7,12,15,18,22,25]
private noncomputable def box575 : List (Fin 30) := [2,8,12,15,19,22,26]
private noncomputable def box576 : List (Fin 30) := [4,8,10,14,18,23,26]
private noncomputable def box577 : List (Fin 30) := [2,7,10,17,18,23,27]
private noncomputable def box578 : List (Fin 30) := [2,8,12,14,18,22,27]
private noncomputable def box579 : List (Fin 30) := [2,6,9,17,20,23,27]
private noncomputable def box580 : List (Fin 30) := [4,7,10,13,19,23,27]
private noncomputable def box581 : List (Fin 30) := [4,6,8,13,20,22,29]
private noncomputable def box582 : List (Fin 30) := [2,6,10,17,19,22,28]
private noncomputable def box583 : List (Fin 30) := [5,8,10,12,20,22,27]
private noncomputable def box584 : List (Fin 30) := [1,6,10,19,21,23,27]
private noncomputable def box585 : List (Fin 30) := [3,7,10,17,18,22,27]
private noncomputable def box586 : List (Fin 30) := [5,8,10,13,19,21,27]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(4830,box479),(1470,box565),(9210,box7),(720,box566),(10950,box564),(570,box567),(6120,box568),(870,box569),(1590,box570),(12180,box8),(2550,box571),(6870,box572),(780,box573),(3150,box574),(120,box575),(1650,box576),(4260,box577),(1500,box578),(600,box579),(1200,box580),(4380,box581),(1140,box582),(3600,box583),(2430,box584),(2340,box585),(1320,box586)] [] 20160
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box587 : List (Fin 30) := [1,9,12,16,17,21,27]
private noncomputable def box588 : List (Fin 30) := [2,4,9,13,22,24,28]
private noncomputable def box589 : List (Fin 30) := [2,10,12,16,17,23,24]
private noncomputable def box590 : List (Fin 30) := [4,7,8,15,20,21,27]
private noncomputable def box591 : List (Fin 30) := [6,7,8,13,18,20,29]
private noncomputable def box592 : List (Fin 30) := [3,6,8,15,18,21,29]
private noncomputable def box593 : List (Fin 30) := [0,6,10,13,23,26,28]
private noncomputable def box594 : List (Fin 30) := [4,5,10,14,18,24,27]
private noncomputable def box595 : List (Fin 30) := [2,4,11,17,19,23,27]
private noncomputable def box596 : List (Fin 30) := [3,7,8,12,21,24,27]
private noncomputable def box597 : List (Fin 30) := [1,8,10,12,23,24,27]
private noncomputable def box598 : List (Fin 30) := [5,6,12,17,19,22,23]
private noncomputable def box599 : List (Fin 30) := [5,6,11,13,21,22,26]
private noncomputable def box600 : List (Fin 30) := [1,6,12,16,21,22,26]
private noncomputable def box601 : List (Fin 30) := [1,7,12,15,20,22,26]
private noncomputable def box602 : List (Fin 30) := [4,7,12,15,20,22,23]
private noncomputable def box603 : List (Fin 30) := [4,6,10,11,20,24,27]
private noncomputable def box604 : List (Fin 30) := [3,4,9,11,18,26,29]
private noncomputable def box605 : List (Fin 30) := [3,7,10,11,18,24,28]
private noncomputable def box606 : List (Fin 30) := [4,10,11,13,18,20,26]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(3000,box587),(4890,box588),(2850,box589),(180,box590),(3390,box591),(12510,box592),(1320,box593),(690,box594),(11880,box595),(6450,box596),(3510,box597),(9570,box479),(16470,box8),(4590,box598),(420,box599),(3480,box600),(10770,box601),(1890,box602),(330,box603),(570,box604),(3360,box605),(3960,box7),(5520,box606)] [] 26040
private theorem checked102 : leaf102.checkCount tally 6 475020 mask100 pos100 neg85 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq100 checked102
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 neg85 := SignCertificate.splitExcludes box564 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg85 := SignCertificate.splitExcludes box547 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg85 := SignCertificate.splitExcludes box530 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg85 := SignCertificate.splitExcludes box521 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg85 := SignCertificate.splitExcludes box513 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg85 := SignCertificate.splitExcludes box499 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg85 := SignCertificate.splitExcludes box492 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.splitExcludes box480 (by decide) ok88 ok87
private noncomputable def box607 : List (Fin 30) := [2,6,7,10,15,22,29]
private noncomputable def pos103 := box607 :: pos85
private noncomputable def neg103 := box607 :: neg0
private noncomputable def mask103 := fullMask 1 box607 ||| mask85
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box607 ||| a) eq85
private noncomputable def box608 : List (Fin 30) := [5,9,13,16,18,21,25]
private noncomputable def box609 : List (Fin 30) := [3,8,11,14,19,23,27]
private noncomputable def box610 : List (Fin 30) := [3,8,12,17,21,23,25]
private noncomputable def box611 : List (Fin 30) := [1,10,13,18,21,22,28]
private noncomputable def box612 : List (Fin 30) := [5,9,12,13,18,21,27]
private noncomputable def box613 : List (Fin 30) := [3,8,12,16,19,21,27]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(210,box7),(210,box607),(150,box8),(30,box608),(120,box609),(30,box610),(60,box611),(30,box612),(60,box613)] [] 210
private theorem checked104 : leaf104.checkCount tally 6 475020 mask85 pos85 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos85 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq85 checked104
private noncomputable def box614 : List (Fin 30) := [1,3,13,15,18,21,24]
private noncomputable def pos105 := box614 :: pos103
private noncomputable def neg105 := box614 :: neg0
private noncomputable def mask105 := fullMask 1 box614 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box614 ||| a) eq103
private noncomputable def box615 : List (Fin 30) := [2,5,10,13,22,25,29]
private noncomputable def box616 : List (Fin 30) := [3,5,8,14,19,27,29]
private noncomputable def box617 : List (Fin 30) := [5,8,10,12,19,23,27]
private noncomputable def box618 : List (Fin 30) := [5,9,11,12,19,22,27]
private noncomputable def box619 : List (Fin 30) := [5,7,10,11,19,23,29]
private noncomputable def box620 : List (Fin 30) := [5,7,8,16,18,22,29]
private noncomputable def box621 : List (Fin 30) := [4,6,8,14,20,23,29]
private noncomputable def box622 : List (Fin 30) := [4,7,11,12,18,22,29]
private noncomputable def box623 : List (Fin 30) := [5,7,9,12,20,22,29]
private noncomputable def box624 : List (Fin 30) := [2,5,7,17,21,27,29]
private noncomputable def box625 : List (Fin 30) := [2,7,12,19,20,22,27]
private noncomputable def box626 : List (Fin 30) := [2,4,8,17,22,26,29]
private noncomputable def box627 : List (Fin 30) := [4,7,11,14,17,23,27]
private noncomputable def box628 : List (Fin 30) := [4,7,8,10,22,27,29]
private noncomputable def box629 : List (Fin 30) := [2,6,10,15,20,23,29]
private noncomputable def box630 : List (Fin 30) := [2,7,11,17,20,22,28]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(2670,box7),(60,box615),(60,box616),(6240,box614),(5370,box8),(3810,box617),(90,box618),(1170,box619),(30,box620),(60,box621),(420,box622),(1200,box623),(300,box624),(780,box625),(1890,box626),(810,box627),(450,box628),(450,box629),(1140,box630)] [] 6300
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box631 : List (Fin 30) := [2,5,8,12,18,23,27]
private noncomputable def pos107 := box631 :: pos105
private noncomputable def neg107 := box631 :: neg0
private noncomputable def mask107 := fullMask 1 box631 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box631 ||| a) eq105
private noncomputable def box632 : List (Fin 30) := [6,7,10,13,19,21,28]
private noncomputable def box633 : List (Fin 30) := [1,9,13,15,21,22,29]
private noncomputable def box634 : List (Fin 30) := [6,10,12,15,17,21,25]
private noncomputable def box635 : List (Fin 30) := [3,10,13,16,19,22,25]
private noncomputable def box636 : List (Fin 30) := [3,7,11,15,20,21,28]
private noncomputable def box637 : List (Fin 30) := [3,7,11,14,19,21,29]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(210,box7),(30,box632),(150,box8),(210,box631),(60,box633),(120,box404),(30,box634),(30,box635),(30,box636),(30,box637)] [] 210
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box638 : List (Fin 30) := [5,7,9,12,14,18,23]
private noncomputable def pos109 := box638 :: pos107
private noncomputable def neg109 := box638 :: neg0
private noncomputable def mask109 : Nat := unionDigits% 30 1 1 mask37 [2,8,11,13,18,19,22] [0,5,8,14,20,24,27] [1,3,7,12,19,22,29] [0,2,9,14,19,25,29] [2,6,7,10,15,22,29] [1,3,13,15,18,21,24] [2,5,8,12,18,23,27] [5,7,9,12,14,18,23]
private theorem cached109 : fullMask 1 box638 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box638 ||| a) eq107).trans cached109
private noncomputable def box639 : List (Fin 30) := [1,3,12,17,22,26,29]
private noncomputable def box640 : List (Fin 30) := [1,3,14,18,22,25,29]
private noncomputable def box641 : List (Fin 30) := [2,3,13,20,21,24,29]
private noncomputable def box642 : List (Fin 30) := [2,6,12,16,21,22,28]
private noncomputable def box643 : List (Fin 30) := [2,8,12,16,20,22,27]
private noncomputable def box644 : List (Fin 30) := [2,8,11,16,19,22,28]
private noncomputable def box645 : List (Fin 30) := [3,6,8,15,20,25,28]
private noncomputable def box646 : List (Fin 30) := [2,6,8,15,21,27,28]
private noncomputable def box647 : List (Fin 30) := [2,7,8,16,19,25,29]
private noncomputable def box648 : List (Fin 30) := [1,3,10,19,22,27,29]
private noncomputable def box649 : List (Fin 30) := [2,3,11,16,21,26,29]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(510,box638),(60,box639),(30,box640),(90,box641),(420,box7),(30,box642),(30,box643),(90,box644),(30,box645),(120,box646),(30,box647),(150,box8),(180,box648),(30,box649)] [] 420
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box650 : List (Fin 30) := [1,2,11,15,20,23,26]
private noncomputable def pos111 := box650 :: pos109
private noncomputable def neg111 := box650 :: neg0
private noncomputable def mask111 := fullMask 1 box650 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box650 ||| a) eq109
private noncomputable def box651 : List (Fin 30) := [4,6,8,13,19,24,29]
private noncomputable def box652 : List (Fin 30) := [6,8,9,12,19,24,27]
private noncomputable def box653 : List (Fin 30) := [3,7,9,15,19,24,27]
private noncomputable def box654 : List (Fin 30) := [4,8,12,13,18,21,27]
private noncomputable def box655 : List (Fin 30) := [3,6,10,15,18,22,29]
private noncomputable def box656 : List (Fin 30) := [4,7,10,13,16,22,29]
private noncomputable def box657 : List (Fin 30) := [6,7,12,18,19,22,24]
private noncomputable def box658 : List (Fin 30) := [4,7,10,12,20,21,29]
private noncomputable def box659 : List (Fin 30) := [3,7,10,13,21,22,28]
private noncomputable def box660 : List (Fin 30) := [3,6,8,17,21,22,29]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(630,box8),(660,box650),(150,box651),(30,box652),(240,box653),(300,box654),(30,box385),(150,box655),(90,box656),(180,box657),(60,box658),(60,box659),(120,box660)] [] 630
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box661 : List (Fin 30) := [2,7,10,12,18,21,27]
private noncomputable def pos113 := box661 :: pos111
private noncomputable def neg113 := box661 :: neg0
private noncomputable def mask113 := fullMask 1 box661 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box661 ||| a) eq111
private noncomputable def box662 : List (Fin 30) := [2,6,9,17,22,23,28]
private noncomputable def box663 : List (Fin 30) := [4,5,12,15,19,23,27]
private noncomputable def box664 : List (Fin 30) := [4,5,12,17,20,23,26]
private noncomputable def box665 : List (Fin 30) := [3,8,11,13,20,22,27]
private noncomputable def box666 : List (Fin 30) := [4,6,15,17,22,23,24]
private noncomputable def box667 : List (Fin 30) := [5,6,15,17,20,23,24]
private noncomputable def box668 : List (Fin 30) := [3,5,8,15,23,24,28]
private noncomputable def box669 : List (Fin 30) := [3,6,11,14,16,23,29]
private noncomputable def box670 : List (Fin 30) := [1,6,13,15,20,23,29]
private noncomputable def box671 : List (Fin 30) := [3,6,12,15,20,23,26]
private noncomputable def box672 : List (Fin 30) := [6,9,12,15,17,22,24]
private noncomputable def box673 : List (Fin 30) := [3,7,8,15,19,23,29]
private noncomputable def box674 : List (Fin 30) := [3,9,14,15,21,23,24]
private noncomputable def box675 : List (Fin 30) := [6,8,14,18,19,22,23]
private noncomputable def box676 : List (Fin 30) := [3,8,13,17,18,22,25]
private noncomputable def box677 : List (Fin 30) := [3,6,11,13,19,22,29]
private noncomputable def box678 : List (Fin 30) := [4,6,8,15,19,22,29]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(300,box662),(90,box663),(60,box664),(5460,box8),(5190,box7),(30,box665),(6090,box661),(90,box666),(270,box667),(210,box668),(30,box669),(1530,box670),(840,box671),(150,box672),(2070,box673),(180,box674),(420,box675),(630,box676),(1800,box677),(660,box678)] [] 6090
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box679 : List (Fin 30) := [3,6,8,12,19,22,27]
private noncomputable def pos115 := box679 :: pos113
private noncomputable def neg115 := box679 :: neg0
private noncomputable def mask115 := fullMask 1 box679 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box679 ||| a) eq113
private noncomputable def box680 : List (Fin 30) := [2,5,13,14,19,23,29]
private noncomputable def box681 : List (Fin 30) := [2,9,13,14,17,21,29]
private noncomputable def box682 : List (Fin 30) := [1,7,9,16,21,23,29]
private noncomputable def box683 : List (Fin 30) := [2,7,10,15,18,23,29]
private noncomputable def box684 : List (Fin 30) := [6,10,13,15,18,21,23]
private noncomputable def box685 : List (Fin 30) := [2,7,11,13,20,24,28]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(30,box680),(210,box7),(180,box8),(210,box679),(60,box681),(30,box682),(90,box683),(60,box684),(30,box685)] [] 210
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box686 : List (Fin 30) := [1,4,7,10,19,27,29]
private noncomputable def pos117 := box686 :: pos115
private noncomputable def neg117 := box686 :: neg0
private noncomputable def mask117 := fullMask 1 box686 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box686 ||| a) eq115
private noncomputable def box687 : List (Fin 30) := [6,9,11,15,18,21,23]
private noncomputable def box688 : List (Fin 30) := [3,8,12,15,20,21,25]
private noncomputable def box689 : List (Fin 30) := [3,8,11,13,18,23,27]
private noncomputable def box690 : List (Fin 30) := [2,8,12,17,21,23,24]
private noncomputable def box691 : List (Fin 30) := [3,8,12,16,19,22,24]
private noncomputable def box692 : List (Fin 30) := [2,8,12,15,18,23,26]
private noncomputable def box693 : List (Fin 30) := [3,6,11,13,17,22,29]
private noncomputable def box694 : List (Fin 30) := [3,6,13,15,19,21,27]
private noncomputable def box695 : List (Fin 30) := [2,6,12,15,20,23,27]
private noncomputable def box696 : List (Fin 30) := [2,7,13,15,20,22,26]
private noncomputable def box697 : List (Fin 30) := [2,6,10,18,21,23,26]
private noncomputable def box698 : List (Fin 30) := [6,10,12,13,17,21,24]
private noncomputable def box699 : List (Fin 30) := [3,8,12,14,18,21,27]
private noncomputable def box700 : List (Fin 30) := [5,8,12,14,18,21,24]
private noncomputable def box701 : List (Fin 30) := [2,6,11,13,18,23,29]
private noncomputable def box702 : List (Fin 30) := [1,6,12,15,20,23,28]
private noncomputable def box703 : List (Fin 30) := [2,5,13,16,18,22,28]
private noncomputable def box704 : List (Fin 30) := [1,5,13,18,21,23,27]
private noncomputable def box705 : List (Fin 30) := [3,7,13,16,20,22,24]
private noncomputable def box706 : List (Fin 30) := [3,7,10,15,18,21,28]
private noncomputable def box707 : List (Fin 30) := [2,8,13,15,21,22,25]
private noncomputable def box708 : List (Fin 30) := [2,5,10,15,21,23,28]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(3240,box7),(6540,box8),(5340,box686),(1440,box687),(480,box688),(660,box689),(450,box690),(2760,box691),(1230,box692),(1590,box693),(540,box694),(330,box695),(1770,box696),(1740,box697),(480,box698),(1080,box699),(360,box700),(1050,box701),(810,box702),(210,box703),(30,box704),(690,box705),(180,box706),(960,box707),(240,box708)] [] 7980
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box709 : List (Fin 30) := [1,10,11,16,20,22,25]
private noncomputable def box710 : List (Fin 30) := [1,9,13,16,19,21,25]
private noncomputable def box711 : List (Fin 30) := [1,9,13,15,19,21,26]
private noncomputable def box712 : List (Fin 30) := [2,6,9,10,20,26,29]
private noncomputable def box713 : List (Fin 30) := [4,5,7,15,22,23,27]
private noncomputable def box714 : List (Fin 30) := [3,4,7,13,21,24,29]
private noncomputable def box715 : List (Fin 30) := [2,4,5,15,22,26,29]
private noncomputable def box716 : List (Fin 30) := [3,4,7,14,22,23,29]
private noncomputable def box717 : List (Fin 30) := [3,8,10,13,15,25,27]
private noncomputable def box718 : List (Fin 30) := [3,8,12,14,17,20,26]
private noncomputable def box719 : List (Fin 30) := [3,8,11,14,19,20,26]
private noncomputable def box720 : List (Fin 30) := [2,7,11,14,18,23,27]
private noncomputable def box721 : List (Fin 30) := [2,6,8,15,18,23,29]
private noncomputable def box722 : List (Fin 30) := [1,8,12,13,19,22,28]
private noncomputable def box723 : List (Fin 30) := [6,8,11,13,18,22,23]
private noncomputable def box724 : List (Fin 30) := [2,6,8,13,20,23,29]
private noncomputable def box725 : List (Fin 30) := [6,9,10,12,16,19,27]
private noncomputable def box726 : List (Fin 30) := [1,7,10,17,21,22,27]
private noncomputable def box727 : List (Fin 30) := [3,7,10,15,17,22,27]
private noncomputable def box728 : List (Fin 30) := [3,6,12,18,19,21,24]
private noncomputable def box729 : List (Fin 30) := [3,7,10,12,18,21,29]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(1800,box709),(600,box710),(1110,box711),(390,box712),(360,box713),(2640,box714),(2940,box715),(330,box716),(900,box717),(1470,box718),(360,box719),(3570,box720),(5070,box7),(8040,box8),(2190,box721),(3300,box722),(540,box723),(2250,box724),(2340,box725),(2760,box726),(1410,box727),(3630,box728),(600,box729)] [] 11340
private theorem checked119 : leaf119.checkCount tally 6 475020 mask117 pos117 neg0 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq117 checked119
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg0 := SignCertificate.splitExcludes box686 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg0 := SignCertificate.splitExcludes box679 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg0 := SignCertificate.splitExcludes box661 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg0 := SignCertificate.splitExcludes box650 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg0 := SignCertificate.splitExcludes box638 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg0 := SignCertificate.splitExcludes box631 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg0 := SignCertificate.splitExcludes box614 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos85 neg0 := SignCertificate.splitExcludes box607 (by decide) ok105 ok104
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg0 := SignCertificate.splitExcludes box479 (by decide) ok103 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos41 neg0 := SignCertificate.splitExcludes box468 (by decide) ok85 ok84
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg0 := SignCertificate.splitExcludes box208 (by decide) ok83 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg0 := SignCertificate.splitExcludes box202 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg0 := SignCertificate.splitExcludes box197 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg0 := SignCertificate.splitExcludes box188 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box181 (by decide) ok35 ok34
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box41 (by decide) ok33 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box33 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box26 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box16 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box9 (by decide) ok3 ok2
private noncomputable def box730 : List (Fin 30) := [1,5,9,13,18,21,25]
private noncomputable def pos120 := box730 :: pos0
private noncomputable def neg120 := box730 :: seedNeg
private noncomputable def mask120 := fullMask 1 box730 ||| mask0
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box730 ||| a) eq0
private noncomputable def box731 : List (Fin 30) := [2,6,8,15,24,26,29]
private noncomputable def box732 : List (Fin 30) := [5,7,10,12,17,27,29]
private noncomputable def box733 : List (Fin 30) := [6,7,8,15,17,28,29]
private noncomputable def box734 : List (Fin 30) := [3,7,12,15,17,23,29]
private noncomputable def box735 : List (Fin 30) := [3,7,8,16,22,26,28]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(30,box731),(210,box7),(450,box730),(30,box732),(30,box733),(120,box734),(30,box735)] [] 210
private theorem checked121 : leaf121.checkCount tally 6 475020 mask0 pos0 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos0 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq0 checked121
private noncomputable def box736 : List (Fin 30) := [2,3,6,9,14,19,29]
private noncomputable def pos122 := box736 :: pos120
private noncomputable def neg122 := box736 :: seedNeg
private noncomputable def mask122 := fullMask 1 box736 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box736 ||| a) eq120
private noncomputable def box737 : List (Fin 30) := [5,7,10,14,21,22,28]
private noncomputable def box738 : List (Fin 30) := [5,7,13,18,21,23,25]
private noncomputable def box739 : List (Fin 30) := [4,8,13,15,17,22,28]
private noncomputable def box740 : List (Fin 30) := [4,8,11,15,18,22,28]
private noncomputable def box741 : List (Fin 30) := [4,8,13,15,18,22,27]
private noncomputable def box742 : List (Fin 30) := [5,8,10,16,18,23,27]
private noncomputable def box743 : List (Fin 30) := [6,7,12,13,18,23,28]
private noncomputable def box744 : List (Fin 30) := [1,10,14,18,22,23,28]
private noncomputable def box745 : List (Fin 30) := [8,10,12,15,20,22,25]
private noncomputable def box746 : List (Fin 30) := [8,10,13,15,18,23,25]
private noncomputable def box747 : List (Fin 30) := [9,10,13,16,18,22,25]
private noncomputable def box748 : List (Fin 30) := [5,8,10,13,19,23,28]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(90,box737),(2160,box7),(1260,box736),(30,box738),(210,box739),(60,box740),(240,box741),(120,box742),(210,box743),(360,box744),(90,box745),(210,box746),(30,box747),(330,box748)] [] 1260
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box749 : List (Fin 30) := [1,3,7,14,18,22,27]
private noncomputable def pos124 := box749 :: pos122
private noncomputable def neg124 := box749 :: seedNeg
private noncomputable def mask124 := fullMask 1 box749 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box749 ||| a) eq122
private noncomputable def box750 : List (Fin 30) := [6,9,11,12,17,23,29]
private noncomputable def box751 : List (Fin 30) := [6,9,12,13,17,21,29]
private noncomputable def box752 : List (Fin 30) := [4,6,10,13,21,25,28]
private noncomputable def box753 : List (Fin 30) := [5,8,9,13,17,25,29]
private noncomputable def box754 : List (Fin 30) := [7,9,10,17,21,24,25]
private noncomputable def box755 : List (Fin 30) := [7,10,11,15,19,24,25]
private noncomputable def box756 : List (Fin 30) := [2,9,10,13,21,24,29]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(210,box7),(390,box749),(30,box750),(120,box751),(30,box752),(30,box753),(30,box754),(30,box755),(30,box756)] [] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box757 : List (Fin 30) := [1,5,10,14,17,21,23]
private noncomputable def pos126 := box757 :: pos124
private noncomputable def neg126 := box757 :: seedNeg
private noncomputable def mask126 := fullMask 1 box757 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box757 ||| a) eq124
private noncomputable def box758 : List (Fin 30) := [3,7,8,12,23,27,29]
private noncomputable def box759 : List (Fin 30) := [3,7,9,13,19,26,29]
private noncomputable def box760 : List (Fin 30) := [3,8,9,13,19,25,29]
private noncomputable def box761 : List (Fin 30) := [4,7,8,14,22,26,28]
private noncomputable def box762 : List (Fin 30) := [4,8,9,13,19,27,28]
private noncomputable def box763 : List (Fin 30) := [2,7,8,18,24,27,28]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(210,box7),(390,box757),(30,box758),(90,box759),(90,box760),(30,box761),(30,box762),(30,box763)] [] 210
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box764 : List (Fin 30) := [0,3,13,14,19,24,28]
private noncomputable def pos128 := box764 :: pos126
private noncomputable def neg128 := box764 :: seedNeg
private noncomputable def mask128 := fullMask 1 box764 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box764 ||| a) eq126
private noncomputable def box765 : List (Fin 30) := [2,7,8,12,14,19,25]
private noncomputable def pos129 := box765 :: pos126
private noncomputable def neg129 := box765 :: neg128
private noncomputable def mask129 := fullMask 1 box765 ||| mask126
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box765 ||| a) eq126
private noncomputable def box766 : List (Fin 30) := [1,6,10,16,22,27,29]
private noncomputable def box767 : List (Fin 30) := [4,5,10,15,21,23,29]
private noncomputable def box768 : List (Fin 30) := [5,6,10,16,21,22,28]
private noncomputable def box769 : List (Fin 30) := [1,10,14,18,21,23,28]
private noncomputable def box770 : List (Fin 30) := [1,6,17,19,22,23,29]
private noncomputable def box771 : List (Fin 30) := [1,10,11,18,21,23,29]
private noncomputable def box772 : List (Fin 30) := [5,6,9,16,18,23,29]
private noncomputable def leaf130 : SignCertificate.Tree 30 := .leaf [(570,box765),(270,box764),(60,box766),(60,box767),(90,box768),(390,box7),(60,box769),(30,box770),(30,box771),(240,box772)] [] 420
private theorem checked130 : leaf130.checkCount tally 6 475020 mask126 pos126 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 29 6 pos126 neg129 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf130 thresholdOK eq126 checked130
private noncomputable def box773 : List (Fin 30) := [5,7,9,12,17,18,22]
private noncomputable def pos131 := box773 :: pos129
private noncomputable def neg131 := box773 :: neg128
private noncomputable def mask131 := fullMask 1 box773 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box773 ||| a) eq129
private noncomputable def box774 : List (Fin 30) := [1,7,10,15,22,26,29]
private noncomputable def box775 : List (Fin 30) := [2,6,8,15,21,27,29]
private noncomputable def box776 : List (Fin 30) := [2,6,10,16,21,23,29]
private noncomputable def box777 : List (Fin 30) := [2,8,10,15,20,23,29]
private noncomputable def box778 : List (Fin 30) := [2,9,10,15,23,26,27]
private noncomputable def box779 : List (Fin 30) := [3,6,10,14,23,24,28]
private noncomputable def leaf132 : SignCertificate.Tree 30 := .leaf [(240,box773),(30,box774),(180,box764),(210,box7),(120,box775),(30,box776),(30,box777),(30,box778),(30,box779)] [] 210
private theorem checked132 : leaf132.checkCount tally 6 475020 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 29 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box780 : List (Fin 30) := [2,6,7,10,14,17,29]
private noncomputable def pos133 := box780 :: pos131
private noncomputable def neg133 := box780 :: neg128
private noncomputable def mask133 : Nat := unionDigits% 30 1 1 seedMask [0,5,9,14,16,25,28] [1,5,9,13,18,21,25] [2,3,6,9,14,19,29] [1,3,7,14,18,22,27] [1,5,10,14,17,21,23] [2,7,8,12,14,19,25] [5,7,9,12,17,18,22] [2,6,7,10,14,17,29]
private theorem cached133 : fullMask 1 box780 ||| mask131 = mask133 := by decide +kernel
private theorem eq133 : fullUnion 1 pos133 = mask133 := (congrArg (fun a => fullMask 1 box780 ||| a) eq131).trans cached133
private noncomputable def box781 : List (Fin 30) := [2,9,13,15,20,21,29]
private noncomputable def box782 : List (Fin 30) := [5,8,12,18,20,22,25]
private noncomputable def box783 : List (Fin 30) := [4,8,9,18,20,23,27]
private noncomputable def box784 : List (Fin 30) := [5,7,9,15,19,23,28]
private noncomputable def box785 : List (Fin 30) := [4,6,9,17,20,23,28]
private noncomputable def box786 : List (Fin 30) := [4,8,11,13,20,22,28]
private noncomputable def box787 : List (Fin 30) := [5,9,10,13,21,23,27]
private noncomputable def box788 : List (Fin 30) := [3,8,12,15,20,22,27]
private noncomputable def box789 : List (Fin 30) := [3,9,11,16,19,22,27]
private noncomputable def box790 : List (Fin 30) := [3,9,12,15,18,23,27]
private noncomputable def box791 : List (Fin 30) := [5,8,12,13,19,23,27]
private noncomputable def box792 : List (Fin 30) := [3,9,12,13,19,23,28]
private noncomputable def box793 : List (Fin 30) := [1,8,13,19,22,23,28]
private noncomputable def leaf134 : SignCertificate.Tree 30 := .leaf [(30,box781),(1380,box764),(2490,box780),(2940,box7),(720,box782),(930,box783),(150,box784),(30,box785),(120,box786),(30,box787),(570,box788),(30,box789),(420,box790),(120,box791),(120,box792),(720,box793)] [] 2520
private theorem checked134 : leaf134.checkCount tally 6 475020 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 29 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box794 : List (Fin 30) := [4,6,8,11,17,21,23]
private noncomputable def pos135 := box794 :: pos133
private noncomputable def neg135 := box794 :: neg128
private noncomputable def mask135 := fullMask 1 box794 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box794 ||| a) eq133
private noncomputable def box795 : List (Fin 30) := [1,8,10,16,20,25,29]
private noncomputable def box796 : List (Fin 30) := [2,9,10,15,21,22,29]
private noncomputable def box797 : List (Fin 30) := [2,8,9,15,18,26,29]
private noncomputable def box798 : List (Fin 30) := [2,7,10,14,18,26,29]
private noncomputable def box799 : List (Fin 30) := [2,7,10,18,22,24,27]
private noncomputable def leaf136 : SignCertificate.Tree 30 := .leaf [(210,box764),(180,box7),(270,box794),(30,box795),(60,box796),(30,box797),(90,box798),(30,box799)] [] 210
private theorem checked136 : leaf136.checkCount tally 6 475020 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 29 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf136 thresholdOK eq133 checked136
private theorem ok135 : SignCertificate.Excludes 29 6 pos133 neg128 := SignCertificate.splitExcludes box794 (by decide) region1 ok136
private theorem ok133 : SignCertificate.Excludes 29 6 pos131 neg128 := SignCertificate.splitExcludes box780 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 29 6 pos129 neg128 := SignCertificate.splitExcludes box773 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.splitExcludes box765 (by decide) ok131 ok130
private noncomputable def box800 : List (Fin 30) := [0,5,13,17,21,23,25]
private noncomputable def pos138 := box800 :: pos128
private noncomputable def neg138 := box800 :: seedNeg
private noncomputable def mask138 := fullMask 1 box800 ||| mask128
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box800 ||| a) eq128
private noncomputable def box801 : List (Fin 30) := [1,2,6,13,17,23,29]
private noncomputable def pos140 := box801 :: pos138
private noncomputable def neg140 := box801 :: seedNeg
private noncomputable def mask140 : Nat := unionDigits% 30 1 1 seedMask [0,5,9,14,16,25,28] [1,5,9,13,18,21,25] [2,3,6,9,14,19,29] [1,3,7,14,18,22,27] [1,5,10,14,17,21,23] [0,3,13,14,19,24,28] [0,5,13,17,21,23,25] [1,2,6,13,17,23,29]
private theorem cached140 : fullMask 1 box801 ||| mask138 = mask140 := by decide +kernel
private theorem eq140 : fullUnion 1 pos140 = mask140 := (congrArg (fun a => fullMask 1 box801 ||| a) eq138).trans cached140
private noncomputable def box802 : List (Fin 30) := [3,8,10,17,21,22,27]
private noncomputable def box803 : List (Fin 30) := [5,7,10,15,19,22,27]
private noncomputable def box804 : List (Fin 30) := [7,9,12,14,19,22,25]
private noncomputable def box805 : List (Fin 30) := [5,8,9,12,22,23,28]
private noncomputable def box806 : List (Fin 30) := [5,8,10,14,18,21,28]
private noncomputable def box807 : List (Fin 30) := [3,8,11,15,20,22,27]
private noncomputable def box808 : List (Fin 30) := [3,8,11,15,18,22,28]
private noncomputable def box809 : List (Fin 30) := [3,9,12,15,18,21,28]
private noncomputable def box810 : List (Fin 30) := [3,7,10,15,19,25,27]
private noncomputable def box811 : List (Fin 30) := [5,7,9,14,19,25,27]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(210,box7),(210,box801),(30,box802),(30,box803),(60,box804),(30,box805),(90,box806),(30,box807),(30,box808),(60,box809),(60,box810),(60,box811)] [] 210
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box812 : List (Fin 30) := [2,6,9,13,15,19,25]
private noncomputable def pos142 := box812 :: pos140
private noncomputable def neg142 := box812 :: seedNeg
private noncomputable def mask142 := fullMask 1 box812 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box812 ||| a) eq140
private noncomputable def box813 : List (Fin 30) := [4,7,8,15,22,23,28]
private noncomputable def box814 : List (Fin 30) := [1,8,12,18,20,23,29]
private noncomputable def box815 : List (Fin 30) := [1,5,10,18,23,26,29]
private noncomputable def box816 : List (Fin 30) := [4,5,8,12,23,26,29]
private noncomputable def box817 : List (Fin 30) := [3,5,8,13,21,27,29]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(30,box813),(270,box7),(390,box812),(120,box814),(30,box815),(30,box816),(30,box817)] [] 210
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box818 : List (Fin 30) := [1,5,7,9,13,23,29]
private noncomputable def pos144 := box818 :: pos142
private noncomputable def neg144 := box818 :: seedNeg
private noncomputable def mask144 := fullMask 1 box818 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box818 ||| a) eq142
private noncomputable def box819 : List (Fin 30) := [6,11,13,14,17,23,25]
private noncomputable def box820 : List (Fin 30) := [6,11,12,15,18,21,25]
private noncomputable def box821 : List (Fin 30) := [3,6,10,15,19,24,28]
private noncomputable def box822 : List (Fin 30) := [3,6,8,15,22,25,28]
private noncomputable def box823 : List (Fin 30) := [2,8,14,15,19,22,28]
private noncomputable def box824 : List (Fin 30) := [3,8,11,14,18,22,28]
private noncomputable def box825 : List (Fin 30) := [3,8,12,17,19,21,27]
private noncomputable def box826 : List (Fin 30) := [2,8,10,16,18,25,28]
private noncomputable def box827 : List (Fin 30) := [3,10,13,14,18,22,27]
private noncomputable def box828 : List (Fin 30) := [3,10,12,16,17,22,27]
private noncomputable def box829 : List (Fin 30) := [2,6,15,17,19,25,27]
private noncomputable def box830 : List (Fin 30) := [2,6,14,18,21,22,28]
private noncomputable def box831 : List (Fin 30) := [6,9,12,15,18,22,25]
private noncomputable def box832 : List (Fin 30) := [2,6,10,15,21,25,28]
private noncomputable def leaf145 : SignCertificate.Tree 30 := .leaf [(4620,box818),(4620,box7),(30,box819),(390,box820),(450,box821),(90,box822),(960,box823),(330,box824),(2340,box825),(900,box826),(1170,box827),(240,box828),(870,box829),(930,box830),(900,box831),(960,box832)] [] 4620
private theorem checked145 : leaf145.checkCount tally 6 475020 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 29 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box833 : List (Fin 30) := [2,8,10,13,15,18,22]
private noncomputable def pos146 := box833 :: pos144
private noncomputable def neg146 := box833 :: seedNeg
private noncomputable def mask146 := fullMask 1 box833 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box833 ||| a) eq144
private noncomputable def box834 : List (Fin 30) := [1,5,9,19,22,27,29]
private noncomputable def box835 : List (Fin 30) := [3,6,7,14,20,28,29]
private noncomputable def box836 : List (Fin 30) := [3,6,7,16,19,27,29]
private noncomputable def box837 : List (Fin 30) := [5,7,9,14,19,22,28]
private noncomputable def box838 : List (Fin 30) := [3,6,9,14,22,24,28]
private noncomputable def box839 : List (Fin 30) := [5,7,9,12,19,25,28]
private noncomputable def box840 : List (Fin 30) := [3,7,9,14,19,23,29]
private noncomputable def leaf147 : SignCertificate.Tree 30 := .leaf [(360,box7),(240,box833),(60,box834),(90,box835),(30,box836),(30,box837),(30,box838),(30,box839),(30,box840)] [] 210
private theorem checked147 : leaf147.checkCount tally 6 475020 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 29 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box841 : List (Fin 30) := [0,7,12,17,18,21,28]
private noncomputable def pos148 := box841 :: pos146
private noncomputable def neg148 := box841 :: seedNeg
private noncomputable def mask148 := fullMask 1 box841 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box841 ||| a) eq146
private noncomputable def box842 : List (Fin 30) := [3,6,8,12,14,22,25]
private noncomputable def pos149 := box842 :: pos146
private noncomputable def neg149 := box842 :: neg148
private noncomputable def mask149 := fullMask 1 box842 ||| mask146
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box842 ||| a) eq146
private noncomputable def box843 : List (Fin 30) := [2,9,10,17,22,23,27]
private noncomputable def box844 : List (Fin 30) := [2,5,10,16,19,25,29]
private noncomputable def box845 : List (Fin 30) := [2,5,9,15,21,25,29]
private noncomputable def box846 : List (Fin 30) := [2,8,10,15,18,23,29]
private noncomputable def box847 : List (Fin 30) := [1,5,10,15,23,28,29]
private noncomputable def leaf150 : SignCertificate.Tree 30 := .leaf [(30,box843),(210,box7),(270,box842),(90,box844),(180,box841),(30,box845),(60,box846),(30,box847)] [] 210
private theorem checked150 : leaf150.checkCount tally 6 475020 mask146 pos146 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 29 6 pos146 neg149 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf150 thresholdOK eq146 checked150
private noncomputable def box848 : List (Fin 30) := [3,5,8,10,16,21,25]
private noncomputable def pos151 := box848 :: pos149
private noncomputable def neg151 := box848 :: neg148
private noncomputable def mask151 := fullMask 1 box848 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box848 ||| a) eq149
private noncomputable def box849 : List (Fin 30) := [2,7,11,14,22,23,28]
private noncomputable def box850 : List (Fin 30) := [1,6,13,15,23,26,28]
private noncomputable def box851 : List (Fin 30) := [1,7,12,14,19,27,29]
private noncomputable def box852 : List (Fin 30) := [2,9,11,15,20,23,27]
private noncomputable def box853 : List (Fin 30) := [2,9,12,15,19,23,27]
private noncomputable def box854 : List (Fin 30) := [1,9,12,15,20,23,29]
private noncomputable def box855 : List (Fin 30) := [1,6,9,14,23,28,29]
private noncomputable def box856 : List (Fin 30) := [2,6,13,14,18,24,29]
private noncomputable def box857 : List (Fin 30) := [2,6,13,15,19,24,28]
private noncomputable def box858 : List (Fin 30) := [2,6,14,15,19,22,29]
private noncomputable def leaf152 : SignCertificate.Tree 30 := .leaf [(150,box7),(270,box848),(30,box849),(30,box850),(90,box851),(90,box841),(30,box852),(60,box853),(30,box854),(30,box855),(30,box856),(30,box857),(30,box858)] [] 210
private theorem checked152 : leaf152.checkCount tally 6 475020 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 29 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box859 : List (Fin 30) := [3,6,8,10,14,15,29]
private noncomputable def pos153 := box859 :: pos151
private noncomputable def neg153 := box859 :: neg148
private noncomputable def mask153 := fullMask 1 box859 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box859 ||| a) eq151
private noncomputable def box860 : List (Fin 30) := [2,9,13,16,18,23,27]
private noncomputable def box861 : List (Fin 30) := [5,7,13,17,19,22,25]
private noncomputable def box862 : List (Fin 30) := [2,7,9,19,21,23,28]
private noncomputable def box863 : List (Fin 30) := [5,10,12,13,21,23,25]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(360,box7),(210,box859),(90,box841),(60,box860),(30,box861),(120,box862),(30,box863)] [] 210
private theorem checked154 : leaf154.checkCount tally 6 475020 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box864 : List (Fin 30) := [0,9,10,15,21,22,26]
private noncomputable def pos155 := box864 :: pos153
private noncomputable def neg155 := box864 :: neg148
private noncomputable def mask155 := fullMask 1 box864 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box864 ||| a) eq153
private noncomputable def box865 : List (Fin 30) := [3,5,7,13,18,21,25]
private noncomputable def pos156 := box865 :: pos153
private noncomputable def neg156 := box865 :: neg155
private noncomputable def mask156 := fullMask 1 box865 ||| mask153
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box865 ||| a) eq153
private noncomputable def box866 : List (Fin 30) := [2,9,13,15,17,23,28]
private noncomputable def box867 : List (Fin 30) := [1,6,9,14,23,27,29]
private noncomputable def box868 : List (Fin 30) := [2,6,10,14,17,28,29]
private noncomputable def box869 : List (Fin 30) := [2,8,12,14,17,23,29]
private noncomputable def box870 : List (Fin 30) := [2,9,11,14,17,23,29]
private noncomputable def box871 : List (Fin 30) := [2,6,10,15,19,26,28]
private noncomputable def box872 : List (Fin 30) := [1,6,12,15,19,26,29]
private noncomputable def leaf157 : SignCertificate.Tree 30 := .leaf [(210,box7),(90,box841),(270,box865),(30,box866),(30,box867),(120,box864),(60,box868),(60,box869),(30,box870),(30,box871),(30,box872)] [(60,box800)] 210
private theorem checked157 : leaf157.checkCount tally 6 475020 mask153 pos153 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 29 6 pos153 neg156 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf157 thresholdOK eq153 checked157
private noncomputable def box873 : List (Fin 30) := [1,7,10,13,17,21,25]
private noncomputable def pos158 := box873 :: pos156
private noncomputable def neg158 := box873 :: neg155
private noncomputable def mask158 : Nat := unionDigits% 30 1 1 mask140 [2,6,9,13,15,19,25] [1,5,7,9,13,23,29] [2,8,10,13,15,18,22] [3,6,8,12,14,22,25] [3,5,8,10,16,21,25] [3,6,8,10,14,15,29] [3,5,7,13,18,21,25] [1,7,10,13,17,21,25]
private theorem cached158 : fullMask 1 box873 ||| mask156 = mask158 := by decide +kernel
private theorem eq158 : fullUnion 1 pos158 = mask158 := (congrArg (fun a => fullMask 1 box873 ||| a) eq156).trans cached158
private noncomputable def box874 : List (Fin 30) := [3,5,6,17,22,28,29]
private noncomputable def box875 : List (Fin 30) := [3,6,8,12,19,28,29]
private noncomputable def box876 : List (Fin 30) := [3,6,9,15,19,23,29]
private noncomputable def box877 : List (Fin 30) := [3,5,9,15,21,23,29]
private noncomputable def box878 : List (Fin 30) := [5,6,9,14,19,23,28]
private noncomputable def box879 : List (Fin 30) := [2,5,9,15,22,26,28]
private noncomputable def box880 : List (Fin 30) := [3,5,8,15,18,28,29]
private noncomputable def box881 : List (Fin 30) := [2,5,12,15,19,26,28]
private noncomputable def leaf159 : SignCertificate.Tree 30 := .leaf [(30,box874),(210,box7),(360,box873),(30,box875),(90,box876),(30,box877),(60,box878),(30,box879),(30,box880),(30,box881)] [] 210
private theorem checked159 : leaf159.checkCount tally 6 475020 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 29 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box882 : List (Fin 30) := [2,6,11,13,16,19,23]
private noncomputable def pos160 := box882 :: pos158
private noncomputable def neg160 := box882 :: neg155
private noncomputable def mask160 := fullMask 1 box882 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box882 ||| a) eq158
private noncomputable def box883 : List (Fin 30) := [1,7,8,15,21,27,29]
private noncomputable def box884 : List (Fin 30) := [1,5,9,14,23,28,29]
private noncomputable def box885 : List (Fin 30) := [1,5,8,17,22,27,29]
private noncomputable def box886 : List (Fin 30) := [3,5,8,15,18,27,29]
private noncomputable def box887 : List (Fin 30) := [4,7,10,12,18,24,28]
private noncomputable def box888 : List (Fin 30) := [3,7,10,13,18,25,28]
private noncomputable def box889 : List (Fin 30) := [3,7,8,14,21,25,28]
private noncomputable def box890 : List (Fin 30) := [1,5,9,18,22,25,29]
private noncomputable def box891 : List (Fin 30) := [4,5,8,14,20,27,28]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(150,box7),(240,box882),(30,box883),(30,box884),(120,box864),(30,box885),(60,box886),(30,box887),(60,box888),(60,box889),(60,box890),(30,box891)] [] 210
private theorem checked161 : leaf161.checkCount tally 6 475020 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box892 : List (Fin 30) := [3,6,9,10,14,22,27]
private noncomputable def pos162 := box892 :: pos160
private noncomputable def neg162 := box892 :: neg155
private noncomputable def mask162 := fullMask 1 box892 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box892 ||| a) eq160
private noncomputable def box893 : List (Fin 30) := [5,8,12,15,18,23,25]
private noncomputable def box894 : List (Fin 30) := [5,8,12,16,18,22,25]
private noncomputable def box895 : List (Fin 30) := [2,7,9,13,19,25,29]
private noncomputable def box896 : List (Fin 30) := [2,5,7,16,23,25,29]
private noncomputable def box897 : List (Fin 30) := [2,8,12,14,19,25,27]
private noncomputable def box898 : List (Fin 30) := [1,8,13,15,19,25,28]
private noncomputable def box899 : List (Fin 30) := [2,5,8,18,23,25,28]
private noncomputable def box900 : List (Fin 30) := [2,5,13,15,19,23,29]
private noncomputable def box901 : List (Fin 30) := [1,7,8,19,21,25,29]
private noncomputable def box902 : List (Fin 30) := [2,6,8,15,20,25,29]
private noncomputable def box903 : List (Fin 30) := [3,7,8,15,19,25,28]
private noncomputable def leaf163 : SignCertificate.Tree 30 := .leaf [(1470,box7),(1440,box892),(390,box893),(30,box894),(1170,box841),(210,box895),(270,box896),(30,box897),(180,box898),(60,box899),(720,box900),(30,box120),(120,box901),(150,box902),(30,box903)] [] 1470
private theorem checked163 : leaf163.checkCount tally 6 475020 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 29 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box904 : List (Fin 30) := [2,4,6,9,19,24,26]
private noncomputable def pos164 := box904 :: pos162
private noncomputable def neg164 := box904 :: neg155
private noncomputable def mask164 := fullMask 1 box904 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box904 ||| a) eq162
private noncomputable def box905 : List (Fin 30) := [1,8,13,15,22,23,28]
private noncomputable def box906 : List (Fin 30) := [3,9,11,14,18,23,27]
private noncomputable def box907 : List (Fin 30) := [3,12,14,15,16,20,29]
private noncomputable def box908 : List (Fin 30) := [5,9,13,14,17,23,25]
private noncomputable def box909 : List (Fin 30) := [5,9,12,15,17,22,25]
private noncomputable def box910 : List (Fin 30) := [5,11,13,15,18,20,25]
private noncomputable def box911 : List (Fin 30) := [1,8,11,15,20,23,29]
private noncomputable def box912 : List (Fin 30) := [1,5,12,15,20,25,29]
private noncomputable def box913 : List (Fin 30) := [3,8,12,14,16,22,29]
private noncomputable def box914 : List (Fin 30) := [1,5,11,14,23,25,29]
private noncomputable def leaf165 : SignCertificate.Tree 30 := .leaf [(150,box7),(510,box904),(90,box905),(330,box841),(60,box906),(30,box907),(60,box908),(30,box909),(30,box910),(90,box911),(120,box864),(30,box912),(240,box913),(30,box914)] [] 420
private theorem checked165 : leaf165.checkCount tally 6 475020 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 29 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box915 : List (Fin 30) := [1,3,8,13,17,22,29]
private noncomputable def pos166 := box915 :: pos164
private noncomputable def neg166 := box915 :: neg155
private noncomputable def mask166 := fullMask 1 box915 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box915 ||| a) eq164
private noncomputable def box916 : List (Fin 30) := [5,7,9,14,18,22,28]
private noncomputable def box917 : List (Fin 30) := [2,8,10,15,19,23,28]
private noncomputable def box918 : List (Fin 30) := [2,7,10,15,18,25,28]
private noncomputable def box919 : List (Fin 30) := [5,7,9,12,21,24,27]
private noncomputable def box920 : List (Fin 30) := [2,7,11,15,19,25,27]
private noncomputable def box921 : List (Fin 30) := [5,9,11,14,18,23,25]
private noncomputable def box922 : List (Fin 30) := [5,8,10,15,19,23,25]
private noncomputable def box923 : List (Fin 30) := [4,6,10,14,18,25,27]
private noncomputable def box924 : List (Fin 30) := [5,6,11,14,18,23,27]
private noncomputable def box925 : List (Fin 30) := [2,6,9,18,21,23,28]
private noncomputable def box926 : List (Fin 30) := [5,6,10,15,19,21,28]
private noncomputable def box927 : List (Fin 30) := [5,7,10,14,18,21,28]
private noncomputable def box928 : List (Fin 30) := [4,7,10,14,19,21,28]
private noncomputable def box929 : List (Fin 30) := [5,6,10,12,19,24,28]
private noncomputable def box930 : List (Fin 30) := [2,7,12,16,19,23,27]
private noncomputable def box931 : List (Fin 30) := [6,9,12,14,18,21,25]
private noncomputable def box932 : List (Fin 30) := [2,6,10,16,21,25,27]
private noncomputable def box933 : List (Fin 30) := [2,7,9,14,20,25,28]
private noncomputable def leaf167 : SignCertificate.Tree 30 := .leaf [(540,box7),(30,box916),(630,box915),(90,box917),(30,box918),(60,box919),(240,box920),(60,box921),(30,box922),(60,box923),(180,box924),(90,box925),(150,box926),(90,box927),(30,box928),(30,box929),(60,box930),(90,box931),(30,box932),(90,box933),(90,box864)] [] 630
private theorem checked167 : leaf167.checkCount tally 6 475020 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 29 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box934 : List (Fin 30) := [1,3,6,9,21,25,28]
private noncomputable def pos168 := box934 :: pos166
private noncomputable def neg168 := box934 :: neg155
private noncomputable def mask168 := fullMask 1 box934 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box934 ||| a) eq166
private noncomputable def box935 : List (Fin 30) := [5,7,13,17,19,22,24]
private noncomputable def box936 : List (Fin 30) := [7,11,13,14,17,19,26]
private noncomputable def box937 : List (Fin 30) := [5,10,12,14,17,18,29]
private noncomputable def box938 : List (Fin 30) := [2,10,12,16,18,22,27]
private noncomputable def box939 : List (Fin 30) := [2,8,12,13,19,22,29]
private noncomputable def box940 : List (Fin 30) := [2,8,11,15,19,23,27]
private noncomputable def box941 : List (Fin 30) := [5,7,11,14,17,22,27]
private noncomputable def box942 : List (Fin 30) := [5,7,13,15,17,20,27]
private noncomputable def box943 : List (Fin 30) := [4,8,12,14,17,19,29]
private noncomputable def box944 : List (Fin 30) := [2,7,11,14,18,23,29]
private noncomputable def box945 : List (Fin 30) := [5,10,14,17,18,22,23]
private noncomputable def box946 : List (Fin 30) := [5,9,12,15,18,22,24]
private noncomputable def box947 : List (Fin 30) := [7,10,13,14,16,19,27]
private noncomputable def box948 : List (Fin 30) := [5,8,12,15,18,19,27]
private noncomputable def box949 : List (Fin 30) := [5,8,10,13,17,20,29]
private noncomputable def box950 : List (Fin 30) := [2,8,10,16,17,23,29]
private noncomputable def box951 : List (Fin 30) := [5,8,10,14,17,22,27]
private noncomputable def leaf169 : SignCertificate.Tree 30 := .leaf [(180,box935),(2100,box934),(1650,box7),(60,box936),(180,box937),(60,box938),(210,box939),(630,box940),(360,box941),(330,box942),(390,box864),(60,box841),(330,box943),(120,box580),(900,box944),(150,box945),(270,box946),(90,box947),(480,box948),(120,box949),(300,box950),(30,box951)] [] 2100
private theorem checked169 : leaf169.checkCount tally 6 475020 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 29 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box952 : List (Fin 30) := [2,5,9,14,15,22,27]
private noncomputable def pos170 := box952 :: pos168
private noncomputable def neg170 := box952 :: neg155
private noncomputable def mask170 := fullMask 1 box952 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box952 ||| a) eq168
private noncomputable def box953 : List (Fin 30) := [3,7,10,13,19,22,29]
private noncomputable def box954 : List (Fin 30) := [3,6,8,13,19,25,29]
private noncomputable def box955 : List (Fin 30) := [4,6,8,13,18,24,29]
private noncomputable def box956 : List (Fin 30) := [3,6,10,12,20,25,28]
private noncomputable def box957 : List (Fin 30) := [6,8,11,13,19,23,25]
private noncomputable def box958 : List (Fin 30) := [3,8,10,19,22,23,25]
private noncomputable def leaf171 : SignCertificate.Tree 30 := .leaf [(30,box953),(60,box864),(180,box841),(180,box7),(210,box952),(120,box954),(30,box955),(30,box956),(30,box957),(30,box958)] [] 210
private theorem checked171 : leaf171.checkCount tally 6 475020 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 29 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box959 : List (Fin 30) := [1,3,7,13,17,25,29]
private noncomputable def pos172 := box959 :: pos170
private noncomputable def neg172 := box959 :: neg155
private noncomputable def mask172 := fullMask 1 box959 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box959 ||| a) eq170
private noncomputable def box960 : List (Fin 30) := [2,6,10,15,19,24,28]
private noncomputable def box961 : List (Fin 30) := [5,6,11,12,18,23,28]
private noncomputable def box962 : List (Fin 30) := [2,6,12,16,19,22,28]
private noncomputable def box963 : List (Fin 30) := [4,6,9,14,20,22,28]
private noncomputable def box964 : List (Fin 30) := [5,8,10,14,17,21,27]
private noncomputable def box965 : List (Fin 30) := [5,9,12,17,19,21,23]
private noncomputable def box966 : List (Fin 30) := [2,9,12,14,19,23,27]
private noncomputable def box967 : List (Fin 30) := [5,8,11,15,19,22,24]
private noncomputable def box968 : List (Fin 30) := [5,6,9,15,19,23,27]
private noncomputable def box969 : List (Fin 30) := [2,8,10,14,20,23,28]
private noncomputable def leaf173 : SignCertificate.Tree 30 := .leaf [(30,box960),(60,box864),(150,box7),(60,box286),(210,box959),(30,box961),(60,box962),(60,box963),(90,box964),(30,box965),(30,box966),(30,box967),(30,box968),(30,box969)] [] 210
private theorem checked173 : leaf173.checkCount tally 6 475020 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 29 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box970 : List (Fin 30) := [2,3,7,10,14,27,29]
private noncomputable def pos174 := box970 :: pos172
private noncomputable def neg174 := box970 :: neg155
private noncomputable def mask174 : Nat := unionDigits% 30 1 1 mask158 [2,6,11,13,16,19,23] [3,6,9,10,14,22,27] [2,4,6,9,19,24,26] [1,3,8,13,17,22,29] [1,3,6,9,21,25,28] [2,5,9,14,15,22,27] [1,3,7,13,17,25,29] [2,3,7,10,14,27,29]
private theorem cached174 : fullMask 1 box970 ||| mask172 = mask174 := by decide +kernel
private theorem eq174 : fullUnion 1 pos174 = mask174 := (congrArg (fun a => fullMask 1 box970 ||| a) eq172).trans cached174
private noncomputable def box971 : List (Fin 30) := [5,9,13,15,19,21,23]
private noncomputable def box972 : List (Fin 30) := [5,6,9,19,22,23,25]
private noncomputable def box973 : List (Fin 30) := [5,8,9,15,19,23,25]
private noncomputable def box974 : List (Fin 30) := [5,6,12,15,20,22,25]
private noncomputable def box975 : List (Fin 30) := [6,8,11,13,18,22,25]
private noncomputable def box976 : List (Fin 30) := [1,6,9,18,21,25,28]
private noncomputable def box977 : List (Fin 30) := [1,6,13,17,19,24,28]
private noncomputable def box978 : List (Fin 30) := [5,6,13,17,19,21,25]
private noncomputable def box979 : List (Fin 30) := [4,6,13,15,19,23,25]
private noncomputable def box980 : List (Fin 30) := [1,6,9,16,23,25,28]
private noncomputable def box981 : List (Fin 30) := [6,9,13,16,17,22,23]
private noncomputable def leaf175 : SignCertificate.Tree 30 := .leaf [(390,box7),(420,box970),(180,box971),(300,box841),(30,box972),(60,box973),(30,box864),(60,box974),(60,box975),(60,box976),(30,box977),(30,box978),(90,box979),(30,box980),(30,box981)] [] 420
private theorem checked175 : leaf175.checkCount tally 6 475020 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 29 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box982 : List (Fin 30) := [1,6,8,10,19,23,28]
private noncomputable def pos176 := box982 :: pos174
private noncomputable def neg176 := box982 :: neg155
private noncomputable def mask176 := fullMask 1 box982 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box982 ||| a) eq174
private noncomputable def box983 : List (Fin 30) := [2,5,13,15,20,24,27]
private noncomputable def box984 : List (Fin 30) := [2,7,12,14,17,22,29]
private noncomputable def box985 : List (Fin 30) := [3,5,12,14,18,22,29]
private noncomputable def box986 : List (Fin 30) := [3,7,12,13,17,21,29]
private noncomputable def box987 : List (Fin 30) := [4,7,13,15,18,21,25]
private noncomputable def box988 : List (Fin 30) := [4,9,12,15,17,21,25]
private noncomputable def box989 : List (Fin 30) := [2,5,9,15,18,26,29]
private noncomputable def box990 : List (Fin 30) := [2,7,11,15,18,24,27]
private noncomputable def box991 : List (Fin 30) := [2,6,9,14,18,25,29]
private noncomputable def box992 : List (Fin 30) := [3,9,12,15,18,22,25]
private noncomputable def box993 : List (Fin 30) := [5,7,9,13,17,21,29]
private noncomputable def box994 : List (Fin 30) := [2,5,9,18,21,22,29]
private noncomputable def box995 : List (Fin 30) := [3,5,9,16,21,24,27]
private noncomputable def box996 : List (Fin 30) := [3,9,12,14,17,21,27]
private noncomputable def leaf177 : SignCertificate.Tree 30 := .leaf [(360,box983),(1860,box7),(2100,box982),(840,box984),(720,box985),(150,box986),(210,box987),(240,box988),(240,box864),(120,box989),(660,box990),(90,box991),(270,box992),(150,box993),(30,box994),(510,box995),(450,box996)] [] 2100
private theorem checked177 : leaf177.checkCount tally 6 475020 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 29 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box997 : List (Fin 30) := [1,7,10,12,17,23,27]
private noncomputable def pos178 := box997 :: pos176
private noncomputable def neg178 := box997 :: neg155
private noncomputable def mask178 := fullMask 1 box997 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box997 ||| a) eq176
private noncomputable def box998 : List (Fin 30) := [5,8,12,15,18,19,25]
private noncomputable def box999 : List (Fin 30) := [2,8,13,14,18,21,28]
private noncomputable def box1000 : List (Fin 30) := [2,6,9,15,19,25,28]
private noncomputable def box1001 : List (Fin 30) := [3,6,9,14,19,22,29]
private noncomputable def box1002 : List (Fin 30) := [2,5,9,13,20,25,29]
private noncomputable def box1003 : List (Fin 30) := [2,5,8,15,22,25,28]
private noncomputable def box1004 : List (Fin 30) := [3,5,12,15,18,21,29]
private noncomputable def box1005 : List (Fin 30) := [3,6,8,17,21,22,28]
private noncomputable def leaf179 : SignCertificate.Tree 30 := .leaf [(210,box7),(210,box997),(30,box998),(60,box999),(60,box1000),(120,box1001),(30,box1002),(60,box1003),(60,box1004),(30,box1005),(30,box700)] [] 210
private theorem checked179 : leaf179.checkCount tally 6 475020 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 29 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1006 : List (Fin 30) := [5,8,10,12,15,18,23]
private noncomputable def pos180 := box1006 :: pos178
private noncomputable def neg180 := box1006 :: neg155
private noncomputable def mask180 := fullMask 1 box1006 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1006 ||| a) eq178
private noncomputable def box1007 : List (Fin 30) := [2,3,9,13,25,27,29]
private noncomputable def box1008 : List (Fin 30) := [3,6,9,14,18,22,29]
private noncomputable def box1009 : List (Fin 30) := [2,6,7,14,21,25,29]
private noncomputable def box1010 : List (Fin 30) := [2,3,9,17,22,27,28]
private noncomputable def box1011 : List (Fin 30) := [2,7,9,14,21,25,27]
private noncomputable def box1012 : List (Fin 30) := [1,6,9,14,22,27,28]
private noncomputable def box1013 : List (Fin 30) := [1,3,12,16,22,25,29]
private noncomputable def box1014 : List (Fin 30) := [1,3,13,19,22,25,28]
private noncomputable def box1015 : List (Fin 30) := [1,6,12,17,19,26,27]
private noncomputable def leaf181 : SignCertificate.Tree 30 := .leaf [(210,box7),(90,box841),(210,box1006),(30,box1007),(60,box1008),(90,box1009),(60,box1010),(30,box1011),(30,box1012),(30,box1013),(30,box1014),(30,box1015)] [] 210
private theorem checked181 : leaf181.checkCount tally 6 475020 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 29 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1016 : List (Fin 30) := [2,7,9,13,18,22,28]
private noncomputable def pos182 := box1016 :: pos180
private noncomputable def neg182 := box1016 :: neg155
private noncomputable def mask182 := fullMask 1 box1016 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1016 ||| a) eq180
private noncomputable def box1017 : List (Fin 30) := [1,5,6,17,21,26,29]
private noncomputable def box1018 : List (Fin 30) := [3,7,9,14,19,22,27]
private noncomputable def box1019 : List (Fin 30) := [2,6,11,13,19,21,29]
private noncomputable def box1020 : List (Fin 30) := [3,5,9,15,18,25,27]
private noncomputable def box1021 : List (Fin 30) := [3,6,12,15,18,23,25]
private noncomputable def box1022 : List (Fin 30) := [3,6,10,14,18,23,27]
private noncomputable def box1023 : List (Fin 30) := [3,5,9,14,17,23,29]
private noncomputable def box1024 : List (Fin 30) := [5,7,12,13,17,22,25]
private noncomputable def box1025 : List (Fin 30) := [1,6,8,14,21,25,29]
private noncomputable def box1026 : List (Fin 30) := [1,5,10,17,19,25,28]
private noncomputable def box1027 : List (Fin 30) := [1,8,12,15,19,23,27]
private noncomputable def box1028 : List (Fin 30) := [3,6,10,15,17,21,28]
private noncomputable def box1029 : List (Fin 30) := [2,8,10,15,19,21,27]
private noncomputable def box1030 : List (Fin 30) := [1,5,10,13,21,25,29]
private noncomputable def box1031 : List (Fin 30) := [5,7,10,12,19,21,27]
private noncomputable def box1032 : List (Fin 30) := [3,5,8,12,19,24,29]
private noncomputable def box1033 : List (Fin 30) := [2,5,8,14,19,24,29]
private noncomputable def box1034 : List (Fin 30) := [1,7,12,15,18,21,29]
private noncomputable def box1035 : List (Fin 30) := [2,8,12,14,17,22,27]
private noncomputable def box1036 : List (Fin 30) := [2,7,10,15,19,22,27]
private noncomputable def box1037 : List (Fin 30) := [1,6,11,14,19,23,29]
private noncomputable def leaf183 : SignCertificate.Tree 30 := .leaf [(180,box1017),(5880,box7),(60,box1018),(90,box1019),(3720,box1016),(390,box1020),(420,box1021),(1200,box1022),(1710,box1023),(1440,box1024),(1710,box1025),(660,box1026),(1770,box1027),(1500,box1028),(1380,box1029),(630,box1030),(240,box1031),(600,box1032),(30,box1033),(150,box1034),(390,box1035),(270,box1036),(780,box1037)] [] 5880
private theorem checked183 : leaf183.checkCount tally 6 475020 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 29 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1038 : List (Fin 30) := [1,8,10,13,22,23,27]
private noncomputable def box1039 : List (Fin 30) := [1,8,10,13,17,23,29]
private noncomputable def box1040 : List (Fin 30) := [1,7,9,15,19,24,27]
private noncomputable def box1041 : List (Fin 30) := [3,5,6,14,19,23,29]
private noncomputable def box1042 : List (Fin 30) := [3,5,6,13,19,26,28]
private noncomputable def box1043 : List (Fin 30) := [3,5,6,10,22,27,28]
private noncomputable def box1044 : List (Fin 30) := [2,4,5,14,19,28,29]
private noncomputable def box1045 : List (Fin 30) := [4,5,6,16,20,24,26]
private noncomputable def box1046 : List (Fin 30) := [0,9,12,15,20,21,28]
private noncomputable def box1047 : List (Fin 30) := [0,9,12,14,18,21,29]
private noncomputable def box1048 : List (Fin 30) := [2,4,12,18,19,22,25]
private noncomputable def box1049 : List (Fin 30) := [3,4,10,17,20,22,25]
private noncomputable def box1050 : List (Fin 30) := [2,4,11,17,21,22,25]
private noncomputable def box1051 : List (Fin 30) := [3,4,11,17,20,21,25]
private noncomputable def box1052 : List (Fin 30) := [6,7,11,14,16,18,25]
private noncomputable def box1053 : List (Fin 30) := [7,10,11,14,17,18,22]
private noncomputable def box1054 : List (Fin 30) := [7,9,11,14,15,18,24]
private noncomputable def box1055 : List (Fin 30) := [6,9,10,14,15,18,26]
private noncomputable def box1056 : List (Fin 30) := [1,3,5,18,23,26,28]
private noncomputable def box1057 : List (Fin 30) := [0,2,8,15,23,27,29]
private noncomputable def box1058 : List (Fin 30) := [1,2,8,16,22,26,28]
private noncomputable def leaf184 : SignCertificate.Tree 30 := .leaf [(1470,box1038),(4140,box1039),(3210,box1040),(1710,box1041),(3210,box1042),(1260,box1043),(240,box1044),(360,box1045),(2130,box1046),(1500,box1047),(450,box1048),(390,box1049),(3210,box1050),(1980,box1051),(2790,box1052),(330,box1053),(1290,box1054),(960,box1055),(270,box1056),(1230,box1057),(1710,box1058),(3960,box7)] [] 8820
private theorem checked184 : leaf184.checkCount tally 6 475020 mask182 pos182 neg155 := by decide +kernel
private theorem ok184 : SignCertificate.Excludes 29 6 pos182 neg155 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf184 thresholdOK eq182 checked184
private theorem ok182 : SignCertificate.Excludes 29 6 pos180 neg155 := SignCertificate.splitExcludes box1016 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 29 6 pos178 neg155 := SignCertificate.splitExcludes box1006 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 29 6 pos176 neg155 := SignCertificate.splitExcludes box997 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 29 6 pos174 neg155 := SignCertificate.splitExcludes box982 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 29 6 pos172 neg155 := SignCertificate.splitExcludes box970 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 29 6 pos170 neg155 := SignCertificate.splitExcludes box959 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 29 6 pos168 neg155 := SignCertificate.splitExcludes box952 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 29 6 pos166 neg155 := SignCertificate.splitExcludes box934 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 29 6 pos164 neg155 := SignCertificate.splitExcludes box915 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 29 6 pos162 neg155 := SignCertificate.splitExcludes box904 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 29 6 pos160 neg155 := SignCertificate.splitExcludes box892 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 29 6 pos158 neg155 := SignCertificate.splitExcludes box882 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 29 6 pos156 neg155 := SignCertificate.splitExcludes box873 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 29 6 pos153 neg155 := SignCertificate.splitExcludes box865 (by decide) ok158 ok157
private noncomputable def box1059 : List (Fin 30) := [1,3,9,12,17,21,29]
private noncomputable def pos185 := box1059 :: pos155
private noncomputable def neg185 := box1059 :: neg148
private noncomputable def mask185 : Nat := unionDigits% 30 1 1 mask140 [2,6,9,13,15,19,25] [1,5,7,9,13,23,29] [2,8,10,13,15,18,22] [3,6,8,12,14,22,25] [3,5,8,10,16,21,25] [3,6,8,10,14,15,29] [0,9,10,15,21,22,26] [1,3,9,12,17,21,29]
private theorem cached185 : fullMask 1 box1059 ||| mask155 = mask185 := by decide +kernel
private theorem eq185 : fullUnion 1 pos185 = mask185 := (congrArg (fun a => fullMask 1 box1059 ||| a) eq155).trans cached185
private noncomputable def box1060 : List (Fin 30) := [2,7,12,16,18,25,27]
private noncomputable def box1061 : List (Fin 30) := [5,7,8,13,18,25,28]
private noncomputable def box1062 : List (Fin 30) := [6,7,8,15,22,25,26]
private noncomputable def box1063 : List (Fin 30) := [4,7,8,15,19,23,28]
private noncomputable def box1064 : List (Fin 30) := [4,7,10,14,18,23,27]
private noncomputable def box1065 : List (Fin 30) := [6,7,10,13,19,22,27]
private noncomputable def box1066 : List (Fin 30) := [5,6,10,15,19,22,27]
private noncomputable def box1067 : List (Fin 30) := [5,8,11,14,19,23,25]
private noncomputable def box1068 : List (Fin 30) := [2,6,13,15,19,23,28]
private noncomputable def box1069 : List (Fin 30) := [2,7,10,15,19,24,28]
private noncomputable def box1070 : List (Fin 30) := [2,6,10,15,19,25,28]
private noncomputable def box1071 : List (Fin 30) := [2,7,8,17,20,25,28]
private noncomputable def box1072 : List (Fin 30) := [2,8,13,15,18,22,28]
private noncomputable def box1073 : List (Fin 30) := [6,7,11,15,20,22,25]
private noncomputable def box1074 : List (Fin 30) := [5,7,13,16,18,22,25]
private noncomputable def box1075 : List (Fin 30) := [5,8,10,14,18,21,27]
private noncomputable def box1076 : List (Fin 30) := [2,8,12,14,21,23,27]
private noncomputable def box1077 : List (Fin 30) := [5,6,8,14,21,25,27]
private noncomputable def leaf186 : SignCertificate.Tree 30 := .leaf [(30,box1060),(960,box7),(1050,box1059),(60,box1061),(90,box1062),(30,box1063),(420,box1064),(90,box1065),(90,box1066),(210,box1067),(240,box1068),(90,box1069),(300,box1070),(60,box1071),(180,box1072),(30,box1073),(90,box841),(60,box1074),(60,box1075),(150,box1076),(210,box1077)] [] 1050
private theorem checked186 : leaf186.checkCount tally 6 475020 mask155 pos155 neg185 := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 29 6 pos155 neg185 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf186 thresholdOK eq155 checked186
private noncomputable def box1078 : List (Fin 30) := [2,5,8,10,13,23,29]
private noncomputable def pos187 := box1078 :: pos185
private noncomputable def neg187 := box1078 :: neg148
private noncomputable def mask187 := fullMask 1 box1078 ||| mask185
private theorem eq187 : fullUnion 1 pos187 = mask187 := congrArg (fun a => fullMask 1 box1078 ||| a) eq185
private noncomputable def box1079 : List (Fin 30) := [3,7,13,14,19,22,27]
private noncomputable def box1080 : List (Fin 30) := [3,6,9,15,18,25,28]
private noncomputable def box1081 : List (Fin 30) := [6,8,14,15,18,22,24]
private noncomputable def box1082 : List (Fin 30) := [3,5,9,16,22,25,27]
private noncomputable def leaf188 : SignCertificate.Tree 30 := .leaf [(270,box7),(210,box1078),(150,box841),(120,box1079),(60,box1080),(60,box1081),(30,box1082)] [] 210
private theorem checked188 : leaf188.checkCount tally 6 475020 mask185 pos185 neg187 := by decide +kernel
private theorem ok188 : SignCertificate.Excludes 29 6 pos185 neg187 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf188 thresholdOK eq185 checked188
private noncomputable def box1083 : List (Fin 30) := [2,3,6,9,13,27,29]
private noncomputable def pos189 := box1083 :: pos187
private noncomputable def neg189 := box1083 :: neg148
private noncomputable def mask189 := fullMask 1 box1083 ||| mask187
private theorem eq189 : fullUnion 1 pos189 = mask189 := congrArg (fun a => fullMask 1 box1083 ||| a) eq187
private noncomputable def box1084 : List (Fin 30) := [5,8,12,15,17,22,25]
private noncomputable def box1085 : List (Fin 30) := [6,8,13,18,19,22,23]
private noncomputable def box1086 : List (Fin 30) := [4,8,10,15,21,23,25]
private noncomputable def box1087 : List (Fin 30) := [5,9,13,14,19,22,24]
private noncomputable def box1088 : List (Fin 30) := [4,9,12,15,19,23,24]
private noncomputable def box1089 : List (Fin 30) := [9,10,14,15,18,21,23]
private noncomputable def leaf190 : SignCertificate.Tree 30 := .leaf [(210,box1083),(210,box7),(60,box1084),(30,box1085),(210,box841),(90,box1086),(30,box1087),(30,box1088),(30,box1089)] [] 210
private theorem checked190 : leaf190.checkCount tally 6 475020 mask187 pos187 neg189 := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 29 6 pos187 neg189 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf190 thresholdOK eq187 checked190
private noncomputable def box1090 : List (Fin 30) := [1,5,7,10,19,22,29]
private noncomputable def pos191 := box1090 :: pos189
private noncomputable def neg191 := box1090 :: neg148
private noncomputable def mask191 := fullMask 1 box1090 ||| mask189
private theorem eq191 : fullUnion 1 pos191 = mask191 := congrArg (fun a => fullMask 1 box1090 ||| a) eq189
private noncomputable def box1091 : List (Fin 30) := [3,9,12,14,18,21,27]
private noncomputable def box1092 : List (Fin 30) := [2,9,13,15,18,21,28]
private noncomputable def box1093 : List (Fin 30) := [3,6,12,13,17,25,28]
private noncomputable def box1094 : List (Fin 30) := [2,6,9,15,20,25,28]
private noncomputable def box1095 : List (Fin 30) := [2,8,12,15,17,25,27]
private noncomputable def box1096 : List (Fin 30) := [3,8,11,14,17,23,27]
private noncomputable def box1097 : List (Fin 30) := [2,6,8,18,23,25,27]
private noncomputable def box1098 : List (Fin 30) := [4,8,12,14,18,23,25]
private noncomputable def box1099 : List (Fin 30) := [3,6,11,15,17,23,28]
private noncomputable def box1100 : List (Fin 30) := [5,6,13,16,18,23,25]
private noncomputable def leaf192 : SignCertificate.Tree 30 := .leaf [(420,box7),(420,box1090),(90,box1091),(180,box1092),(60,box1093),(150,box1094),(60,box1095),(240,box1096),(30,box1097),(90,box1098),(30,box1099),(30,box1100)] [] 420
private theorem checked192 : leaf192.checkCount tally 6 475020 mask189 pos189 neg191 := by decide +kernel
private theorem ok192 : SignCertificate.Excludes 29 6 pos189 neg191 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf192 thresholdOK eq189 checked192
private noncomputable def box1101 : List (Fin 30) := [3,7,9,13,17,19,23]
private noncomputable def pos193 := box1101 :: pos191
private noncomputable def neg193 := box1101 :: neg148
private noncomputable def mask193 := fullMask 1 box1101 ||| mask191
private theorem eq193 : fullUnion 1 pos193 = mask193 := congrArg (fun a => fullMask 1 box1101 ||| a) eq191
private noncomputable def box1102 : List (Fin 30) := [1,6,10,15,19,27,29]
private noncomputable def box1103 : List (Fin 30) := [1,6,10,17,19,25,29]
private noncomputable def box1104 : List (Fin 30) := [1,6,11,13,20,27,29]
private noncomputable def box1105 : List (Fin 30) := [5,8,12,14,15,22,27]
private noncomputable def box1106 : List (Fin 30) := [1,5,11,15,21,25,29]
private noncomputable def box1107 : List (Fin 30) := [2,5,8,14,22,25,29]
private noncomputable def box1108 : List (Fin 30) := [1,8,12,14,20,25,28]
private noncomputable def box1109 : List (Fin 30) := [2,6,10,12,21,27,28]
private noncomputable def box1110 : List (Fin 30) := [5,6,9,14,18,22,28]
private noncomputable def box1111 : List (Fin 30) := [1,6,11,15,22,25,28]
private noncomputable def box1112 : List (Fin 30) := [2,6,10,15,18,25,28]
private noncomputable def box1113 : List (Fin 30) := [2,5,10,15,22,26,27]
private noncomputable def box1114 : List (Fin 30) := [1,5,9,14,22,28,29]
private noncomputable def leaf194 : SignCertificate.Tree 30 := .leaf [(90,box1102),(30,box1103),(60,box1104),(120,box841),(420,box7),(420,box1101),(90,box1105),(30,box1106),(180,box1107),(30,box1108),(60,box1109),(30,box1110),(30,box1111),(120,box1112),(60,box1113),(30,box1114)] [] 420
private theorem checked194 : leaf194.checkCount tally 6 475020 mask191 pos191 neg193 := by decide +kernel
private theorem ok194 : SignCertificate.Excludes 29 6 pos191 neg193 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf194 thresholdOK eq191 checked194
private noncomputable def pos195 := box607 :: pos193
private noncomputable def neg195 := box607 :: neg148
private noncomputable def mask195 := fullMask 1 box607 ||| mask193
private theorem eq195 : fullUnion 1 pos195 = mask195 := congrArg (fun a => fullMask 1 box607 ||| a) eq193
private noncomputable def box1115 : List (Fin 30) := [4,9,12,14,19,23,24]
private noncomputable def box1116 : List (Fin 30) := [3,7,9,14,19,25,27]
private noncomputable def box1117 : List (Fin 30) := [4,5,10,14,19,23,28]
private noncomputable def box1118 : List (Fin 30) := [1,9,14,17,19,23,27]
private noncomputable def box1119 : List (Fin 30) := [3,9,12,15,19,22,25]
private noncomputable def box1120 : List (Fin 30) := [3,5,9,14,21,24,28]
private noncomputable def leaf196 : SignCertificate.Tree 30 := .leaf [(120,box841),(270,box7),(210,box607),(30,box1115),(90,box689),(30,box1116),(30,box1117),(60,box1118),(30,box1119),(60,box1120)] [(30,box864)] 210
private theorem checked196 : leaf196.checkCount tally 6 475020 mask193 pos193 neg195 := by decide +kernel
private theorem ok196 : SignCertificate.Excludes 29 6 pos193 neg195 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf196 thresholdOK eq193 checked196
private noncomputable def box1121 : List (Fin 30) := [2,5,9,13,19,23,25]
private noncomputable def pos197 := box1121 :: pos195
private noncomputable def neg197 := box1121 :: neg148
private noncomputable def mask197 := fullMask 1 box1121 ||| mask195
private theorem eq197 : fullUnion 1 pos197 = mask197 := congrArg (fun a => fullMask 1 box1121 ||| a) eq195
private noncomputable def box1122 : List (Fin 30) := [3,6,13,15,20,21,27]
private noncomputable def box1123 : List (Fin 30) := [3,7,10,14,17,22,29]
private noncomputable def box1124 : List (Fin 30) := [3,6,12,15,18,22,27]
private noncomputable def box1125 : List (Fin 30) := [6,8,11,13,15,22,27]
private noncomputable def box1126 : List (Fin 30) := [3,8,13,14,15,24,28]
private noncomputable def box1127 : List (Fin 30) := [1,8,10,15,17,27,29]
private noncomputable def box1128 : List (Fin 30) := [3,6,8,14,20,24,28]
private noncomputable def box1129 : List (Fin 30) := [1,6,8,14,23,26,29]
private noncomputable def box1130 : List (Fin 30) := [1,5,8,14,22,28,29]
private noncomputable def box1131 : List (Fin 30) := [4,6,13,15,17,20,28]
private noncomputable def box1132 : List (Fin 30) := [3,4,8,14,21,25,29]
private noncomputable def box1133 : List (Fin 30) := [4,6,8,15,21,22,28]
private noncomputable def box1134 : List (Fin 30) := [1,7,8,14,22,26,29]
private noncomputable def box1135 : List (Fin 30) := [1,6,10,15,21,24,29]
private noncomputable def box1136 : List (Fin 30) := [4,7,11,14,17,21,27]
private noncomputable def box1137 : List (Fin 30) := [6,8,10,14,16,21,27]
private noncomputable def leaf198 : SignCertificate.Tree 30 := .leaf [(90,box1122),(690,box841),(930,box7),(1320,box1121),(240,box1123),(360,box1124),(90,box1125),(30,box1126),(360,box1127),(30,box1128),(30,box1129),(240,box1130),(30,box1131),(30,box1132),(30,box1133),(90,box1134),(60,box1135),(30,box1136),(120,box1137)] [(300,box800)] 1050
private theorem checked198 : leaf198.checkCount tally 6 475020 mask195 pos195 neg197 := by decide +kernel
private theorem ok198 : SignCertificate.Excludes 29 6 pos195 neg197 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf198 thresholdOK eq195 checked198
private noncomputable def box1138 : List (Fin 30) := [1,6,9,15,17,22,27]
private noncomputable def pos199 := box1138 :: pos197
private noncomputable def neg199 := box1138 :: neg148
private noncomputable def mask199 := fullMask 1 box1138 ||| mask197
private theorem eq199 : fullUnion 1 pos199 = mask199 := congrArg (fun a => fullMask 1 box1138 ||| a) eq197
private noncomputable def box1139 : List (Fin 30) := [3,6,10,13,17,25,28]
private noncomputable def box1140 : List (Fin 30) := [3,5,8,14,19,25,29]
private noncomputable def box1141 : List (Fin 30) := [3,5,8,13,20,25,29]
private noncomputable def box1142 : List (Fin 30) := [2,4,10,13,21,25,29]
private noncomputable def box1143 : List (Fin 30) := [2,5,8,13,21,26,29]
private noncomputable def box1144 : List (Fin 30) := [2,8,10,14,19,23,28]
private noncomputable def box1145 : List (Fin 30) := [2,7,12,14,18,21,29]
private noncomputable def box1146 : List (Fin 30) := [2,8,10,13,18,23,29]
private noncomputable def box1147 : List (Fin 30) := [3,5,10,12,21,25,28]
private noncomputable def box1148 : List (Fin 30) := [3,8,12,17,19,21,25]
private noncomputable def box1149 : List (Fin 30) := [5,7,12,13,19,23,25]
private noncomputable def box1150 : List (Fin 30) := [3,5,11,14,19,23,28]
private noncomputable def box1151 : List (Fin 30) := [3,8,10,13,18,22,28]
private noncomputable def box1152 : List (Fin 30) := [3,7,10,12,18,24,28]
private noncomputable def box1153 : List (Fin 30) := [3,7,10,14,19,21,28]
private noncomputable def leaf200 : SignCertificate.Tree 30 := .leaf [(30,box1139),(30,box841),(390,box7),(450,box1138),(60,box1140),(90,box1141),(60,box1142),(30,box1143),(120,box1144),(150,box1145),(30,box1146),(30,box1147),(30,box1148),(120,box1149),(60,box1150),(60,box1151),(30,box1152),(30,box1153)] [] 420
private theorem checked200 : leaf200.checkCount tally 6 475020 mask197 pos197 neg199 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 29 6 pos197 neg199 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf200 thresholdOK eq197 checked200
private noncomputable def box1154 : List (Fin 30) := [5,7,9,12,17,19,23]
private noncomputable def pos201 := box1154 :: pos199
private noncomputable def neg201 := box1154 :: neg148
private noncomputable def mask201 : Nat := unionDigits% 30 1 1 mask185 [2,5,8,10,13,23,29] [2,3,6,9,13,27,29] [1,5,7,10,19,22,29] [3,7,9,13,17,19,23] [2,6,7,10,15,22,29] [2,5,9,13,19,23,25] [1,6,9,15,17,22,27] [5,7,9,12,17,19,23]
private theorem cached201 : fullMask 1 box1154 ||| mask199 = mask201 := by decide +kernel
private theorem eq201 : fullUnion 1 pos201 = mask201 := (congrArg (fun a => fullMask 1 box1154 ||| a) eq199).trans cached201
private noncomputable def box1155 : List (Fin 30) := [2,5,9,15,20,25,28]
private noncomputable def box1156 : List (Fin 30) := [3,10,12,14,18,22,25]
private noncomputable def box1157 : List (Fin 30) := [3,7,8,14,18,25,28]
private noncomputable def box1158 : List (Fin 30) := [3,8,12,15,18,23,25]
private noncomputable def box1159 : List (Fin 30) := [2,3,10,14,21,26,29]
private noncomputable def box1160 : List (Fin 30) := [2,3,8,15,22,26,29]
private noncomputable def box1161 : List (Fin 30) := [1,6,10,13,21,25,29]
private noncomputable def box1162 : List (Fin 30) := [1,7,12,14,19,25,28]
private noncomputable def box1163 : List (Fin 30) := [1,6,10,14,22,25,28]
private noncomputable def box1164 : List (Fin 30) := [2,8,11,15,18,21,28]
private noncomputable def box1165 : List (Fin 30) := [3,6,14,15,18,21,27]
private noncomputable def box1166 : List (Fin 30) := [2,6,12,13,18,25,28]
private noncomputable def box1167 : List (Fin 30) := [2,6,13,15,18,24,27]
private noncomputable def box1168 : List (Fin 30) := [2,8,13,14,15,26,28]
private noncomputable def box1169 : List (Fin 30) := [1,8,12,14,17,24,29]
private noncomputable def box1170 : List (Fin 30) := [3,8,12,14,15,21,29]
private noncomputable def leaf202 : SignCertificate.Tree 30 := .leaf [(30,box1155),(2310,box7),(150,box1156),(2280,box1154),(60,box1157),(30,box1158),(540,box1159),(1080,box1160),(540,box1161),(30,box1162),(1080,box1163),(600,box841),(150,box1164),(360,box1165),(180,box1166),(150,box1167),(180,box1168),(60,box1169),(90,box1170)] [] 2310
private theorem checked202 : leaf202.checkCount tally 6 475020 mask199 pos199 neg201 := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 29 6 pos199 neg201 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf202 thresholdOK eq199 checked202
private noncomputable def box1171 : List (Fin 30) := [1,3,5,15,19,27,29]
private noncomputable def pos203 := box1171 :: pos201
private noncomputable def neg203 := box1171 :: neg148
private noncomputable def mask203 := fullMask 1 box1171 ||| mask201
private theorem eq203 : fullUnion 1 pos203 = mask203 := congrArg (fun a => fullMask 1 box1171 ||| a) eq201
private noncomputable def box1172 : List (Fin 30) := [3,7,10,14,18,22,27]
private noncomputable def box1173 : List (Fin 30) := [3,8,10,12,18,23,27]
private noncomputable def box1174 : List (Fin 30) := [2,6,10,12,19,25,28]
private noncomputable def box1175 : List (Fin 30) := [6,8,12,13,16,21,25]
private noncomputable def box1176 : List (Fin 30) := [2,6,7,13,20,25,29]
private noncomputable def box1177 : List (Fin 30) := [5,8,10,13,17,21,26]
private noncomputable def box1178 : List (Fin 30) := [4,9,10,14,18,22,25]
private noncomputable def box1179 : List (Fin 30) := [6,9,12,13,15,22,25]
private noncomputable def box1180 : List (Fin 30) := [1,7,9,13,22,25,28]
private noncomputable def box1181 : List (Fin 30) := [6,9,11,13,17,22,24]
private noncomputable def box1182 : List (Fin 30) := [2,7,8,13,21,24,28]
private noncomputable def box1183 : List (Fin 30) := [2,6,8,15,22,23,28]
private noncomputable def box1184 : List (Fin 30) := [5,7,10,14,18,23,25]
private noncomputable def box1185 : List (Fin 30) := [6,9,12,14,17,21,23]
private noncomputable def box1186 : List (Fin 30) := [2,6,8,12,21,24,29]
private noncomputable def box1187 : List (Fin 30) := [2,9,12,16,19,21,25]
private noncomputable def box1188 : List (Fin 30) := [2,7,10,13,17,23,29]
private noncomputable def box1189 : List (Fin 30) := [2,10,13,15,18,22,25]
private noncomputable def box1190 : List (Fin 30) := [5,7,12,14,18,20,25]
private noncomputable def box1191 : List (Fin 30) := [6,7,11,13,18,22,25]
private noncomputable def box1192 : List (Fin 30) := [2,8,13,17,20,22,24]
private noncomputable def box1193 : List (Fin 30) := [5,8,12,13,18,22,24]
private noncomputable def box1194 : List (Fin 30) := [2,8,10,13,20,22,28]
private noncomputable def box1195 : List (Fin 30) := [6,8,9,13,18,22,26]
private noncomputable def leaf204 : SignCertificate.Tree 30 := .leaf [(1770,box841),(7470,box7),(660,box1172),(1020,box1173),(240,box1174),(330,box1175),(630,box1176),(7560,box1171),(2550,box303),(900,box1177),(1770,box1178),(150,box1179),(1680,box1180),(60,box1181),(1140,box1182),(1230,box1183),(510,box1184),(3270,box1185),(390,box1186),(1440,box1187),(660,box1188),(300,box1189),(480,box1190),(1710,box1191),(30,box1192),(150,box1193),(630,box1194),(870,box1195)] [] 9240
private theorem checked204 : leaf204.checkCount tally 6 475020 mask201 pos201 neg203 := by decide +kernel
private theorem ok204 : SignCertificate.Excludes 29 6 pos201 neg203 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf204 thresholdOK eq201 checked204
private noncomputable def box1196 : List (Fin 30) := [1,6,8,11,23,25,29]
private noncomputable def box1197 : List (Fin 30) := [1,4,8,11,24,27,29]
private noncomputable def box1198 : List (Fin 30) := [1,5,8,17,20,25,28]
private noncomputable def box1199 : List (Fin 30) := [2,7,13,16,18,19,27]
private noncomputable def box1200 : List (Fin 30) := [2,5,10,14,21,23,27]
private noncomputable def box1201 : List (Fin 30) := [1,8,10,15,17,23,29]
private noncomputable def box1202 : List (Fin 30) := [1,5,10,15,18,25,29]
private noncomputable def box1203 : List (Fin 30) := [1,8,11,15,18,22,28]
private noncomputable def box1204 : List (Fin 30) := [2,5,10,14,18,22,29]
private noncomputable def box1205 : List (Fin 30) := [1,9,10,14,18,22,29]
private noncomputable def box1206 : List (Fin 30) := [3,6,8,13,19,23,28]
private noncomputable def box1207 : List (Fin 30) := [3,6,12,15,18,21,25]
private noncomputable def box1208 : List (Fin 30) := [3,7,9,13,19,22,27]
private noncomputable def box1209 : List (Fin 30) := [2,5,9,14,17,24,29]
private noncomputable def box1210 : List (Fin 30) := [2,6,12,14,17,21,28]
private noncomputable def box1211 : List (Fin 30) := [2,6,9,12,17,25,29]
private noncomputable def box1212 : List (Fin 30) := [2,6,9,14,18,24,28]
private noncomputable def leaf205 : SignCertificate.Tree 30 := .leaf [(60,box1196),(30,box1197),(60,box1198),(30,box1199),(150,box1200),(630,box7),(240,box1201),(120,box1202),(60,box1203),(60,box1204),(60,box1205),(180,box1206),(210,box1207),(420,box1208),(30,box1209),(240,box1210),(30,box1211),(90,box1212)] [] 630
private theorem checked205 : leaf205.checkCount tally 6 475020 mask203 pos203 neg148 := by decide +kernel
private theorem ok205 : SignCertificate.Excludes 29 6 pos203 neg148 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf205 thresholdOK eq203 checked205
private theorem ok203 : SignCertificate.Excludes 29 6 pos201 neg148 := SignCertificate.splitExcludes box1171 (by decide) ok205 ok204
private theorem ok201 : SignCertificate.Excludes 29 6 pos199 neg148 := SignCertificate.splitExcludes box1154 (by decide) ok203 ok202
private theorem ok199 : SignCertificate.Excludes 29 6 pos197 neg148 := SignCertificate.splitExcludes box1138 (by decide) ok201 ok200
private theorem ok197 : SignCertificate.Excludes 29 6 pos195 neg148 := SignCertificate.splitExcludes box1121 (by decide) ok199 ok198
private theorem ok195 : SignCertificate.Excludes 29 6 pos193 neg148 := SignCertificate.splitExcludes box607 (by decide) ok197 ok196
private theorem ok193 : SignCertificate.Excludes 29 6 pos191 neg148 := SignCertificate.splitExcludes box1101 (by decide) ok195 ok194
private theorem ok191 : SignCertificate.Excludes 29 6 pos189 neg148 := SignCertificate.splitExcludes box1090 (by decide) ok193 ok192
private theorem ok189 : SignCertificate.Excludes 29 6 pos187 neg148 := SignCertificate.splitExcludes box1083 (by decide) ok191 ok190
private theorem ok187 : SignCertificate.Excludes 29 6 pos185 neg148 := SignCertificate.splitExcludes box1078 (by decide) ok189 ok188
private theorem ok185 : SignCertificate.Excludes 29 6 pos155 neg148 := SignCertificate.splitExcludes box1059 (by decide) ok187 ok186
private theorem ok155 : SignCertificate.Excludes 29 6 pos153 neg148 := SignCertificate.splitExcludes box864 (by decide) ok185 ok156
private theorem ok153 : SignCertificate.Excludes 29 6 pos151 neg148 := SignCertificate.splitExcludes box859 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 29 6 pos149 neg148 := SignCertificate.splitExcludes box848 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 29 6 pos146 neg148 := SignCertificate.splitExcludes box842 (by decide) ok151 ok150
private noncomputable def box1213 : List (Fin 30) := [1,2,5,7,19,27,29]
private noncomputable def pos206 := box1213 :: pos148
private noncomputable def neg206 := box1213 :: seedNeg
private noncomputable def mask206 := fullMask 1 box1213 ||| mask148
private theorem eq206 : fullUnion 1 pos206 = mask206 := congrArg (fun a => fullMask 1 box1213 ||| a) eq148
private noncomputable def box1214 : List (Fin 30) := [3,10,11,13,18,22,28]
private noncomputable def box1215 : List (Fin 30) := [3,9,10,14,17,23,28]
private noncomputable def box1216 : List (Fin 30) := [3,8,10,14,18,23,28]
private noncomputable def box1217 : List (Fin 30) := [8,10,12,17,20,22,23]
private noncomputable def box1218 : List (Fin 30) := [7,8,12,14,18,22,25]
private noncomputable def box1219 : List (Fin 30) := [6,10,12,14,18,21,25]
private noncomputable def box1220 : List (Fin 30) := [9,11,13,15,20,22,23]
private noncomputable def box1221 : List (Fin 30) := [6,9,13,15,17,21,25]
private noncomputable def leaf207 : SignCertificate.Tree 30 := .leaf [(210,box1213),(210,box7),(30,box117),(30,box824),(30,box1214),(30,box1215),(90,box1216),(30,box1217),(30,box1218),(30,box1219),(30,box1220),(150,box1221)] [] 210
private theorem checked207 : leaf207.checkCount tally 6 475020 mask148 pos148 neg206 := by decide +kernel
private theorem ok207 : SignCertificate.Excludes 29 6 pos148 neg206 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf207 thresholdOK eq148 checked207
private noncomputable def box1222 : List (Fin 30) := [3,5,7,13,17,21,23]
private noncomputable def pos208 := box1222 :: pos206
private noncomputable def neg208 := box1222 :: seedNeg
private noncomputable def mask208 := fullMask 1 box1222 ||| mask206
private theorem eq208 : fullUnion 1 pos208 = mask208 := congrArg (fun a => fullMask 1 box1222 ||| a) eq206
private noncomputable def box1223 : List (Fin 30) := [1,9,10,15,19,26,29]
private noncomputable def box1224 : List (Fin 30) := [2,8,11,14,18,25,28]
private noncomputable def box1225 : List (Fin 30) := [2,6,12,14,19,25,28]
private noncomputable def box1226 : List (Fin 30) := [2,9,12,16,18,22,28]
private noncomputable def box1227 : List (Fin 30) := [2,8,12,14,21,22,28]
private noncomputable def box1228 : List (Fin 30) := [2,6,10,14,18,25,29]
private noncomputable def box1229 : List (Fin 30) := [1,8,10,15,22,27,28]
private noncomputable def box1230 : List (Fin 30) := [1,8,9,15,22,25,29]
private noncomputable def leaf209 : SignCertificate.Tree 30 := .leaf [(270,box1222),(240,box7),(150,box1223),(60,box1224),(60,box1225),(30,box1226),(30,box1227),(30,box1228),(30,box1229),(30,box1230)] [(30,box800)] 210
private theorem checked209 : leaf209.checkCount tally 6 475020 mask206 pos206 neg208 := by decide +kernel
private theorem ok209 : SignCertificate.Excludes 29 6 pos206 neg208 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf209 thresholdOK eq206 checked209
private noncomputable def box1231 : List (Fin 30) := [0,3,6,19,22,26,27]
private noncomputable def pos210 := box1231 :: pos208
private noncomputable def neg210 := box1231 :: seedNeg
private noncomputable def mask210 := fullMask 1 box1231 ||| mask208
private theorem eq210 : fullUnion 1 pos210 = mask210 := congrArg (fun a => fullMask 1 box1231 ||| a) eq208
private noncomputable def box1232 : List (Fin 30) := [2,5,7,9,15,23,28]
private noncomputable def pos211 := box1232 :: pos208
private noncomputable def neg211 := box1232 :: neg210
private noncomputable def mask211 := fullMask 1 box1232 ||| mask208
private theorem eq211 : fullUnion 1 pos211 = mask211 := congrArg (fun a => fullMask 1 box1232 ||| a) eq208
private noncomputable def box1233 : List (Fin 30) := [1,10,13,17,19,22,29]
private noncomputable def box1234 : List (Fin 30) := [3,8,11,14,17,21,29]
private noncomputable def box1235 : List (Fin 30) := [8,12,13,17,18,19,25]
private noncomputable def box1236 : List (Fin 30) := [1,10,13,14,18,25,29]
private noncomputable def box1237 : List (Fin 30) := [3,7,10,13,18,22,29]
private noncomputable def box1238 : List (Fin 30) := [3,6,12,14,17,22,29]
private noncomputable def box1239 : List (Fin 30) := [8,10,11,14,18,21,25]
private noncomputable def box1240 : List (Fin 30) := [6,8,13,14,19,21,25]
private noncomputable def leaf212 : SignCertificate.Tree 30 := .leaf [(60,box1231),(270,box7),(210,box1232),(30,box635),(60,box1233),(60,box1234),(30,box1075),(30,box1235),(30,box1236),(30,box1237),(30,box1238),(30,box1239),(30,box1240)] [] 210
private theorem checked212 : leaf212.checkCount tally 6 475020 mask208 pos208 neg211 := by decide +kernel
private theorem ok212 : SignCertificate.Excludes 29 6 pos208 neg211 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf212 thresholdOK eq208 checked212
private noncomputable def box1241 : List (Fin 30) := [5,7,9,12,14,19,23]
private noncomputable def pos213 := box1241 :: pos211
private noncomputable def neg213 := box1241 :: neg210
private noncomputable def mask213 : Nat := unionDigits% 30 1 1 mask140 [2,6,9,13,15,19,25] [1,5,7,9,13,23,29] [2,8,10,13,15,18,22] [0,7,12,17,18,21,28] [1,2,5,7,19,27,29] [3,5,7,13,17,21,23] [2,5,7,9,15,23,28] [5,7,9,12,14,19,23]
private theorem cached213 : fullMask 1 box1241 ||| mask211 = mask213 := by decide +kernel
private theorem eq213 : fullUnion 1 pos213 = mask213 := (congrArg (fun a => fullMask 1 box1241 ||| a) eq211).trans cached213
private noncomputable def box1242 : List (Fin 30) := [2,9,10,14,18,25,28]
private noncomputable def box1243 : List (Fin 30) := [3,8,13,15,18,21,27]
private noncomputable def box1244 : List (Fin 30) := [2,7,10,15,17,24,29]
private noncomputable def box1245 : List (Fin 30) := [1,8,12,15,18,25,29]
private noncomputable def box1246 : List (Fin 30) := [2,6,13,16,18,22,29]
private noncomputable def box1247 : List (Fin 30) := [2,10,13,16,18,21,28]
private noncomputable def box1248 : List (Fin 30) := [3,8,10,13,17,25,28]
private noncomputable def leaf214 : SignCertificate.Tree 30 := .leaf [(150,box1231),(210,box1241),(210,box7),(30,box1242),(30,box1243),(90,box1244),(60,box1245),(60,box1246),(30,box1247),(30,box1248)] [] 210
private theorem checked214 : leaf214.checkCount tally 6 475020 mask211 pos211 neg213 := by decide +kernel
private theorem ok214 : SignCertificate.Excludes 29 6 pos211 neg213 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf214 thresholdOK eq211 checked214
private noncomputable def box1249 : List (Fin 30) := [2,3,8,12,15,21,29]
private noncomputable def pos215 := box1249 :: pos213
private noncomputable def neg215 := box1249 :: neg210
private noncomputable def mask215 := fullMask 1 box1249 ||| mask213
private theorem eq215 : fullUnion 1 pos215 = mask215 := congrArg (fun a => fullMask 1 box1249 ||| a) eq213
private noncomputable def box1250 : List (Fin 30) := [2,7,8,15,19,24,29]
private noncomputable def box1251 : List (Fin 30) := [1,6,9,18,23,25,28]
private noncomputable def box1252 : List (Fin 30) := [1,10,11,15,19,25,28]
private noncomputable def box1253 : List (Fin 30) := [1,7,10,18,20,25,28]
private noncomputable def box1254 : List (Fin 30) := [5,7,10,14,16,22,28]
private noncomputable def box1255 : List (Fin 30) := [4,7,9,14,17,23,28]
private noncomputable def box1256 : List (Fin 30) := [6,9,10,14,18,23,25]
private noncomputable def box1257 : List (Fin 30) := [1,9,12,18,19,23,28]
private noncomputable def box1258 : List (Fin 30) := [5,7,12,13,17,22,27]
private noncomputable def box1259 : List (Fin 30) := [1,7,13,16,19,25,28]
private noncomputable def box1260 : List (Fin 30) := [5,7,12,15,19,22,25]
private noncomputable def leaf216 : SignCertificate.Tree 30 := .leaf [(30,box1250),(60,box1251),(630,box1231),(1650,box1249),(30,box1252),(60,box1253),(1650,box7),(540,box1254),(60,box1255),(1050,box1256),(510,box1257),(450,box1258),(420,box1259),(60,box1260)] [] 1680
private theorem checked216 : leaf216.checkCount tally 6 475020 mask213 pos213 neg215 := by decide +kernel
private theorem ok216 : SignCertificate.Excludes 29 6 pos213 neg215 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf216 thresholdOK eq213 checked216
private noncomputable def box1261 : List (Fin 30) := [3,7,12,14,17,18,21]
private noncomputable def pos217 := box1261 :: pos215
private noncomputable def neg217 := box1261 :: neg210
private noncomputable def mask217 := fullMask 1 box1261 ||| mask215
private theorem eq217 : fullUnion 1 pos217 = mask217 := congrArg (fun a => fullMask 1 box1261 ||| a) eq215
private noncomputable def box1262 : List (Fin 30) := [2,7,9,10,23,28,29]
private noncomputable def box1263 : List (Fin 30) := [2,7,9,13,21,25,28]
private noncomputable def box1264 : List (Fin 30) := [1,6,10,13,23,25,29]
private noncomputable def box1265 : List (Fin 30) := [2,8,9,13,19,26,28]
private noncomputable def box1266 : List (Fin 30) := [2,7,9,14,19,25,28]
private noncomputable def box1267 : List (Fin 30) := [2,7,10,15,19,23,28]
private noncomputable def box1268 : List (Fin 30) := [1,5,9,14,21,28,29]
private noncomputable def leaf218 : SignCertificate.Tree 30 := .leaf [(90,box1231),(210,box7),(270,box1261),(30,box1262),(60,box1263),(120,box1264),(30,box1265),(30,box1266),(60,box1267),(60,box1268)] [(60,box841)] 210
private theorem checked218 : leaf218.checkCount tally 6 475020 mask215 pos215 neg217 := by decide +kernel
private theorem ok218 : SignCertificate.Excludes 29 6 pos215 neg217 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf218 thresholdOK eq215 checked218
private noncomputable def box1269 : List (Fin 30) := [2,9,11,12,16,20,23]
private noncomputable def pos219 := box1269 :: pos217
private noncomputable def neg219 := box1269 :: neg210
private noncomputable def mask219 := fullMask 1 box1269 ||| mask217
private theorem eq219 : fullUnion 1 pos219 = mask219 := congrArg (fun a => fullMask 1 box1269 ||| a) eq217
private noncomputable def box1270 : List (Fin 30) := [1,6,10,15,19,25,29]
private noncomputable def box1271 : List (Fin 30) := [5,7,8,14,17,24,28]
private noncomputable def box1272 : List (Fin 30) := [1,8,13,15,18,25,28]
private noncomputable def box1273 : List (Fin 30) := [1,6,12,15,18,25,29]
private noncomputable def box1274 : List (Fin 30) := [1,8,13,14,18,24,29]
private noncomputable def box1275 : List (Fin 30) := [1,5,8,15,21,27,29]
private noncomputable def box1276 : List (Fin 30) := [4,7,10,14,18,21,28]
private noncomputable def box1277 : List (Fin 30) := [4,5,10,14,18,24,28]
private noncomputable def box1278 : List (Fin 30) := [1,5,8,17,22,25,29]
private noncomputable def box1279 : List (Fin 30) := [5,7,10,14,15,22,29]
private noncomputable def box1280 : List (Fin 30) := [5,7,8,15,18,24,27]
private noncomputable def box1281 : List (Fin 30) := [5,8,12,15,18,21,25]
private noncomputable def box1282 : List (Fin 30) := [3,7,10,15,17,22,28]
private noncomputable def box1283 : List (Fin 30) := [1,7,10,14,19,25,29]
private noncomputable def box1284 : List (Fin 30) := [4,6,8,13,18,25,28]
private noncomputable def box1285 : List (Fin 30) := [3,5,7,15,19,25,29]
private noncomputable def leaf220 : SignCertificate.Tree 30 := .leaf [(30,box1270),(390,box1231),(690,box1269),(90,box1271),(60,box1272),(90,box1273),(30,box1274),(150,box1275),(120,box1276),(120,box1277),(90,box1278),(270,box7),(30,box1279),(60,box1280),(30,box1281),(120,box1282),(150,box1283),(120,box1284),(60,box1285)] [] 630
private theorem checked220 : leaf220.checkCount tally 6 475020 mask217 pos217 neg219 := by decide +kernel
private theorem ok220 : SignCertificate.Excludes 29 6 pos217 neg219 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf220 thresholdOK eq217 checked220
private noncomputable def box1286 : List (Fin 30) := [1,3,12,15,18,21,28]
private noncomputable def pos221 := box1286 :: pos219
private noncomputable def neg221 := box1286 :: neg210
private noncomputable def mask221 := fullMask 1 box1286 ||| mask219
private theorem eq221 : fullUnion 1 pos221 = mask221 := congrArg (fun a => fullMask 1 box1286 ||| a) eq219
private noncomputable def box1287 : List (Fin 30) := [2,6,7,13,22,25,29]
private noncomputable def box1288 : List (Fin 30) := [2,6,8,15,20,23,29]
private noncomputable def box1289 : List (Fin 30) := [1,6,9,13,22,25,29]
private noncomputable def box1290 : List (Fin 30) := [5,8,9,14,17,22,27]
private noncomputable def box1291 : List (Fin 30) := [5,8,9,13,17,23,27]
private noncomputable def box1292 : List (Fin 30) := [2,6,10,12,19,24,29]
private noncomputable def box1293 : List (Fin 30) := [4,7,8,11,17,25,29]
private noncomputable def box1294 : List (Fin 30) := [6,7,10,15,19,22,25]
private noncomputable def box1295 : List (Fin 30) := [5,7,10,16,18,23,25]
private noncomputable def box1296 : List (Fin 30) := [5,7,10,14,20,23,25]
private noncomputable def box1297 : List (Fin 30) := [2,7,9,14,17,25,29]
private noncomputable def box1298 : List (Fin 30) := [2,7,10,14,19,22,29]
private noncomputable def box1299 : List (Fin 30) := [2,6,8,14,21,25,28]
private noncomputable def box1300 : List (Fin 30) := [6,7,11,14,19,22,25]
private noncomputable def box1301 : List (Fin 30) := [6,8,10,13,19,23,25]
private noncomputable def box1302 : List (Fin 30) := [6,8,10,14,18,23,25]
private noncomputable def box1303 : List (Fin 30) := [5,7,10,13,19,21,27]
private noncomputable def box1304 : List (Fin 30) := [5,6,9,14,17,23,28]
private noncomputable def leaf222 : SignCertificate.Tree 30 := .leaf [(1440,box1287),(180,box1288),(30,box1289),(930,box1231),(6180,box7),(5910,box1286),(1200,box1290),(2910,box1291),(750,box1292),(60,box1293),(210,box1294),(450,box1295),(150,box1296),(1410,box1297),(2430,box1298),(90,box1299),(60,box1300),(1560,box1301),(300,box1302),(450,box1303),(750,box1304)] [(90,box764),(360,box841)] 6300
private theorem checked222 : leaf222.checkCount tally 6 475020 mask219 pos219 neg221 := by decide +kernel
private theorem ok222 : SignCertificate.Excludes 29 6 pos219 neg221 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf222 thresholdOK eq219 checked222
private noncomputable def box1305 : List (Fin 30) := [4,7,8,10,15,21,25]
private noncomputable def pos223 := box1305 :: pos221
private noncomputable def neg223 := box1305 :: neg210
private noncomputable def mask223 := fullMask 1 box1305 ||| mask221
private theorem eq223 : fullUnion 1 pos223 = mask223 := congrArg (fun a => fullMask 1 box1305 ||| a) eq221
private noncomputable def box1306 : List (Fin 30) := [2,5,11,14,17,25,29]
private noncomputable def box1307 : List (Fin 30) := [1,9,14,15,17,23,29]
private noncomputable def box1308 : List (Fin 30) := [2,9,14,16,17,21,28]
private noncomputable def box1309 : List (Fin 30) := [2,9,13,17,18,21,27]
private noncomputable def box1310 : List (Fin 30) := [2,10,13,14,18,22,27]
private noncomputable def box1311 : List (Fin 30) := [3,8,12,14,18,20,28]
private noncomputable def box1312 : List (Fin 30) := [2,5,13,16,18,22,29]
private noncomputable def box1313 : List (Fin 30) := [2,5,12,16,19,23,28]
private noncomputable def box1314 : List (Fin 30) := [2,7,11,13,18,24,28]
private noncomputable def box1315 : List (Fin 30) := [1,9,13,14,19,24,28]
private noncomputable def box1316 : List (Fin 30) := [2,6,10,13,19,23,29]
private noncomputable def box1317 : List (Fin 30) := [1,6,13,18,20,23,28]
private noncomputable def box1318 : List (Fin 30) := [2,6,12,14,18,22,29]
private noncomputable def box1319 : List (Fin 30) := [1,6,13,14,21,23,29]
private noncomputable def box1320 : List (Fin 30) := [3,5,12,13,18,24,28]
private noncomputable def box1321 : List (Fin 30) := [2,9,12,13,17,22,29]
private noncomputable def leaf224 : SignCertificate.Tree 30 := .leaf [(90,box1306),(510,box1231),(750,box1305),(570,box7),(240,box1307),(30,box1308),(30,box1309),(60,box1310),(180,box1311),(210,box273),(60,box1312),(60,box1313),(90,box1314),(30,box1315),(30,box1316),(90,box1317),(180,box1318),(30,box1319),(150,box1320),(210,box1321)] [] 840
private theorem checked224 : leaf224.checkCount tally 6 475020 mask221 pos221 neg223 := by decide +kernel
private theorem ok224 : SignCertificate.Excludes 29 6 pos221 neg223 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf224 thresholdOK eq221 checked224
private noncomputable def box1322 : List (Fin 30) := [7,9,10,13,15,18,23]
private noncomputable def pos225 := box1322 :: pos223
private noncomputable def neg225 := box1322 :: neg210
private noncomputable def mask225 := fullMask 1 box1322 ||| mask223
private theorem eq225 : fullUnion 1 pos225 = mask225 := congrArg (fun a => fullMask 1 box1322 ||| a) eq223
private noncomputable def box1323 : List (Fin 30) := [1,5,13,18,21,22,29]
private noncomputable def box1324 : List (Fin 30) := [2,8,12,14,17,21,29]
private noncomputable def box1325 : List (Fin 30) := [2,5,8,14,21,25,28]
private noncomputable def box1326 : List (Fin 30) := [3,6,8,12,17,25,29]
private noncomputable def box1327 : List (Fin 30) := [1,5,12,16,19,24,29]
private noncomputable def box1328 : List (Fin 30) := [2,6,12,15,17,22,29]
private noncomputable def box1329 : List (Fin 30) := [3,5,9,12,17,25,29]
private noncomputable def leaf226 : SignCertificate.Tree 30 := .leaf [(30,box1323),(150,box1231),(210,box7),(210,box1322),(60,box1324),(120,box1325),(30,box1326),(30,box1327),(30,box1328),(30,box1329)] [] 210
private theorem checked226 : leaf226.checkCount tally 6 475020 mask223 pos223 neg225 := by decide +kernel
private theorem ok226 : SignCertificate.Excludes 29 6 pos223 neg225 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf226 thresholdOK eq223 checked226
private noncomputable def box1330 : List (Fin 30) := [5,7,9,13,17,21,25]
private noncomputable def pos227 := box1330 :: pos225
private noncomputable def neg227 := box1330 :: neg210
private noncomputable def mask227 := fullMask 1 box1330 ||| mask225
private theorem eq227 : fullUnion 1 pos227 = mask227 := congrArg (fun a => fullMask 1 box1330 ||| a) eq225
private noncomputable def box1331 : List (Fin 30) := [1,5,11,15,18,25,29]
private noncomputable def box1332 : List (Fin 30) := [2,7,9,14,17,23,29]
private noncomputable def box1333 : List (Fin 30) := [1,7,10,14,17,25,29]
private noncomputable def box1334 : List (Fin 30) := [2,8,9,14,18,23,28]
private noncomputable def box1335 : List (Fin 30) := [2,6,12,15,19,22,27]
private noncomputable def box1336 : List (Fin 30) := [1,6,14,15,18,23,29]
private noncomputable def box1337 : List (Fin 30) := [1,8,13,14,17,23,29]
private noncomputable def box1338 : List (Fin 30) := [3,7,12,14,15,23,28]
private noncomputable def box1339 : List (Fin 30) := [3,7,10,13,15,23,29]
private noncomputable def box1340 : List (Fin 30) := [1,8,12,15,20,21,29]
private noncomputable def box1341 : List (Fin 30) := [2,8,10,14,18,22,28]
private noncomputable def box1342 : List (Fin 30) := [1,8,11,12,18,25,29]
private noncomputable def box1343 : List (Fin 30) := [3,6,10,12,18,23,28]
private noncomputable def box1344 : List (Fin 30) := [2,5,8,12,19,25,29]
private noncomputable def box1345 : List (Fin 30) := [2,9,12,15,17,21,28]
private noncomputable def box1346 : List (Fin 30) := [2,5,10,15,19,23,28]
private noncomputable def box1347 : List (Fin 30) := [3,7,10,14,19,21,27]
private noncomputable def box1348 : List (Fin 30) := [3,7,9,15,18,21,28]
private noncomputable def box1349 : List (Fin 30) := [1,9,12,15,19,21,29]
private noncomputable def leaf228 : SignCertificate.Tree 30 := .leaf [(300,box1331),(2130,box1231),(5460,box7),(270,box1332),(420,box1333),(240,box1334),(3690,box1330),(1110,box1335),(780,box1336),(930,box1337),(510,box1338),(840,box1339),(210,box1340),(2220,box1341),(30,box1342),(1440,box1343),(1020,box1344),(150,box1345),(450,box1346),(90,box1347),(450,box1348),(660,box1349)] [] 5460
private theorem checked228 : leaf228.checkCount tally 6 475020 mask225 pos225 neg227 := by decide +kernel
private theorem ok228 : SignCertificate.Excludes 29 6 pos225 neg227 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf228 thresholdOK eq225 checked228
private noncomputable def box1350 : List (Fin 30) := [1,11,13,16,18,20,28]
private noncomputable def box1351 : List (Fin 30) := [1,11,13,14,20,24,25]
private noncomputable def box1352 : List (Fin 30) := [5,7,9,10,19,21,29]
private noncomputable def box1353 : List (Fin 30) := [3,8,9,10,18,22,29]
private noncomputable def box1354 : List (Fin 30) := [4,5,9,12,18,24,27]
private noncomputable def box1355 : List (Fin 30) := [3,5,9,13,19,23,27]
private noncomputable def box1356 : List (Fin 30) := [2,7,10,13,15,23,29]
private noncomputable def box1357 : List (Fin 30) := [2,6,10,14,16,22,29]
private noncomputable def box1358 : List (Fin 30) := [2,4,7,14,19,24,29]
private noncomputable def box1359 : List (Fin 30) := [2,7,14,15,18,23,25]
private noncomputable def box1360 : List (Fin 30) := [1,6,7,15,21,25,28]
private noncomputable def box1361 : List (Fin 30) := [2,6,8,14,18,25,27]
private noncomputable def box1362 : List (Fin 30) := [2,7,8,13,17,25,28]
private noncomputable def box1363 : List (Fin 30) := [2,6,9,15,18,22,28]
private noncomputable def box1364 : List (Fin 30) := [3,10,12,17,19,21,23]
private noncomputable def box1365 : List (Fin 30) := [3,8,12,15,17,19,27]
private noncomputable def box1366 : List (Fin 30) := [1,6,10,14,20,23,28]
private noncomputable def box1367 : List (Fin 30) := [1,8,11,14,17,22,29]
private noncomputable def leaf229 : SignCertificate.Tree 30 := .leaf [(120,box1350),(30,box1351),(420,box1352),(30,box1353),(120,box1354),(1140,box1355),(1890,box7),(210,box1356),(60,box1357),(90,box1358),(150,box1359),(630,box1360),(450,box1361),(390,box1362),(720,box1363),(360,box1364),(180,box1365),(30,box1366),(1080,box1367)] [] 1890
private theorem checked229 : leaf229.checkCount tally 6 475020 mask227 pos227 neg210 := by decide +kernel
private theorem ok229 : SignCertificate.Excludes 29 6 pos227 neg210 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf229 thresholdOK eq227 checked229
private theorem ok227 : SignCertificate.Excludes 29 6 pos225 neg210 := SignCertificate.splitExcludes box1330 (by decide) ok229 ok228
private theorem ok225 : SignCertificate.Excludes 29 6 pos223 neg210 := SignCertificate.splitExcludes box1322 (by decide) ok227 ok226
private theorem ok223 : SignCertificate.Excludes 29 6 pos221 neg210 := SignCertificate.splitExcludes box1305 (by decide) ok225 ok224
private theorem ok221 : SignCertificate.Excludes 29 6 pos219 neg210 := SignCertificate.splitExcludes box1286 (by decide) ok223 ok222
private theorem ok219 : SignCertificate.Excludes 29 6 pos217 neg210 := SignCertificate.splitExcludes box1269 (by decide) ok221 ok220
private theorem ok217 : SignCertificate.Excludes 29 6 pos215 neg210 := SignCertificate.splitExcludes box1261 (by decide) ok219 ok218
private theorem ok215 : SignCertificate.Excludes 29 6 pos213 neg210 := SignCertificate.splitExcludes box1249 (by decide) ok217 ok216
private theorem ok213 : SignCertificate.Excludes 29 6 pos211 neg210 := SignCertificate.splitExcludes box1241 (by decide) ok215 ok214
private theorem ok211 : SignCertificate.Excludes 29 6 pos208 neg210 := SignCertificate.splitExcludes box1232 (by decide) ok213 ok212
private noncomputable def box1368 : List (Fin 30) := [3,5,6,10,13,23,27]
private noncomputable def pos230 := box1368 :: pos210
private noncomputable def neg230 := box1368 :: seedNeg
private noncomputable def mask230 : Nat := unionDigits% 30 1 1 mask140 [2,6,9,13,15,19,25] [1,5,7,9,13,23,29] [2,8,10,13,15,18,22] [0,7,12,17,18,21,28] [1,2,5,7,19,27,29] [3,5,7,13,17,21,23] [0,3,6,19,22,26,27] [3,5,6,10,13,23,27]
private theorem cached230 : fullMask 1 box1368 ||| mask210 = mask230 := by decide +kernel
private theorem eq230 : fullUnion 1 pos230 = mask230 := (congrArg (fun a => fullMask 1 box1368 ||| a) eq210).trans cached230
private noncomputable def box1369 : List (Fin 30) := [2,7,14,19,22,24,25]
private noncomputable def box1370 : List (Fin 30) := [8,11,13,15,18,19,25]
private noncomputable def box1371 : List (Fin 30) := [2,9,11,15,18,22,28]
private noncomputable def box1372 : List (Fin 30) := [6,8,9,13,18,21,28]
private noncomputable def box1373 : List (Fin 30) := [2,8,15,17,18,21,28]
private noncomputable def box1374 : List (Fin 30) := [1,8,14,17,19,22,29]
private noncomputable def box1375 : List (Fin 30) := [1,9,13,14,20,25,28]
private noncomputable def box1376 : List (Fin 30) := [1,9,12,14,21,25,28]
private noncomputable def leaf231 : SignCertificate.Tree 30 := .leaf [(90,box1369),(2310,box7),(750,box263),(2370,box1368),(30,box1370),(30,box1245),(360,box1371),(30,box1372),(690,box1373),(1110,box1374),(180,box1375),(570,box1376)] [(420,box1231)] 1890
private theorem checked231 : leaf231.checkCount tally 6 475020 mask210 pos210 neg230 := by decide +kernel
private theorem ok231 : SignCertificate.Excludes 29 6 pos210 neg230 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf231 thresholdOK eq210 checked231
private noncomputable def box1377 : List (Fin 30) := [1,5,8,14,19,22,27]
private noncomputable def pos232 := box1377 :: pos230
private noncomputable def neg232 := box1377 :: seedNeg
private noncomputable def mask232 := fullMask 1 box1377 ||| mask230
private theorem eq232 : fullUnion 1 pos232 = mask232 := congrArg (fun a => fullMask 1 box1377 ||| a) eq230
private noncomputable def box1378 : List (Fin 30) := [2,7,12,13,21,23,28]
private noncomputable def box1379 : List (Fin 30) := [2,7,11,15,17,25,28]
private noncomputable def box1380 : List (Fin 30) := [3,8,10,12,17,25,28]
private noncomputable def box1381 : List (Fin 30) := [3,6,9,12,18,25,29]
private noncomputable def box1382 : List (Fin 30) := [2,7,9,13,18,25,29]
private noncomputable def box1383 : List (Fin 30) := [3,8,10,13,17,24,28]
private noncomputable def box1384 : List (Fin 30) := [6,10,13,16,18,22,23]
private noncomputable def box1385 : List (Fin 30) := [2,10,13,15,18,21,28]
private noncomputable def box1386 : List (Fin 30) := [3,7,10,15,17,21,29]
private noncomputable def box1387 : List (Fin 30) := [3,6,11,12,18,23,29]
private noncomputable def box1388 : List (Fin 30) := [3,7,12,13,17,23,28]
private noncomputable def leaf233 : SignCertificate.Tree 30 := .leaf [(390,box1378),(270,box1379),(3720,box7),(4770,box1377),(30,box1380),(1440,box1381),(870,box1382),(390,box1383),(120,box1089),(480,box1384),(420,box1385),(1020,box1386),(30,box1387),(810,box1388)] [(360,box1231)] 3360
private theorem checked233 : leaf233.checkCount tally 6 475020 mask230 pos230 neg232 := by decide +kernel
private theorem ok233 : SignCertificate.Excludes 29 6 pos230 neg232 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf233 thresholdOK eq230 checked233
private noncomputable def box1389 : List (Fin 30) := [2,6,8,12,17,22,25]
private noncomputable def pos234 := box1389 :: pos232
private noncomputable def neg234 := box1389 :: seedNeg
private noncomputable def mask234 := fullMask 1 box1389 ||| mask232
private theorem eq234 : fullUnion 1 pos234 = mask234 := congrArg (fun a => fullMask 1 box1389 ||| a) eq232
private noncomputable def box1390 : List (Fin 30) := [1,9,10,16,19,27,28]
private noncomputable def box1391 : List (Fin 30) := [3,7,9,15,19,22,28]
private noncomputable def box1392 : List (Fin 30) := [2,3,12,15,20,28,29]
private noncomputable def box1393 : List (Fin 30) := [1,10,13,14,19,23,29]
private noncomputable def box1394 : List (Fin 30) := [5,7,9,14,18,21,28]
private noncomputable def box1395 : List (Fin 30) := [4,5,10,15,19,21,29]
private noncomputable def box1396 : List (Fin 30) := [1,5,11,15,19,28,29]
private noncomputable def box1397 : List (Fin 30) := [1,7,13,15,19,27,28]
private noncomputable def box1398 : List (Fin 30) := [3,10,13,14,19,20,27]
private noncomputable def box1399 : List (Fin 30) := [3,5,14,17,20,21,28]
private noncomputable def box1400 : List (Fin 30) := [1,3,14,17,21,27,29]
private noncomputable def box1401 : List (Fin 30) := [1,5,10,14,21,28,29]
private noncomputable def leaf235 : SignCertificate.Tree 30 := .leaf [(1890,box7),(120,box1390),(120,box1391),(3060,box1389),(60,box1392),(600,box1393),(450,box1394),(240,box1395),(300,box1396),(180,box1397),(330,box1398),(60,box1399),(90,box1400),(600,box1401)] [] 1890
private theorem checked235 : leaf235.checkCount tally 6 475020 mask232 pos232 neg234 := by decide +kernel
private theorem ok235 : SignCertificate.Excludes 29 6 pos232 neg234 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf235 thresholdOK eq232 checked235
private noncomputable def box1402 : List (Fin 30) := [3,7,10,13,17,19,22]
private noncomputable def pos236 := box1402 :: pos234
private noncomputable def neg236 := box1402 :: seedNeg
private noncomputable def mask236 := fullMask 1 box1402 ||| mask234
private theorem eq236 : fullUnion 1 pos236 = mask236 := congrArg (fun a => fullMask 1 box1402 ||| a) eq234
private noncomputable def box1403 : List (Fin 30) := [5,6,9,12,15,25,29]
private noncomputable def box1404 : List (Fin 30) := [2,8,9,15,21,23,28]
private noncomputable def box1405 : List (Fin 30) := [2,5,9,14,21,27,28]
private noncomputable def box1406 : List (Fin 30) := [1,6,8,14,23,27,29]
private noncomputable def box1407 : List (Fin 30) := [1,5,14,15,21,27,28]
private noncomputable def leaf237 : SignCertificate.Tree 30 := .leaf [(300,box7),(210,box1402),(60,box1403),(60,box991),(60,box1404),(30,box1405),(90,box1406),(60,box286),(30,box1407)] [] 210
private theorem checked237 : leaf237.checkCount tally 6 475020 mask234 pos234 neg236 := by decide +kernel
private theorem ok237 : SignCertificate.Excludes 29 6 pos234 neg236 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf237 thresholdOK eq234 checked237
private noncomputable def box1408 : List (Fin 30) := [1,5,8,10,19,22,29]
private noncomputable def pos238 := box1408 :: pos236
private noncomputable def neg238 := box1408 :: seedNeg
private noncomputable def mask238 := fullMask 1 box1408 ||| mask236
private theorem eq238 : fullUnion 1 pos238 = mask238 := congrArg (fun a => fullMask 1 box1408 ||| a) eq236
private noncomputable def box1409 : List (Fin 30) := [2,6,11,15,18,24,28]
private noncomputable def box1410 : List (Fin 30) := [3,6,12,13,18,23,28]
private noncomputable def box1411 : List (Fin 30) := [3,7,9,15,18,25,27]
private noncomputable def box1412 : List (Fin 30) := [3,7,13,14,17,23,27]
private noncomputable def box1413 : List (Fin 30) := [3,9,14,17,18,21,25]
private noncomputable def box1414 : List (Fin 30) := [3,8,13,15,17,21,27]
private noncomputable def box1415 : List (Fin 30) := [6,7,9,15,18,21,27]
private noncomputable def box1416 : List (Fin 30) := [2,7,11,15,20,23,27]
private noncomputable def box1417 : List (Fin 30) := [2,5,9,15,21,25,28]
private noncomputable def box1418 : List (Fin 30) := [5,9,12,14,17,21,25]
private noncomputable def box1419 : List (Fin 30) := [2,8,12,16,18,21,28]
private noncomputable def box1420 : List (Fin 30) := [2,9,12,14,18,23,27]
private noncomputable def box1421 : List (Fin 30) := [2,8,13,14,17,23,28]
private noncomputable def box1422 : List (Fin 30) := [3,7,12,14,18,21,28]
private noncomputable def box1423 : List (Fin 30) := [2,7,13,15,18,22,28]
private noncomputable def leaf239 : SignCertificate.Tree 30 := .leaf [(390,box1409),(1260,box1408),(1260,box7),(210,box1410),(210,box1411),(630,box1412),(30,box1413),(60,box1414),(30,box1415),(240,box1416),(300,box1417),(330,box1418),(150,box1419),(90,box1420),(60,box1421),(120,box1422),(30,box1423)] [] 1260
private theorem checked239 : leaf239.checkCount tally 6 475020 mask236 pos236 neg238 := by decide +kernel
private theorem ok239 : SignCertificate.Excludes 29 6 pos236 neg238 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf239 thresholdOK eq236 checked239
private noncomputable def box1424 : List (Fin 30) := [2,5,7,12,18,21,28]
private noncomputable def pos240 := box1424 :: pos238
private noncomputable def neg240 := box1424 :: seedNeg
private noncomputable def mask240 := fullMask 1 box1424 ||| mask238
private theorem eq240 : fullUnion 1 pos240 = mask240 := congrArg (fun a => fullMask 1 box1424 ||| a) eq238
private noncomputable def box1425 : List (Fin 30) := [1,6,10,15,20,25,29]
private noncomputable def box1426 : List (Fin 30) := [1,7,13,15,19,23,29]
private noncomputable def box1427 : List (Fin 30) := [5,9,13,16,17,19,25]
private noncomputable def box1428 : List (Fin 30) := [3,9,10,14,18,22,27]
private noncomputable def box1429 : List (Fin 30) := [3,8,10,14,19,22,27]
private noncomputable def box1430 : List (Fin 30) := [1,8,12,14,17,25,29]
private noncomputable def box1431 : List (Fin 30) := [3,8,10,15,17,23,27]
private noncomputable def box1432 : List (Fin 30) := [3,6,9,14,17,23,29]
private noncomputable def box1433 : List (Fin 30) := [1,9,14,15,21,23,27]
private noncomputable def box1434 : List (Fin 30) := [6,9,10,13,18,22,25]
private noncomputable def box1435 : List (Fin 30) := [1,6,9,14,23,25,29]
private noncomputable def leaf241 : SignCertificate.Tree 30 := .leaf [(30,box1425),(240,box7),(60,box1426),(240,box1424),(30,box1427),(60,box1428),(30,box1429),(60,box1430),(60,box1431),(30,box1432),(30,box1433),(30,box1434),(30,box1435)] [(30,box841)] 210
private theorem checked241 : leaf241.checkCount tally 6 475020 mask238 pos238 neg240 := by decide +kernel
private theorem ok241 : SignCertificate.Excludes 29 6 pos238 neg240 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf241 thresholdOK eq238 checked241
private noncomputable def box1436 : List (Fin 30) := [5,7,10,13,15,17,22]
private noncomputable def pos242 := box1436 :: pos240
private noncomputable def neg242 := box1436 :: seedNeg
private noncomputable def mask242 := fullMask 1 box1436 ||| mask240
private theorem eq242 : fullUnion 1 pos242 = mask242 := congrArg (fun a => fullMask 1 box1436 ||| a) eq240
private noncomputable def box1437 : List (Fin 30) := [2,6,8,17,21,26,27]
private noncomputable def box1438 : List (Fin 30) := [1,6,8,14,22,26,29]
private noncomputable def box1439 : List (Fin 30) := [2,3,11,14,23,25,29]
private noncomputable def box1440 : List (Fin 30) := [2,3,8,19,23,25,29]
private noncomputable def box1441 : List (Fin 30) := [3,8,9,14,17,23,28]
private noncomputable def box1442 : List (Fin 30) := [3,9,11,14,19,21,26]
private noncomputable def box1443 : List (Fin 30) := [1,3,9,18,21,28,29]
private noncomputable def box1444 : List (Fin 30) := [2,6,10,14,19,25,28]
private noncomputable def box1445 : List (Fin 30) := [2,6,8,12,19,27,29]
private noncomputable def box1446 : List (Fin 30) := [1,8,12,14,19,25,28]
private noncomputable def box1447 : List (Fin 30) := [3,6,12,14,19,21,28]
private noncomputable def box1448 : List (Fin 30) := [2,6,8,13,21,27,28]
private noncomputable def box1449 : List (Fin 30) := [1,8,13,18,19,23,27]
private noncomputable def box1450 : List (Fin 30) := [1,9,12,17,19,23,27]
private noncomputable def leaf243 : SignCertificate.Tree 30 := .leaf [(150,box1437),(210,box1438),(2520,box1436),(2520,box7),(750,box1439),(600,box1440),(240,box1441),(300,box1442),(450,box1443),(30,box1444),(510,box1445),(960,box976),(180,box1446),(180,box1447),(480,box1448),(150,box1449),(570,box1450)] [] 2520
private theorem checked243 : leaf243.checkCount tally 6 475020 mask240 pos240 neg242 := by decide +kernel
private theorem ok243 : SignCertificate.Excludes 29 6 pos240 neg242 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf243 thresholdOK eq240 checked243
private noncomputable def box1451 : List (Fin 30) := [1,7,12,15,18,19,27]
private noncomputable def pos244 := box1451 :: pos242
private noncomputable def neg244 := box1451 :: seedNeg
private noncomputable def mask244 := fullMask 1 box1451 ||| mask242
private theorem eq244 : fullUnion 1 pos244 = mask244 := congrArg (fun a => fullMask 1 box1451 ||| a) eq242
private noncomputable def box1452 : List (Fin 30) := [2,5,9,14,22,24,28]
private noncomputable def box1453 : List (Fin 30) := [3,6,10,13,17,22,29]
private noncomputable def box1454 : List (Fin 30) := [3,6,8,10,21,25,29]
private noncomputable def box1455 : List (Fin 30) := [2,6,9,13,20,23,29]
private noncomputable def box1456 : List (Fin 30) := [3,5,8,17,20,23,28]
private noncomputable def box1457 : List (Fin 30) := [5,6,10,14,20,23,25]
private noncomputable def box1458 : List (Fin 30) := [2,5,8,13,20,25,29]
private noncomputable def box1459 : List (Fin 30) := [2,8,10,14,17,22,29]
private noncomputable def box1460 : List (Fin 30) := [3,8,9,13,17,23,28]
private noncomputable def box1461 : List (Fin 30) := [3,6,10,14,20,22,27]
private noncomputable def leaf245 : SignCertificate.Tree 30 := .leaf [(180,box1452),(420,box1451),(420,box7),(120,box1453),(60,box1454),(90,box1455),(60,box1456),(120,box1457),(60,box1458),(90,box1459),(150,box1460),(30,box1461)] [] 420
private theorem checked245 : leaf245.checkCount tally 6 475020 mask242 pos242 neg244 := by decide +kernel
private theorem ok245 : SignCertificate.Excludes 29 6 pos242 neg244 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf245 thresholdOK eq242 checked245
private noncomputable def box1462 : List (Fin 30) := [3,7,9,13,14,21,28]
private noncomputable def pos246 := box1462 :: pos244
private noncomputable def neg246 := box1462 :: seedNeg
private noncomputable def mask246 : Nat := unionDigits% 30 1 1 mask230 [1,5,8,14,19,22,27] [2,6,8,12,17,22,25] [3,7,10,13,17,19,22] [1,5,8,10,19,22,29] [2,5,7,12,18,21,28] [5,7,10,13,15,17,22] [1,7,12,15,18,19,27] [3,7,9,13,14,21,28]
private theorem cached246 : fullMask 1 box1462 ||| mask244 = mask246 := by decide +kernel
private theorem eq246 : fullUnion 1 pos246 = mask246 := (congrArg (fun a => fullMask 1 box1462 ||| a) eq244).trans cached246
private noncomputable def box1463 : List (Fin 30) := [2,5,10,15,19,22,29]
private noncomputable def box1464 : List (Fin 30) := [2,5,10,16,18,22,29]
private noncomputable def box1465 : List (Fin 30) := [1,6,10,14,18,25,29]
private noncomputable def box1466 : List (Fin 30) := [1,5,10,16,18,25,29]
private noncomputable def box1467 : List (Fin 30) := [1,8,10,15,18,23,29]
private noncomputable def box1468 : List (Fin 30) := [1,6,8,13,21,25,29]
private noncomputable def box1469 : List (Fin 30) := [2,6,9,16,18,25,27]
private noncomputable def box1470 : List (Fin 30) := [1,3,8,19,22,25,29]
private noncomputable def box1471 : List (Fin 30) := [1,6,12,17,22,23,27]
private noncomputable def box1472 : List (Fin 30) := [5,7,10,12,19,23,25]
private noncomputable def box1473 : List (Fin 30) := [2,5,8,15,22,25,27]
private noncomputable def box1474 : List (Fin 30) := [2,6,11,17,19,23,26]
private noncomputable def box1475 : List (Fin 30) := [2,6,10,15,18,25,27]
private noncomputable def box1476 : List (Fin 30) := [5,8,11,15,18,19,25]
private noncomputable def box1477 : List (Fin 30) := [5,7,9,12,17,22,27]
private noncomputable def box1478 : List (Fin 30) := [5,7,8,12,19,23,27]
private noncomputable def box1479 : List (Fin 30) := [1,5,8,17,22,25,28]
private noncomputable def leaf247 : SignCertificate.Tree 30 := .leaf [(630,box7),(570,box1462),(150,box1463),(90,box1464),(60,box1465),(30,box1466),(180,box1467),(60,box1468),(30,box1469),(60,box1470),(180,box1471),(30,box1472),(60,box1473),(210,box1474),(90,box1475),(150,box1476),(30,box1477),(30,box1478),(60,box1479)] [] 630
private theorem checked247 : leaf247.checkCount tally 6 475020 mask244 pos244 neg246 := by decide +kernel
private theorem ok247 : SignCertificate.Excludes 29 6 pos244 neg246 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf247 thresholdOK eq244 checked247
private noncomputable def box1480 : List (Fin 30) := [2,3,5,14,22,27,29]
private noncomputable def box1481 : List (Fin 30) := [7,8,11,13,14,22,25]
private noncomputable def box1482 : List (Fin 30) := [3,5,10,12,20,23,27]
private noncomputable def box1483 : List (Fin 30) := [6,9,12,15,17,18,23]
private noncomputable def box1484 : List (Fin 30) := [5,6,10,13,17,18,29]
private noncomputable def box1485 : List (Fin 30) := [5,10,13,15,17,18,23]
private noncomputable def box1486 : List (Fin 30) := [2,7,10,15,19,22,26]
private noncomputable def box1487 : List (Fin 30) := [1,3,8,18,22,25,28]
private noncomputable def box1488 : List (Fin 30) := [2,6,7,14,19,25,28]
private noncomputable def box1489 : List (Fin 30) := [4,6,10,13,15,20,29]
private noncomputable def box1490 : List (Fin 30) := [1,5,9,12,21,26,28]
private noncomputable def box1491 : List (Fin 30) := [1,6,12,15,20,21,29]
private noncomputable def box1492 : List (Fin 30) := [3,8,9,14,19,21,27]
private noncomputable def box1493 : List (Fin 30) := [4,9,13,14,18,21,22]
private noncomputable def box1494 : List (Fin 30) := [3,9,12,13,19,21,24]
private noncomputable def leaf248 : SignCertificate.Tree 30 := .leaf [(180,box1480),(60,box1481),(90,box1482),(630,box7),(240,box1483),(90,box1484),(30,box1485),(270,box1039),(120,box1486),(180,box1487),(330,box1488),(30,box1489),(120,box1490),(60,box1491),(120,box1492),(90,box1493),(60,box1494)] [] 630
private theorem checked248 : leaf248.checkCount tally 6 475020 mask246 pos246 seedNeg := by decide +kernel
private theorem ok248 : SignCertificate.Excludes 29 6 pos246 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf248 thresholdOK eq246 checked248
private theorem ok246 : SignCertificate.Excludes 29 6 pos244 seedNeg := SignCertificate.splitExcludes box1462 (by decide) ok248 ok247
private theorem ok244 : SignCertificate.Excludes 29 6 pos242 seedNeg := SignCertificate.splitExcludes box1451 (by decide) ok246 ok245
private theorem ok242 : SignCertificate.Excludes 29 6 pos240 seedNeg := SignCertificate.splitExcludes box1436 (by decide) ok244 ok243
private theorem ok240 : SignCertificate.Excludes 29 6 pos238 seedNeg := SignCertificate.splitExcludes box1424 (by decide) ok242 ok241
private theorem ok238 : SignCertificate.Excludes 29 6 pos236 seedNeg := SignCertificate.splitExcludes box1408 (by decide) ok240 ok239
private theorem ok236 : SignCertificate.Excludes 29 6 pos234 seedNeg := SignCertificate.splitExcludes box1402 (by decide) ok238 ok237
private theorem ok234 : SignCertificate.Excludes 29 6 pos232 seedNeg := SignCertificate.splitExcludes box1389 (by decide) ok236 ok235
private theorem ok232 : SignCertificate.Excludes 29 6 pos230 seedNeg := SignCertificate.splitExcludes box1377 (by decide) ok234 ok233
private theorem ok230 : SignCertificate.Excludes 29 6 pos210 seedNeg := SignCertificate.splitExcludes box1368 (by decide) ok232 ok231
private theorem ok210 : SignCertificate.Excludes 29 6 pos208 seedNeg := SignCertificate.splitExcludes box1231 (by decide) ok230 ok211
private theorem ok208 : SignCertificate.Excludes 29 6 pos206 seedNeg := SignCertificate.splitExcludes box1222 (by decide) ok210 ok209
private theorem ok206 : SignCertificate.Excludes 29 6 pos148 seedNeg := SignCertificate.splitExcludes box1213 (by decide) ok208 ok207
private theorem ok148 : SignCertificate.Excludes 29 6 pos146 seedNeg := SignCertificate.splitExcludes box841 (by decide) ok206 ok149
private theorem ok146 : SignCertificate.Excludes 29 6 pos144 seedNeg := SignCertificate.splitExcludes box833 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 seedNeg := SignCertificate.splitExcludes box818 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 seedNeg := SignCertificate.splitExcludes box812 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 seedNeg := SignCertificate.splitExcludes box801 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.splitExcludes box800 (by decide) ok140 region2
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box764 (by decide) ok138 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box757 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box749 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box736 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box730 (by decide) ok122 ok121
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box8 (by decide) ok120 ok1

theorem region3 : SignCertificate.Excludes 29 6 [[3,7,9,12,14,18,22],[1,5,8,10,15,21,28],[3,5,7,10,14,18,25],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,4,11,16,20,24,26]] := ok0

end MMSConjecture.N30K7
