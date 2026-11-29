import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,3,13,14,19,24,28]
private noncomputable def box1 : List (Fin 30) := [1,5,10,14,17,21,23]
private noncomputable def box2 : List (Fin 30) := [1,3,7,14,18,22,27]
private noncomputable def box3 : List (Fin 30) := [2,3,6,9,14,19,29]
private noncomputable def box4 : List (Fin 30) := [1,5,9,13,18,21,25]
private noncomputable def box5 : List (Fin 30) := [0,5,9,14,16,25,28]
private noncomputable def box6 : List (Fin 30) := [3,7,9,12,14,18,22]
private noncomputable def box7 : List (Fin 30) := [1,5,8,10,15,21,28]
private noncomputable def box8 : List (Fin 30) := [3,5,7,10,14,18,25]
private noncomputable def box9 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box10 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box11 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box12 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12]
private noncomputable def box13 : List (Fin 30) := [0,5,13,17,21,23,25]
private noncomputable def box14 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def seedNeg : List (List (Fin 30)) := [box13,box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [3,5,7,10,14,18,25] [1,5,8,10,15,21,28] [3,7,9,12,14,18,22] [0,5,9,14,16,25,28] [1,5,9,13,18,21,25] [2,3,6,9,14,19,29] [1,3,7,14,18,22,27] [1,5,10,14,17,21,23] [0,3,13,14,19,24,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box15 : List (Fin 30) := [0,7,10,16,18,23,27]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 30) := [2,4,7,11,16,20,27]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 30) := [1,8,9,15,23,27,29]
private noncomputable def box18 : List (Fin 30) := [1,10,13,14,23,24,29]
private noncomputable def box19 : List (Fin 30) := [1,9,12,14,21,25,29]
private noncomputable def box20 : List (Fin 30) := [1,8,12,15,20,25,29]
private noncomputable def box21 : List (Fin 30) := [1,10,14,15,18,26,29]
private noncomputable def box22 : List (Fin 30) := [3,9,12,15,19,24,26]
private noncomputable def box23 : List (Fin 30) := [6,9,10,15,18,24,26]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(120,box14),(1140,box16),(60,box17),(150,box15),(90,box18),(120,box19),(60,box20),(210,box21),(120,box22),(180,box23),(450,box13)] [] 630
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box24 : List (Fin 30) := [2,4,8,11,14,20,29]
private noncomputable def pos3 := box24 :: pos1
private noncomputable def neg3 := box24 :: neg0
private noncomputable def mask3 := fullMask 1 box24 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box24 ||| a) eq1
private noncomputable def box25 : List (Fin 30) := [3,6,9,15,21,25,28]
private noncomputable def box26 : List (Fin 30) := [3,7,9,16,19,25,28]
private noncomputable def box27 : List (Fin 30) := [3,6,12,15,19,26,27]
private noncomputable def box28 : List (Fin 30) := [5,9,10,13,19,22,28]
private noncomputable def box29 : List (Fin 30) := [3,9,13,15,17,22,28]
private noncomputable def box30 : List (Fin 30) := [5,8,12,15,18,22,26]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(60,box25),(120,box14),(210,box24),(30,box26),(180,box15),(60,box27),(30,box28),(60,box29),(120,box13),(30,box30)] [] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box31 : List (Fin 30) := [3,6,8,12,15,19,28]
private noncomputable def pos5 := box31 :: pos3
private noncomputable def neg5 := box31 :: neg0
private noncomputable def mask5 := fullMask 1 box31 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box31 ||| a) eq3
private noncomputable def box32 : List (Fin 30) := [2,8,12,14,20,22,29]
private noncomputable def box33 : List (Fin 30) := [2,9,10,14,20,23,29]
private noncomputable def box34 : List (Fin 30) := [2,9,11,14,22,25,27]
private noncomputable def box35 : List (Fin 30) := [2,6,9,14,22,25,29]
private noncomputable def box36 : List (Fin 30) := [2,5,9,14,22,27,29]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box31),(60,box32),(120,box13),(30,box33),(120,box15),(30,box34),(30,box35),(60,box36)] [(30,box0)] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box37 : List (Fin 30) := [1,2,6,9,19,24,29]
private noncomputable def pos7 := box37 :: pos5
private noncomputable def neg7 := box37 :: neg0
private noncomputable def mask7 := fullMask 1 box37 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box37 ||| a) eq5
private noncomputable def box38 : List (Fin 30) := [4,7,12,14,17,23,28]
private noncomputable def box39 : List (Fin 30) := [3,7,12,16,18,23,27]
private noncomputable def box40 : List (Fin 30) := [4,8,12,15,17,22,27]
private noncomputable def box41 : List (Fin 30) := [5,8,12,13,17,22,28]
private noncomputable def box42 : List (Fin 30) := [3,10,12,15,18,22,27]
private noncomputable def box43 : List (Fin 30) := [5,8,13,15,18,21,26]
private noncomputable def box44 : List (Fin 30) := [3,8,13,15,21,22,26]
private noncomputable def box45 : List (Fin 30) := [3,7,11,15,18,23,28]
private noncomputable def box46 : List (Fin 30) := [3,7,10,14,19,24,28]
private noncomputable def box47 : List (Fin 30) := [3,7,13,14,20,22,28]
private noncomputable def box48 : List (Fin 30) := [4,9,12,15,17,21,28]
private noncomputable def box49 : List (Fin 30) := [3,9,12,14,17,23,28]
private noncomputable def box50 : List (Fin 30) := [8,10,11,14,17,21,27]
private noncomputable def box51 : List (Fin 30) := [5,8,11,14,20,21,27]
private noncomputable def box52 : List (Fin 30) := [5,9,12,14,21,22,25]
private noncomputable def box53 : List (Fin 30) := [5,8,12,14,17,22,27]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(510,box14),(840,box37),(120,box38),(60,box39),(270,box15),(90,box40),(120,box41),(120,box42),(210,box43),(120,box44),(120,box13),(180,box45),(90,box46),(120,box47),(120,box48),(90,box49),(30,box50),(120,box51),(120,box52),(150,box53)] [] 840
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box54 : List (Fin 30) := [0,9,12,15,17,21,26]
private noncomputable def pos9 := box54 :: pos7
private noncomputable def neg9 := box54 :: neg0
private noncomputable def mask9 := fullMask 1 box54 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box54 ||| a) eq7
private noncomputable def box55 : List (Fin 30) := [2,5,6,11,18,23,27]
private noncomputable def pos10 := box55 :: pos7
private noncomputable def neg10 := box55 :: neg9
private noncomputable def mask10 := fullMask 1 box55 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box55 ||| a) eq7
private noncomputable def box56 : List (Fin 30) := [8,9,10,15,20,22,25]
private noncomputable def box57 : List (Fin 30) := [3,9,10,14,18,22,29]
private noncomputable def box58 : List (Fin 30) := [3,7,10,14,20,22,29]
private noncomputable def box59 : List (Fin 30) := [4,10,12,14,19,24,25]
private noncomputable def box60 : List (Fin 30) := [4,8,10,14,19,22,28]
private noncomputable def box61 : List (Fin 30) := [4,7,10,15,17,22,29]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(630,box55),(330,box14),(30,box56),(30,box57),(180,box58),(360,box54),(30,box59),(60,box13),(30,box60),(30,box61),(90,box15)] [] 420
private theorem checked11 : leaf11.checkCount tally 6 475020 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box62 : List (Fin 30) := [2,4,7,10,20,24,25]
private noncomputable def pos12 := box62 :: pos10
private noncomputable def neg12 := box62 :: neg9
private noncomputable def mask12 := fullMask 1 box62 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box62 ||| a) eq10
private noncomputable def box63 : List (Fin 30) := [1,6,14,17,18,26,29]
private noncomputable def box64 : List (Fin 30) := [3,6,14,15,18,23,28]
private noncomputable def box65 : List (Fin 30) := [4,6,11,13,18,23,29]
private noncomputable def box66 : List (Fin 30) := [3,6,13,14,19,22,29]
private noncomputable def box67 : List (Fin 30) := [1,5,13,16,19,28,29]
private noncomputable def box68 : List (Fin 30) := [5,6,9,14,19,23,29]
private noncomputable def box69 : List (Fin 30) := [5,6,12,14,19,22,28]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(570,box62),(30,box63),(30,box13),(270,box15),(390,box54),(60,box64),(30,box65),(210,box66),(120,box67),(30,box68),(60,box69)] [] 420
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box70 : List (Fin 30) := [2,3,7,13,18,19,29]
private noncomputable def pos14 := box70 :: pos12
private noncomputable def neg14 := box70 :: neg9
private noncomputable def mask14 := fullMask 1 box70 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box70 ||| a) eq12
private noncomputable def box71 : List (Fin 30) := [5,6,7,16,22,26,28]
private noncomputable def box72 : List (Fin 30) := [4,8,10,14,16,25,28]
private noncomputable def box73 : List (Fin 30) := [6,9,12,15,17,22,25]
private noncomputable def box74 : List (Fin 30) := [5,6,10,14,22,23,27]
private noncomputable def box75 : List (Fin 30) := [4,8,9,12,22,24,28]
private noncomputable def box76 : List (Fin 30) := [5,8,9,11,23,25,28]
private noncomputable def box77 : List (Fin 30) := [4,6,8,15,21,25,28]
private noncomputable def box78 : List (Fin 30) := [1,7,12,15,22,25,28]
private noncomputable def box79 : List (Fin 30) := [1,8,11,15,21,25,28]
private noncomputable def box80 : List (Fin 30) := [5,8,11,14,15,25,28]
private noncomputable def box81 : List (Fin 30) := [5,6,10,12,21,25,28]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(4830,box70),(90,box71),(3270,box14),(120,box72),(1320,box13),(1560,box15),(150,box73),(3150,box54),(2670,box74),(990,box75),(540,box76),(450,box77),(60,box78),(300,box79),(720,box80),(480,box81)] [] 4830
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box82 : List (Fin 30) := [0,6,11,15,19,22,27]
private noncomputable def pos16 := box82 :: pos14
private noncomputable def neg16 := box82 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,11,16,20,27] [2,4,8,11,14,20,29] [3,6,8,12,15,19,28] [1,2,6,9,19,24,29] [2,5,6,11,18,23,27] [2,4,7,10,20,24,25] [2,3,7,13,18,19,29] [0,6,11,15,19,22,27]
private theorem cached16 : fullMask 1 box82 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box82 ||| a) eq14).trans cached16
private noncomputable def box83 : List (Fin 30) := [1,7,10,14,17,19,23]
private noncomputable def pos17 := box83 :: pos14
private noncomputable def neg17 := box83 :: neg16
private noncomputable def mask17 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,11,16,20,27] [2,4,8,11,14,20,29] [3,6,8,12,15,19,28] [1,2,6,9,19,24,29] [2,5,6,11,18,23,27] [2,4,7,10,20,24,25] [2,3,7,13,18,19,29] [1,7,10,14,17,19,23]
private theorem cached17 : fullMask 1 box83 ||| mask14 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box83 ||| a) eq14).trans cached17
private noncomputable def box84 : List (Fin 30) := [3,5,9,13,23,25,29]
private noncomputable def box85 : List (Fin 30) := [3,5,13,17,21,22,28]
private noncomputable def box86 : List (Fin 30) := [3,5,12,18,21,22,28]
private noncomputable def box87 : List (Fin 30) := [5,6,9,13,20,25,28]
private noncomputable def box88 : List (Fin 30) := [3,6,9,13,21,27,28]
private noncomputable def box89 : List (Fin 30) := [2,5,8,16,21,26,29]
private noncomputable def box90 : List (Fin 30) := [2,5,12,16,18,25,29]
private noncomputable def box91 : List (Fin 30) := [4,5,9,15,17,28,29]
private noncomputable def box92 : List (Fin 30) := [2,5,9,13,22,28,29]
private noncomputable def box93 : List (Fin 30) := [3,5,8,13,25,26,29]
private noncomputable def box94 : List (Fin 30) := [3,5,11,12,20,27,29]
private noncomputable def box95 : List (Fin 30) := [4,6,8,11,22,28,29]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(2580,box14),(5280,box83),(570,box84),(60,box85),(30,box86),(180,box87),(930,box82),(1980,box88),(720,box89),(450,box90),(510,box91),(120,box92),(450,box93),(270,box94),(270,box95)] [] 3360
private theorem checked18 : leaf18.checkCount tally 6 475020 mask14 pos14 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos14 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq14 checked18
private noncomputable def box96 : List (Fin 30) := [3,4,7,9,18,24,28]
private noncomputable def pos19 := box96 :: pos17
private noncomputable def neg19 := box96 :: neg16
private noncomputable def mask19 := fullMask 1 box96 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box96 ||| a) eq17
private noncomputable def box97 : List (Fin 30) := [2,8,11,13,17,26,29]
private noncomputable def box98 : List (Fin 30) := [5,8,13,14,19,20,27]
private noncomputable def box99 : List (Fin 30) := [2,6,11,14,19,25,29]
private noncomputable def box100 : List (Fin 30) := [2,8,12,13,19,23,29]
private noncomputable def box101 : List (Fin 30) := [2,6,9,14,21,25,29]
private noncomputable def box102 : List (Fin 30) := [2,8,10,14,23,25,27]
private noncomputable def box103 : List (Fin 30) := [5,8,10,13,16,22,29]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(30,box97),(150,box14),(420,box96),(30,box98),(30,box15),(330,box82),(240,box54),(150,box13),(60,box99),(210,box100),(30,box101),(30,box102),(90,box103)] [] 420
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box104 : List (Fin 30) := [2,3,9,12,16,24,28]
private noncomputable def pos21 := box104 :: pos19
private noncomputable def neg21 := box104 :: neg16
private noncomputable def mask21 := fullMask 1 box104 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box104 ||| a) eq19
private noncomputable def box105 : List (Fin 30) := [2,8,9,15,20,23,29]
private noncomputable def box106 : List (Fin 30) := [5,8,12,14,18,19,29]
private noncomputable def box107 : List (Fin 30) := [6,7,8,13,20,23,29]
private noncomputable def box108 : List (Fin 30) := [5,7,8,13,21,23,29]
private noncomputable def box109 : List (Fin 30) := [5,7,8,19,20,22,28]
private noncomputable def box110 : List (Fin 30) := [5,8,10,15,20,21,26]
private noncomputable def box111 : List (Fin 30) := [3,5,11,16,20,22,29]
private noncomputable def box112 : List (Fin 30) := [5,6,10,14,18,22,29]
private noncomputable def box113 : List (Fin 30) := [5,8,11,14,18,22,26]
private noncomputable def box114 : List (Fin 30) := [4,7,10,14,18,21,29]
private noncomputable def box115 : List (Fin 30) := [6,8,10,14,19,22,26]
private noncomputable def box116 : List (Fin 30) := [4,8,10,14,20,23,26]
private noncomputable def box117 : List (Fin 30) := [1,8,10,14,20,26,29]
private noncomputable def box118 : List (Fin 30) := [4,6,8,14,19,25,29]
private noncomputable def box119 : List (Fin 30) := [5,7,8,15,18,23,29]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(90,box105),(11100,box14),(21750,box104),(5100,box15),(1650,box106),(3060,box107),(2520,box108),(180,box109),(16740,box82),(3750,box110),(90,box111),(8490,box13),(1410,box112),(2490,box113),(7080,box114),(930,box115),(1320,box116),(2250,box117),(2340,box118),(1260,box119)] [] 21840
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box120 : List (Fin 30) := [2,3,7,9,17,27,29]
private noncomputable def pos23 := box120 :: pos21
private noncomputable def neg23 := box120 :: neg16
private noncomputable def mask23 := fullMask 1 box120 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box120 ||| a) eq21
private noncomputable def box121 : List (Fin 30) := [4,10,12,15,19,23,24]
private noncomputable def box122 : List (Fin 30) := [5,8,13,15,19,22,24]
private noncomputable def box123 : List (Fin 30) := [4,6,10,14,19,23,28]
private noncomputable def box124 : List (Fin 30) := [6,8,10,14,16,22,28]
private noncomputable def box125 : List (Fin 30) := [4,10,13,14,18,22,25]
private noncomputable def box126 : List (Fin 30) := [5,8,12,14,18,23,25]
private noncomputable def box127 : List (Fin 30) := [5,8,13,14,20,21,25]
private noncomputable def box128 : List (Fin 30) := [5,8,12,13,20,23,25]
private noncomputable def box129 : List (Fin 30) := [8,10,12,14,19,21,24]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(300,box14),(420,box120),(180,box13),(120,box54),(30,box121),(30,box122),(60,box123),(240,box82),(120,box124),(30,box125),(90,box126),(60,box127),(60,box128),(60,box129)] [] 420
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box130 : List (Fin 30) := [3,7,9,12,14,20,27]
private noncomputable def pos25 := box130 :: pos23
private noncomputable def neg25 := box130 :: neg16
private noncomputable def mask25 := fullMask 1 box130 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box130 ||| a) eq23
private noncomputable def box131 : List (Fin 30) := [2,6,10,16,18,24,29]
private noncomputable def box132 : List (Fin 30) := [4,5,10,15,18,23,29]
private noncomputable def box133 : List (Fin 30) := [2,7,8,15,19,26,29]
private noncomputable def box134 : List (Fin 30) := [2,5,8,17,21,25,29]
private noncomputable def box135 : List (Fin 30) := [2,6,13,18,19,25,26]
private noncomputable def box136 : List (Fin 30) := [2,5,9,16,19,26,29]
private noncomputable def box137 : List (Fin 30) := [2,4,8,18,24,25,29]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(120,box14),(240,box130),(120,box82),(60,box15),(60,box131),(30,box132),(120,box13),(30,box133),(30,box134),(30,box135),(30,box136),(30,box137)] [] 210
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box138 : List (Fin 30) := [1,4,11,15,17,21,24]
private noncomputable def pos27 := box138 :: pos25
private noncomputable def neg27 := box138 :: neg16
private noncomputable def mask27 := fullMask 1 box138 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box138 ||| a) eq25
private noncomputable def box139 : List (Fin 30) := [3,6,8,13,20,26,29]
private noncomputable def box140 : List (Fin 30) := [5,8,9,13,18,23,28]
private noncomputable def box141 : List (Fin 30) := [2,8,12,13,20,23,28]
private noncomputable def box142 : List (Fin 30) := [3,5,9,14,20,25,29]
private noncomputable def box143 : List (Fin 30) := [3,8,9,12,22,25,28]
private noncomputable def box144 : List (Fin 30) := [2,7,9,13,19,26,29]
private noncomputable def box145 : List (Fin 30) := [2,6,10,14,20,26,28]
private noncomputable def box146 : List (Fin 30) := [5,8,10,14,18,22,26]
private noncomputable def box147 : List (Fin 30) := [2,6,8,14,22,25,29]
private noncomputable def box148 : List (Fin 30) := [3,7,8,13,22,26,28]
private noncomputable def box149 : List (Fin 30) := [5,6,10,13,19,23,28]
private noncomputable def box150 : List (Fin 30) := [3,7,9,14,19,25,28]
private noncomputable def box151 : List (Fin 30) := [3,8,12,13,19,23,27]
private noncomputable def box152 : List (Fin 30) := [3,5,8,14,21,25,29]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(720,box138),(60,box14),(240,box82),(330,box15),(90,box139),(90,box140),(90,box141),(180,box142),(90,box143),(210,box144),(210,box145),(30,box146),(30,box147),(30,box148),(60,box149),(60,box150),(60,box151),(120,box152)] [] 630
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box153 : List (Fin 30) := [2,7,8,13,16,21,28]
private noncomputable def pos29 := box153 :: pos27
private noncomputable def neg29 := box153 :: neg16
private noncomputable def mask29 := fullMask 1 box153 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box153 ||| a) eq27
private noncomputable def box154 : List (Fin 30) := [3,5,10,14,18,25,29]
private noncomputable def box155 : List (Fin 30) := [3,5,9,14,19,25,29]
private noncomputable def box156 : List (Fin 30) := [4,6,10,14,19,23,27]
private noncomputable def box157 : List (Fin 30) := [3,6,10,12,20,24,29]
private noncomputable def box158 : List (Fin 30) := [3,8,10,12,19,23,29]
private noncomputable def box159 : List (Fin 30) := [4,9,10,15,18,23,25]
private noncomputable def box160 : List (Fin 30) := [4,8,9,12,22,24,27]
private noncomputable def box161 : List (Fin 30) := [5,6,10,12,22,24,27]
private noncomputable def box162 : List (Fin 30) := [3,5,9,15,20,23,29]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(1260,box14),(690,box154),(390,box155),(1710,box153),(420,box13),(210,box156),(420,box54),(1050,box82),(390,box157),(60,box158),(240,box15),(60,box159),(150,box160),(30,box161),(150,box162)] [(30,box0)] 1680
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box163 : List (Fin 30) := [1,2,6,16,22,23,27]
private noncomputable def pos31 := box163 :: pos29
private noncomputable def neg31 := box163 :: neg16
private noncomputable def mask31 := fullMask 1 box163 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box163 ||| a) eq29
private noncomputable def box164 : List (Fin 30) := [3,8,11,13,21,23,26]
private noncomputable def box165 : List (Fin 30) := [3,8,12,14,18,21,28]
private noncomputable def box166 : List (Fin 30) := [5,8,11,13,17,20,28]
private noncomputable def box167 : List (Fin 30) := [3,5,11,14,19,25,28]
private noncomputable def box168 : List (Fin 30) := [7,8,10,14,19,21,25]
private noncomputable def box169 : List (Fin 30) := [4,7,8,13,20,25,28]
private noncomputable def box170 : List (Fin 30) := [4,7,10,14,19,20,29]
private noncomputable def box171 : List (Fin 30) := [4,7,12,14,18,24,25]
private noncomputable def box172 : List (Fin 30) := [3,5,9,15,18,25,29]
private noncomputable def box173 : List (Fin 30) := [5,7,10,12,15,25,29]
private noncomputable def box174 : List (Fin 30) := [4,7,10,13,18,21,29]
private noncomputable def box175 : List (Fin 30) := [3,6,10,13,19,23,29]
private noncomputable def box176 : List (Fin 30) := [3,8,9,13,19,23,29]
private noncomputable def box177 : List (Fin 30) := [4,8,10,13,19,23,26]
private noncomputable def box178 : List (Fin 30) := [3,8,10,14,19,25,26]
private noncomputable def box179 : List (Fin 30) := [3,8,10,13,18,24,28]
private noncomputable def box180 : List (Fin 30) := [4,5,8,13,20,25,29]
private noncomputable def box181 : List (Fin 30) := [3,5,9,14,20,24,29]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(90,box164),(300,box82),(3000,box54),(1320,box14),(4620,box163),(180,box165),(1440,box166),(1470,box167),(540,box168),(180,box169),(1290,box170),(780,box171),(660,box172),(660,box173),(810,box174),(60,box175),(750,box176),(60,box177),(150,box178),(1050,box179),(180,box180),(210,box181)] [] 4620
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box182 : List (Fin 30) := [5,8,10,12,14,18,22]
private noncomputable def pos33 := box182 :: pos31
private noncomputable def neg33 := box182 :: neg16
private noncomputable def mask33 : Nat := unionDigits% 30 1 1 mask17 [3,4,7,9,18,24,28] [2,3,9,12,16,24,28] [2,3,7,9,17,27,29] [3,7,9,12,14,20,27] [1,4,11,15,17,21,24] [2,7,8,13,16,21,28] [1,2,6,16,22,23,27] [5,8,10,12,14,18,22]
private theorem cached33 : fullMask 1 box182 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box182 ||| a) eq31).trans cached33
private noncomputable def box183 : List (Fin 30) := [2,6,9,14,19,25,29]
private noncomputable def box184 : List (Fin 30) := [1,3,13,16,21,27,29]
private noncomputable def box185 : List (Fin 30) := [2,3,8,18,23,27,29]
private noncomputable def box186 : List (Fin 30) := [3,6,7,17,21,25,28]
private noncomputable def box187 : List (Fin 30) := [3,7,9,13,21,24,28]
private noncomputable def box188 : List (Fin 30) := [2,3,9,17,23,26,29]
private noncomputable def box189 : List (Fin 30) := [2,4,7,17,21,28,29]
private noncomputable def box190 : List (Fin 30) := [2,3,9,15,25,27,29]
private noncomputable def box191 : List (Fin 30) := [2,7,9,15,19,25,28]
private noncomputable def box192 : List (Fin 30) := [3,6,7,13,20,28,29]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(30,box183),(180,box182),(180,box14),(30,box184),(30,box185),(90,box82),(30,box186),(30,box187),(60,box13),(30,box188),(30,box189),(30,box15),(30,box54),(30,box190),(60,box191),(30,box192)] [] 210
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box193 : List (Fin 30) := [2,6,8,13,18,23,28]
private noncomputable def pos35 := box193 :: pos33
private noncomputable def neg35 := box193 :: neg16
private noncomputable def mask35 := fullMask 1 box193 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box193 ||| a) eq33
private noncomputable def box194 : List (Fin 30) := [2,5,9,17,21,22,29]
private noncomputable def box195 : List (Fin 30) := [2,5,9,15,21,25,28]
private noncomputable def box196 : List (Fin 30) := [3,7,9,13,18,23,29]
private noncomputable def box197 : List (Fin 30) := [3,8,9,13,19,25,27]
private noncomputable def box198 : List (Fin 30) := [3,5,10,13,18,25,29]
private noncomputable def box199 : List (Fin 30) := [3,4,10,14,19,25,29]
private noncomputable def box200 : List (Fin 30) := [3,5,10,12,20,24,29]
private noncomputable def box201 : List (Fin 30) := [1,7,10,12,21,25,29]
private noncomputable def box202 : List (Fin 30) := [3,7,10,12,20,25,27]
private noncomputable def box203 : List (Fin 30) := [4,5,7,13,21,25,29]
private noncomputable def box204 : List (Fin 30) := [3,7,10,14,17,22,29]
private noncomputable def box205 : List (Fin 30) := [5,7,10,14,19,22,25]
private noncomputable def box206 : List (Fin 30) := [1,5,8,14,21,28,29]
private noncomputable def box207 : List (Fin 30) := [3,5,8,14,19,25,29]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(330,box194),(480,box195),(210,box13),(2280,box54),(3690,box14),(330,box15),(1230,box82),(90,box196),(60,box197),(3360,box193),(210,box198),(240,box199),(300,box200),(90,box201),(390,box202),(60,box203),(1350,box204),(1080,box205),(150,box206),(1170,box207)] [] 3990
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box208 : List (Fin 30) := [1,3,6,12,21,28,29]
private noncomputable def pos37 := box208 :: pos35
private noncomputable def neg37 := box208 :: neg16
private noncomputable def mask37 := fullMask 1 box208 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box208 ||| a) eq35
private noncomputable def box209 : List (Fin 30) := [5,8,11,13,17,20,26]
private noncomputable def box210 : List (Fin 30) := [4,8,9,15,19,22,25]
private noncomputable def box211 : List (Fin 30) := [4,7,9,15,19,23,25]
private noncomputable def box212 : List (Fin 30) := [2,5,10,18,19,24,27]
private noncomputable def box213 : List (Fin 30) := [2,5,13,15,19,22,28]
private noncomputable def box214 : List (Fin 30) := [3,5,9,15,20,23,28]
private noncomputable def box215 : List (Fin 30) := [2,5,9,14,20,24,29]
private noncomputable def box216 : List (Fin 30) := [4,9,12,14,17,21,24]
private noncomputable def box217 : List (Fin 30) := [5,7,13,14,17,22,24]
private noncomputable def box218 : List (Fin 30) := [2,8,10,13,20,24,27]
private noncomputable def box219 : List (Fin 30) := [2,8,11,14,19,23,26]
private noncomputable def box220 : List (Fin 30) := [2,8,12,15,19,22,25]
private noncomputable def box221 : List (Fin 30) := [2,9,12,14,18,22,26]
private noncomputable def box222 : List (Fin 30) := [3,8,13,14,17,22,25]
private noncomputable def box223 : List (Fin 30) := [2,8,13,14,18,23,26]
private noncomputable def box224 : List (Fin 30) := [5,8,11,14,17,20,25]
private noncomputable def box225 : List (Fin 30) := [5,8,10,14,17,19,28]
private noncomputable def box226 : List (Fin 30) := [4,9,10,14,17,22,25]
private noncomputable def box227 : List (Fin 30) := [4,8,10,13,18,22,26]
private noncomputable def box228 : List (Fin 30) := [4,8,10,15,18,23,24]
private noncomputable def box229 : List (Fin 30) := [5,7,9,13,17,24,27]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(300,box54),(1560,box208),(210,box209),(840,box14),(1050,box15),(330,box82),(30,box210),(540,box211),(270,box212),(210,box213),(30,box214),(330,box215),(30,box216),(90,box217),(30,box218),(60,box219),(360,box220),(210,box221),(300,box222),(120,box223),(450,box224),(90,box225),(210,box226),(150,box227),(90,box228),(210,box229)] [] 1890
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box230 : List (Fin 30) := [5,9,10,12,13,22,29]
private noncomputable def box231 : List (Fin 30) := [4,7,9,15,18,21,25]
private noncomputable def box232 : List (Fin 30) := [2,7,12,15,18,22,25]
private noncomputable def box233 : List (Fin 30) := [3,9,10,13,14,23,29]
private noncomputable def box234 : List (Fin 30) := [3,6,9,14,17,24,28]
private noncomputable def box235 : List (Fin 30) := [3,6,12,14,17,20,28]
private noncomputable def box236 : List (Fin 30) := [2,5,9,13,20,27,28]
private noncomputable def box237 : List (Fin 30) := [1,5,9,14,21,27,28]
private noncomputable def box238 : List (Fin 30) := [2,4,9,12,21,26,29]
private noncomputable def box239 : List (Fin 30) := [2,8,10,14,18,21,28]
private noncomputable def box240 : List (Fin 30) := [2,8,9,14,20,22,28]
private noncomputable def box241 : List (Fin 30) := [3,5,8,13,19,24,29]
private noncomputable def box242 : List (Fin 30) := [2,5,8,13,20,25,29]
private noncomputable def box243 : List (Fin 30) := [2,4,8,13,23,25,29]
private noncomputable def box244 : List (Fin 30) := [2,5,8,14,22,23,29]
private noncomputable def box245 : List (Fin 30) := [3,8,10,12,19,23,26]
private noncomputable def box246 : List (Fin 30) := [3,7,11,14,17,22,25]
private noncomputable def box247 : List (Fin 30) := [3,7,12,14,17,20,26]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(6900,box230),(11040,box231),(7620,box232),(35610,box82),(31680,box14),(33210,box15),(300,box233),(18990,box234),(8190,box235),(3810,box236),(2490,box237),(12960,box238),(13710,box239),(3270,box240),(14070,box13),(21210,box241),(9390,box242),(7110,box243),(4920,box244),(3180,box245),(4470,box246),(6450,box247),(8520,box54)] [] 62790
private theorem checked39 : leaf39.checkCount tally 6 475020 mask37 pos37 neg16 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg16 := SignCertificate.splitExcludes box208 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg16 := SignCertificate.splitExcludes box193 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg16 := SignCertificate.splitExcludes box182 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg16 := SignCertificate.splitExcludes box163 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg16 := SignCertificate.splitExcludes box153 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg16 := SignCertificate.splitExcludes box138 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg16 := SignCertificate.splitExcludes box130 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg16 := SignCertificate.splitExcludes box120 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg16 := SignCertificate.splitExcludes box104 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg16 := SignCertificate.splitExcludes box96 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.splitExcludes box83 (by decide) ok19 ok18
private noncomputable def box248 : List (Fin 30) := [2,4,6,8,14,28,29]
private noncomputable def pos40 := box248 :: pos16
private noncomputable def neg40 := box248 :: neg9
private noncomputable def mask40 := fullMask 1 box248 ||| mask16
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box248 ||| a) eq16
private noncomputable def box249 : List (Fin 30) := [2,8,9,18,20,25,27]
private noncomputable def box250 : List (Fin 30) := [2,8,10,17,22,24,26]
private noncomputable def box251 : List (Fin 30) := [3,8,11,15,19,22,27]
private noncomputable def box252 : List (Fin 30) := [6,9,12,15,18,20,25]
private noncomputable def box253 : List (Fin 30) := [5,10,13,17,19,20,24]
private noncomputable def box254 : List (Fin 30) := [3,9,13,17,20,23,24]
private noncomputable def box255 : List (Fin 30) := [3,11,14,18,19,22,24]
private noncomputable def box256 : List (Fin 30) := [3,10,12,18,20,21,25]
private noncomputable def box257 : List (Fin 30) := [3,10,13,16,20,21,25]
private noncomputable def box258 : List (Fin 30) := [3,10,13,17,19,21,25]
private noncomputable def box259 : List (Fin 30) := [3,7,12,13,18,22,29]
private noncomputable def box260 : List (Fin 30) := [6,10,11,13,19,22,25]
private noncomputable def box261 : List (Fin 30) := [3,7,12,15,19,22,27]
private noncomputable def box262 : List (Fin 30) := [5,7,11,16,19,22,25]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(120,box249),(60,box250),(810,box251),(1680,box54),(1740,box13),(1830,box14),(3390,box248),(150,box252),(120,box253),(660,box254),(1890,box15),(180,box255),(630,box256),(60,box257),(120,box258),(180,box259),(690,box260),(930,box261),(60,box262)] [] 3570
private theorem checked41 : leaf41.checkCount tally 6 475020 mask16 pos16 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos16 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq16 checked41
private noncomputable def box263 : List (Fin 30) := [1,7,11,13,17,21,22]
private noncomputable def pos42 := box263 :: pos40
private noncomputable def neg42 := box263 :: neg9
private noncomputable def mask42 := fullMask 1 box263 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box263 ||| a) eq40
private noncomputable def box264 : List (Fin 30) := [2,7,12,15,18,24,28]
private noncomputable def box265 : List (Fin 30) := [4,7,8,13,18,25,29]
private noncomputable def box266 : List (Fin 30) := [2,4,10,16,19,28,29]
private noncomputable def box267 : List (Fin 30) := [3,5,9,14,18,27,29]
private noncomputable def box268 : List (Fin 30) := [2,5,9,15,23,26,28]
private noncomputable def box269 : List (Fin 30) := [2,5,10,14,22,24,29]
private noncomputable def box270 : List (Fin 30) := [2,6,10,15,20,25,28]
private noncomputable def box271 : List (Fin 30) := [3,5,10,15,20,25,28]
private noncomputable def box272 : List (Fin 30) := [4,6,10,14,19,24,27]
private noncomputable def box273 : List (Fin 30) := [3,6,9,15,19,25,28]
private noncomputable def box274 : List (Fin 30) := [3,7,8,15,19,27,28]
private noncomputable def box275 : List (Fin 30) := [4,6,8,14,19,27,28]
private noncomputable def box276 : List (Fin 30) := [2,5,8,14,23,26,29]
private noncomputable def box277 : List (Fin 30) := [4,5,8,14,19,26,29]
private noncomputable def box278 : List (Fin 30) := [2,6,8,15,20,26,29]
private noncomputable def box279 : List (Fin 30) := [4,5,8,15,18,27,29]
private noncomputable def box280 : List (Fin 30) := [2,5,9,12,25,27,29]
private noncomputable def box281 : List (Fin 30) := [3,7,10,12,19,24,29]
private noncomputable def box282 : List (Fin 30) := [2,5,10,17,19,24,29]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(60,box264),(4620,box14),(30,box265),(8190,box263),(330,box266),(1980,box267),(90,box268),(420,box269),(1380,box270),(660,box271),(2310,box15),(1050,box272),(3990,box273),(180,box274),(240,box275),(1590,box276),(360,box277),(270,box278),(300,box279),(870,box280),(120,box281),(660,box282)] [] 6930
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box283 : List (Fin 30) := [3,6,8,10,13,22,29]
private noncomputable def pos44 := box283 :: pos42
private noncomputable def neg44 := box283 :: neg9
private noncomputable def mask44 := fullMask 1 box283 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box283 ||| a) eq42
private noncomputable def box284 : List (Fin 30) := [2,7,11,15,18,25,28]
private noncomputable def box285 : List (Fin 30) := [2,5,9,17,21,25,28]
private noncomputable def box286 : List (Fin 30) := [4,5,9,15,19,25,28]
private noncomputable def box287 : List (Fin 30) := [2,7,12,14,19,24,28]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(30,box284),(210,box14),(150,box15),(210,box283),(120,box54),(30,box285),(60,box286),(60,box13),(30,box287)] [] 210
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box288 : List (Fin 30) := [2,8,10,12,14,18,27]
private noncomputable def pos46 := box288 :: pos44
private noncomputable def neg46 := box288 :: neg9
private noncomputable def mask46 := fullMask 1 box288 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box288 ||| a) eq44
private noncomputable def box289 : List (Fin 30) := [2,7,9,16,19,25,28]
private noncomputable def box290 : List (Fin 30) := [2,7,9,15,21,24,28]
private noncomputable def box291 : List (Fin 30) := [3,5,6,16,22,28,29]
private noncomputable def box292 : List (Fin 30) := [4,7,9,13,18,22,29]
private noncomputable def box293 : List (Fin 30) := [3,6,9,15,20,22,29]
private noncomputable def box294 : List (Fin 30) := [4,6,9,14,19,22,29]
private noncomputable def box295 : List (Fin 30) := [1,6,9,14,22,26,29]
private noncomputable def box296 : List (Fin 30) := [3,6,7,17,22,25,28]
private noncomputable def box297 : List (Fin 30) := [3,6,7,15,19,28,29]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(30,box289),(90,box290),(60,box291),(330,box13),(90,box15),(30,box54),(330,box14),(420,box288),(60,box292),(90,box293),(60,box294),(60,box295),(60,box296),(90,box297)] [] 420
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box298 : List (Fin 30) := [2,7,9,12,15,21,27]
private noncomputable def pos48 := box298 :: pos46
private noncomputable def neg48 := box298 :: neg9
private noncomputable def mask48 := fullMask 1 box298 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box298 ||| a) eq46
private noncomputable def box299 : List (Fin 30) := [3,6,8,14,19,25,29]
private noncomputable def box300 : List (Fin 30) := [4,5,10,14,20,22,29]
private noncomputable def box301 : List (Fin 30) := [5,6,9,14,19,21,29]
private noncomputable def box302 : List (Fin 30) := [3,5,11,18,19,22,28]
private noncomputable def box303 : List (Fin 30) := [3,6,11,13,18,23,29]
private noncomputable def box304 : List (Fin 30) := [3,5,12,14,17,24,29]
private noncomputable def box305 : List (Fin 30) := [3,6,10,14,17,26,28]
private noncomputable def box306 : List (Fin 30) := [1,6,12,18,19,25,28]
private noncomputable def box307 : List (Fin 30) := [1,6,13,14,18,28,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(390,box14),(450,box298),(210,box299),(180,box13),(210,box15),(30,box300),(90,box301),(90,box302),(30,box303),(30,box304),(30,box305),(30,box306),(30,box307)] [] 420
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box308 : List (Fin 30) := [3,6,8,13,18,22,25]
private noncomputable def pos50 := box308 :: pos48
private noncomputable def neg50 := box308 :: neg9
private noncomputable def mask50 := fullMask 1 box308 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box308 ||| a) eq48
private noncomputable def box309 : List (Fin 30) := [2,5,9,13,23,27,28]
private noncomputable def box310 : List (Fin 30) := [2,5,10,15,20,23,29]
private noncomputable def box311 : List (Fin 30) := [1,5,11,12,23,28,29]
private noncomputable def box312 : List (Fin 30) := [4,5,11,14,19,23,28]
private noncomputable def box313 : List (Fin 30) := [4,5,12,14,18,23,28]
private noncomputable def box314 : List (Fin 30) := [4,5,11,12,19,24,29]
private noncomputable def box315 : List (Fin 30) := [2,5,10,13,19,26,29]
private noncomputable def box316 : List (Fin 30) := [2,5,7,13,24,27,29]
private noncomputable def box317 : List (Fin 30) := [2,4,7,14,24,28,29]
private noncomputable def box318 : List (Fin 30) := [2,5,10,14,20,27,28]
private noncomputable def box319 : List (Fin 30) := [5,7,9,13,18,21,29]
private noncomputable def box320 : List (Fin 30) := [2,7,10,11,21,26,29]
private noncomputable def box321 : List (Fin 30) := [2,6,10,14,20,23,29]
private noncomputable def box322 : List (Fin 30) := [2,7,11,14,19,22,29]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(1080,box54),(570,box15),(810,box14),(1260,box308),(60,box309),(240,box310),(60,box311),(120,box312),(30,box313),(90,box314),(180,box315),(150,box316),(210,box317),(210,box318),(120,box319),(30,box320),(30,box321),(150,box322)] [] 1260
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box323 : List (Fin 30) := [5,7,10,12,14,19,25]
private noncomputable def pos52 := box323 :: pos50
private noncomputable def neg52 := box323 :: neg9
private noncomputable def mask52 := fullMask 1 box323 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box323 ||| a) eq50
private noncomputable def box324 : List (Fin 30) := [2,3,8,15,22,28,29]
private noncomputable def box325 : List (Fin 30) := [1,3,8,18,23,26,29]
private noncomputable def box326 : List (Fin 30) := [2,6,8,18,22,23,28]
private noncomputable def box327 : List (Fin 30) := [3,6,9,15,18,23,29]
private noncomputable def box328 : List (Fin 30) := [3,6,12,16,18,21,28]
private noncomputable def box329 : List (Fin 30) := [1,3,9,17,21,27,29]
private noncomputable def box330 : List (Fin 30) := [2,6,10,13,21,23,29]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(120,box54),(60,box324),(210,box323),(30,box325),(210,box14),(120,box326),(30,box327),(30,box328),(60,box329),(30,box330)] [] 210
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box331 : List (Fin 30) := [1,5,6,11,17,27,29]
private noncomputable def pos54 := box331 :: pos52
private noncomputable def neg54 := box331 :: neg9
private noncomputable def mask54 : Nat := unionDigits% 30 1 1 mask16 [2,4,6,8,14,28,29] [1,7,11,13,17,21,22] [3,6,8,10,13,22,29] [2,8,10,12,14,18,27] [2,7,9,12,15,21,27] [3,6,8,13,18,22,25] [5,7,10,12,14,19,25] [1,5,6,11,17,27,29]
private theorem cached54 : fullMask 1 box331 ||| mask52 = mask54 := by decide +kernel
private theorem eq54 : fullUnion 1 pos54 = mask54 := (congrArg (fun a => fullMask 1 box331 ||| a) eq52).trans cached54
private noncomputable def box332 : List (Fin 30) := [4,8,12,14,18,21,25]
private noncomputable def box333 : List (Fin 30) := [2,6,8,17,19,24,28]
private noncomputable def box334 : List (Fin 30) := [2,5,9,13,21,25,28]
private noncomputable def box335 : List (Fin 30) := [2,6,9,14,19,23,29]
private noncomputable def box336 : List (Fin 30) := [2,3,8,18,20,25,29]
private noncomputable def box337 : List (Fin 30) := [3,7,12,18,19,22,24]
private noncomputable def box338 : List (Fin 30) := [3,8,11,16,18,22,25]
private noncomputable def box339 : List (Fin 30) := [4,7,10,15,19,23,25]
private noncomputable def box340 : List (Fin 30) := [3,8,13,15,19,22,24]
private noncomputable def box341 : List (Fin 30) := [3,8,12,14,20,22,25]
private noncomputable def box342 : List (Fin 30) := [3,7,10,14,20,23,26]
private noncomputable def box343 : List (Fin 30) := [3,7,10,13,20,22,28]
private noncomputable def box344 : List (Fin 30) := [2,5,10,14,19,25,28]
private noncomputable def box345 : List (Fin 30) := [2,4,8,14,22,26,28]
private noncomputable def box346 : List (Fin 30) := [3,4,8,14,22,25,28]
private noncomputable def box347 : List (Fin 30) := [2,7,10,15,18,23,28]
private noncomputable def box348 : List (Fin 30) := [4,7,10,16,19,22,25]
private noncomputable def box349 : List (Fin 30) := [2,7,13,16,20,22,25]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(150,box13),(1830,box54),(1740,box15),(1350,box332),(150,box333),(1080,box334),(1500,box335),(2760,box331),(150,box336),(2340,box14),(180,box337),(60,box338),(30,box339),(1740,box340),(300,box341),(180,box342),(1200,box343),(420,box344),(60,box345),(600,box346),(810,box347),(30,box348),(240,box349)] [] 4410
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box350 : List (Fin 30) := [4,8,9,13,15,17,29]
private noncomputable def pos56 := box350 :: pos54
private noncomputable def neg56 := box350 :: neg9
private noncomputable def mask56 := fullMask 1 box350 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box350 ||| a) eq54
private noncomputable def box351 : List (Fin 30) := [2,7,9,14,19,23,28]
private noncomputable def box352 : List (Fin 30) := [2,7,12,16,19,22,25]
private noncomputable def box353 : List (Fin 30) := [1,5,8,15,22,25,28]
private noncomputable def box354 : List (Fin 30) := [2,6,8,12,22,25,28]
private noncomputable def box355 : List (Fin 30) := [3,5,10,13,19,22,29]
private noncomputable def box356 : List (Fin 30) := [3,6,11,14,19,22,27]
private noncomputable def box357 : List (Fin 30) := [1,5,8,14,21,25,29]
private noncomputable def box358 : List (Fin 30) := [2,5,7,13,21,25,29]
private noncomputable def box359 : List (Fin 30) := [3,5,8,17,20,22,28]
private noncomputable def box360 : List (Fin 30) := [2,3,9,18,20,25,28]
private noncomputable def box361 : List (Fin 30) := [2,6,12,13,18,24,28]
private noncomputable def box362 : List (Fin 30) := [3,8,12,14,19,20,26]
private noncomputable def box363 : List (Fin 30) := [2,7,12,13,18,24,27]
private noncomputable def box364 : List (Fin 30) := [2,5,12,14,20,22,28]
private noncomputable def box365 : List (Fin 30) := [2,6,10,14,18,24,28]
private noncomputable def box366 : List (Fin 30) := [3,7,12,15,18,22,25]
private noncomputable def box367 : List (Fin 30) := [2,6,10,13,20,23,28]
private noncomputable def box368 : List (Fin 30) := [3,5,10,12,19,25,28]
private noncomputable def box369 : List (Fin 30) := [1,6,8,19,21,24,27]
private noncomputable def box370 : List (Fin 30) := [2,4,8,18,21,23,28]
private noncomputable def box371 : List (Fin 30) := [2,5,9,17,20,23,27]
private noncomputable def box372 : List (Fin 30) := [2,5,10,17,19,23,27]
private noncomputable def box373 : List (Fin 30) := [3,6,9,12,19,23,29]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(5970,box13),(73560,box14),(39120,box350),(42930,box54),(51570,box15),(18330,box351),(3990,box352),(11310,box353),(4290,box354),(16260,box355),(43200,box356),(36930,box357),(15600,box358),(9510,box359),(5760,box360),(14850,box361),(270,box362),(3870,box363),(4800,box364),(13230,box365),(23400,box366),(21090,box367),(9510,box368),(11250,box369),(4080,box370),(1770,box371),(5100,box372),(8850,box373)] [] 116760
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box374 : List (Fin 30) := [2,4,11,17,19,23,26]
private noncomputable def box375 : List (Fin 30) := [3,4,7,13,19,26,29]
private noncomputable def box376 : List (Fin 30) := [3,7,10,12,16,24,28]
private noncomputable def box377 : List (Fin 30) := [6,8,11,12,15,22,27]
private noncomputable def box378 : List (Fin 30) := [6,8,9,13,19,22,25]
private noncomputable def box379 : List (Fin 30) := [1,6,8,15,18,25,29]
private noncomputable def box380 : List (Fin 30) := [1,5,8,13,20,25,29]
private noncomputable def box381 : List (Fin 30) := [1,2,9,16,22,25,29]
private noncomputable def box382 : List (Fin 30) := [1,2,8,16,22,26,29]
private noncomputable def box383 : List (Fin 30) := [3,9,12,15,17,20,24]
private noncomputable def box384 : List (Fin 30) := [4,6,10,13,18,21,28]
private noncomputable def box385 : List (Fin 30) := [1,5,10,14,22,23,28]
private noncomputable def box386 : List (Fin 30) := [4,6,10,14,18,21,27]
private noncomputable def box387 : List (Fin 30) := [2,5,11,14,19,22,28]
private noncomputable def box388 : List (Fin 30) := [3,5,7,14,21,25,27]
private noncomputable def box389 : List (Fin 30) := [1,6,7,19,21,24,27]
private noncomputable def box390 : List (Fin 30) := [2,3,8,17,23,24,27]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(90,box374),(570,box375),(150,box376),(270,box377),(420,box378),(360,box379),(1230,box380),(360,box381),(420,box382),(1410,box383),(750,box54),(720,box384),(240,box385),(450,box386),(1830,box387),(570,box388),(30,box389),(1380,box15),(240,box390),(1110,box14)] [] 2940
private theorem checked58 : leaf58.checkCount tally 6 475020 mask56 pos56 neg9 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq56 checked58
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg9 := SignCertificate.splitExcludes box350 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg9 := SignCertificate.splitExcludes box331 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg9 := SignCertificate.splitExcludes box323 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg9 := SignCertificate.splitExcludes box308 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg9 := SignCertificate.splitExcludes box298 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg9 := SignCertificate.splitExcludes box288 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg9 := SignCertificate.splitExcludes box283 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg9 := SignCertificate.splitExcludes box263 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos16 neg9 := SignCertificate.splitExcludes box248 (by decide) ok42 ok41
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg9 := SignCertificate.splitExcludes box82 (by decide) ok40 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg9 := SignCertificate.splitExcludes box70 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg9 := SignCertificate.splitExcludes box62 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.splitExcludes box55 (by decide) ok12 ok11
private noncomputable def box391 : List (Fin 30) := [0,2,8,18,21,25,27]
private noncomputable def pos59 := box391 :: pos9
private noncomputable def neg59 := box391 :: neg0
private noncomputable def mask59 := fullMask 1 box391 ||| mask9
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box391 ||| a) eq9
private noncomputable def box392 : List (Fin 30) := [4,7,10,12,15,19,24]
private noncomputable def pos60 := box392 :: pos9
private noncomputable def neg60 := box392 :: neg59
private noncomputable def mask60 := fullMask 1 box392 ||| mask9
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box392 ||| a) eq9
private noncomputable def box393 : List (Fin 30) := [3,8,14,15,17,23,27]
private noncomputable def box394 : List (Fin 30) := [3,5,7,16,22,25,29]
private noncomputable def box395 : List (Fin 30) := [3,6,10,14,16,28,29]
private noncomputable def box396 : List (Fin 30) := [5,6,12,14,17,23,28]
private noncomputable def box397 : List (Fin 30) := [3,6,9,16,20,22,29]
private noncomputable def box398 : List (Fin 30) := [3,9,11,14,17,23,28]
private noncomputable def box399 : List (Fin 30) := [1,6,11,14,20,28,29]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(60,box393),(30,box394),(660,box391),(810,box392),(180,box395),(30,box396),(390,box13),(210,box397),(120,box398),(210,box399)] [] 630
private theorem checked61 : leaf61.checkCount tally 6 475020 mask9 pos9 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos9 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq9 checked61
private noncomputable def box400 : List (Fin 30) := [5,9,12,13,15,19,22]
private noncomputable def pos62 := box400 :: pos60
private noncomputable def neg62 := box400 :: neg59
private noncomputable def mask62 := fullMask 1 box400 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box400 ||| a) eq60
private noncomputable def box401 : List (Fin 30) := [4,6,10,14,17,23,29]
private noncomputable def box402 : List (Fin 30) := [4,6,10,15,17,24,28]
private noncomputable def box403 : List (Fin 30) := [3,6,10,14,17,24,29]
private noncomputable def box404 : List (Fin 30) := [3,7,10,14,17,23,29]
private noncomputable def box405 : List (Fin 30) := [3,6,7,13,20,27,29]
private noncomputable def box406 : List (Fin 30) := [4,6,7,14,22,26,28]
private noncomputable def box407 : List (Fin 30) := [3,6,7,14,24,27,28]
private noncomputable def box408 : List (Fin 30) := [1,6,7,16,24,28,29]
private noncomputable def box409 : List (Fin 30) := [5,7,10,12,17,26,28]
private noncomputable def box410 : List (Fin 30) := [3,6,9,12,22,26,28]
private noncomputable def box411 : List (Fin 30) := [1,6,9,17,23,26,28]
private noncomputable def box412 : List (Fin 30) := [5,6,11,14,16,26,28]
private noncomputable def box413 : List (Fin 30) := [3,6,10,15,19,23,28]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(840,box391),(720,box400),(150,box401),(30,box402),(600,box14),(150,box403),(390,box404),(120,box405),(60,box406),(30,box407),(30,box408),(60,box409),(60,box410),(60,box411),(60,box412),(90,box413),(150,box15)] [] 840
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box414 : List (Fin 30) := [1,7,8,13,18,21,27]
private noncomputable def pos64 := box414 :: pos62
private noncomputable def neg64 := box414 :: neg59
private noncomputable def mask64 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,11,16,20,27] [2,4,8,11,14,20,29] [3,6,8,12,15,19,28] [1,2,6,9,19,24,29] [0,9,12,15,17,21,26] [4,7,10,12,15,19,24] [5,9,12,13,15,19,22] [1,7,8,13,18,21,27]
private theorem cached64 : fullMask 1 box414 ||| mask62 = mask64 := by decide +kernel
private theorem eq64 : fullUnion 1 pos64 = mask64 := (congrArg (fun a => fullMask 1 box414 ||| a) eq62).trans cached64
private noncomputable def box415 : List (Fin 30) := [2,6,12,16,19,21,29]
private noncomputable def box416 : List (Fin 30) := [2,6,12,15,17,26,28]
private noncomputable def box417 : List (Fin 30) := [2,6,12,14,17,24,29]
private noncomputable def box418 : List (Fin 30) := [4,5,13,15,19,25,26]
private noncomputable def box419 : List (Fin 30) := [3,6,10,15,17,25,28]
private noncomputable def box420 : List (Fin 30) := [4,5,9,12,19,25,29]
private noncomputable def box421 : List (Fin 30) := [3,5,12,15,17,23,29]
private noncomputable def box422 : List (Fin 30) := [3,5,11,13,19,23,29]
private noncomputable def box423 : List (Fin 30) := [3,5,10,15,18,23,29]
private noncomputable def box424 : List (Fin 30) := [3,9,12,16,19,22,25]
private noncomputable def box425 : List (Fin 30) := [3,6,10,14,17,23,29]
private noncomputable def box426 : List (Fin 30) := [5,6,12,15,20,23,25]
private noncomputable def box427 : List (Fin 30) := [2,5,10,12,21,25,29]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(30,box415),(30,box416),(90,box417),(120,box391),(30,box418),(1290,box414),(780,box14),(240,box419),(90,box420),(270,box421),(60,box422),(30,box423),(30,box424),(210,box425),(240,box426),(60,box427)] [] 840
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box428 : List (Fin 30) := [1,2,4,13,21,23,29]
private noncomputable def pos66 := box428 :: pos64
private noncomputable def neg66 := box428 :: neg59
private noncomputable def mask66 := fullMask 1 box428 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box428 ||| a) eq64
private noncomputable def box429 : List (Fin 30) := [3,8,12,15,19,22,26]
private noncomputable def box430 : List (Fin 30) := [3,6,12,15,17,25,27]
private noncomputable def box431 : List (Fin 30) := [5,8,12,14,19,22,25]
private noncomputable def box432 : List (Fin 30) := [6,9,10,16,17,20,28]
private noncomputable def box433 : List (Fin 30) := [3,8,9,15,17,24,28]
private noncomputable def box434 : List (Fin 30) := [6,9,11,14,17,22,26]
private noncomputable def box435 : List (Fin 30) := [5,9,11,14,18,20,28]
private noncomputable def box436 : List (Fin 30) := [3,7,11,15,19,22,27]
private noncomputable def box437 : List (Fin 30) := [6,8,10,15,18,20,28]
private noncomputable def box438 : List (Fin 30) := [3,7,9,12,19,26,28]
private noncomputable def box439 : List (Fin 30) := [3,7,9,14,18,24,28]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(120,box15),(210,box428),(30,box429),(60,box430),(90,box431),(30,box432),(30,box433),(60,box434),(90,box14),(30,box435),(30,box436),(60,box437),(30,box438),(30,box439)] [] 210
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box440 : List (Fin 30) := [1,5,7,12,17,23,29]
private noncomputable def pos68 := box440 :: pos66
private noncomputable def neg68 := box440 :: neg59
private noncomputable def mask68 := fullMask 1 box440 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box440 ||| a) eq66
private noncomputable def box441 : List (Fin 30) := [3,7,11,14,20,22,27]
private noncomputable def box442 : List (Fin 30) := [4,8,13,15,18,22,25]
private noncomputable def box443 : List (Fin 30) := [4,8,10,15,19,22,26]
private noncomputable def box444 : List (Fin 30) := [3,6,13,15,20,22,26]
private noncomputable def box445 : List (Fin 30) := [2,10,14,15,19,22,26]
private noncomputable def box446 : List (Fin 30) := [2,9,12,15,19,21,28]
private noncomputable def box447 : List (Fin 30) := [3,9,12,15,18,21,27]
private noncomputable def box448 : List (Fin 30) := [3,8,11,14,19,21,28]
private noncomputable def box449 : List (Fin 30) := [3,8,10,15,19,21,28]
private noncomputable def box450 : List (Fin 30) := [6,8,10,14,21,22,25]
private noncomputable def box451 : List (Fin 30) := [5,9,12,14,16,22,27]
private noncomputable def box452 : List (Fin 30) := [3,8,10,14,16,25,28]
private noncomputable def box453 : List (Fin 30) := [6,9,10,14,18,20,28]
private noncomputable def box454 : List (Fin 30) := [2,6,10,15,19,24,28]
private noncomputable def box455 : List (Fin 30) := [3,6,11,13,19,25,27]
private noncomputable def box456 : List (Fin 30) := [3,6,10,13,19,24,28]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(330,box391),(60,box441),(390,box14),(630,box440),(150,box442),(90,box443),(90,box444),(60,box445),(30,box446),(60,box447),(150,box448),(30,box449),(30,box450),(150,box451),(90,box452),(90,box453),(120,box454),(30,box455),(120,box456)] [] 630
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box457 : List (Fin 30) := [4,5,11,12,15,22,26]
private noncomputable def pos70 := box457 :: pos68
private noncomputable def neg70 := box457 :: neg59
private noncomputable def mask70 := fullMask 1 box457 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box457 ||| a) eq68
private noncomputable def box458 : List (Fin 30) := [6,8,12,14,19,21,25]
private noncomputable def box459 : List (Fin 30) := [6,8,13,14,19,22,24]
private noncomputable def box460 : List (Fin 30) := [3,7,10,13,17,24,28]
private noncomputable def box461 : List (Fin 30) := [3,9,12,14,17,20,29]
private noncomputable def box462 : List (Fin 30) := [4,6,9,14,17,24,28]
private noncomputable def box463 : List (Fin 30) := [2,6,10,14,19,23,29]
private noncomputable def box464 : List (Fin 30) := [3,6,8,15,19,24,28]
private noncomputable def box465 : List (Fin 30) := [1,6,14,15,20,24,28]
private noncomputable def box466 : List (Fin 30) := [2,6,9,13,20,24,29]
private noncomputable def box467 : List (Fin 30) := [5,6,7,14,19,24,29]
private noncomputable def box468 : List (Fin 30) := [3,6,9,14,19,22,29]
private noncomputable def box469 : List (Fin 30) := [3,5,8,14,20,24,29]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(630,box391),(30,box458),(30,box459),(690,box457),(120,box460),(450,box461),(690,box15),(90,box462),(30,box463),(180,box13),(120,box464),(30,box465),(180,box466),(150,box14),(30,box467),(120,box468),(30,box469)] [] 840
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box470 : List (Fin 30) := [3,8,9,10,13,22,29]
private noncomputable def pos72 := box470 :: pos70
private noncomputable def neg72 := box470 :: neg59
private noncomputable def mask72 := fullMask 1 box470 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box470 ||| a) eq70
private noncomputable def box471 : List (Fin 30) := [1,5,11,15,23,24,28]
private noncomputable def box472 : List (Fin 30) := [4,6,12,15,17,21,28]
private noncomputable def box473 : List (Fin 30) := [3,7,11,15,19,20,28]
private noncomputable def box474 : List (Fin 30) := [1,7,12,14,19,25,28]
private noncomputable def box475 : List (Fin 30) := [2,5,12,14,19,24,28]
private noncomputable def box476 : List (Fin 30) := [3,6,13,15,19,23,25]
private noncomputable def box477 : List (Fin 30) := [2,6,11,15,19,22,28]
private noncomputable def box478 : List (Fin 30) := [2,7,11,15,17,23,28]
private noncomputable def box479 : List (Fin 30) := [5,7,11,15,18,21,26]
private noncomputable def box480 : List (Fin 30) := [1,7,12,15,19,26,27]
private noncomputable def box481 : List (Fin 30) := [2,5,11,15,19,25,27]
private noncomputable def box482 : List (Fin 30) := [5,6,12,15,17,23,26]
private noncomputable def box483 : List (Fin 30) := [5,7,9,15,17,20,29]
private noncomputable def box484 : List (Fin 30) := [4,5,7,15,18,25,29]
private noncomputable def box485 : List (Fin 30) := [5,6,12,14,17,21,28]
private noncomputable def box486 : List (Fin 30) := [5,7,12,14,17,21,27]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(90,box471),(3060,box391),(240,box472),(6000,box14),(4980,box470),(720,box473),(3030,box15),(810,box474),(840,box335),(1050,box13),(1050,box475),(1230,box476),(2160,box477),(150,box478),(150,box479),(240,box480),(90,box481),(750,box482),(420,box483),(900,box484),(1920,box485),(720,box486)] [] 7140
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box487 : List (Fin 30) := [3,6,11,15,17,20,25]
private noncomputable def pos74 := box487 :: pos72
private noncomputable def neg74 := box487 :: neg59
private noncomputable def mask74 := fullMask 1 box487 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box487 ||| a) eq72
private noncomputable def box488 : List (Fin 30) := [2,6,9,14,19,24,28]
private noncomputable def box489 : List (Fin 30) := [2,8,11,14,18,22,28]
private noncomputable def box490 : List (Fin 30) := [2,8,11,13,19,22,28]
private noncomputable def box491 : List (Fin 30) := [4,7,8,13,19,23,28]
private noncomputable def box492 : List (Fin 30) := [2,4,8,13,22,26,28]
private noncomputable def box493 : List (Fin 30) := [1,5,12,14,22,23,29]
private noncomputable def box494 : List (Fin 30) := [4,7,9,13,17,22,29]
private noncomputable def box495 : List (Fin 30) := [3,6,9,13,19,23,28]
private noncomputable def box496 : List (Fin 30) := [3,7,12,14,17,21,28]
private noncomputable def box497 : List (Fin 30) := [1,5,10,14,21,24,29]
private noncomputable def box498 : List (Fin 30) := [1,5,9,12,22,26,29]
private noncomputable def box499 : List (Fin 30) := [2,7,9,13,19,23,29]
private noncomputable def box500 : List (Fin 30) := [1,8,11,14,19,23,29]
private noncomputable def box501 : List (Fin 30) := [1,8,13,15,19,22,28]
private noncomputable def box502 : List (Fin 30) := [4,8,12,14,15,23,28]
private noncomputable def box503 : List (Fin 30) := [2,5,9,13,19,26,28]
private noncomputable def box504 : List (Fin 30) := [4,5,12,14,18,22,28]
private noncomputable def box505 : List (Fin 30) := [4,5,8,14,19,24,28]
private noncomputable def box506 : List (Fin 30) := [4,8,9,13,19,22,27]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(180,box391),(420,box14),(630,box15),(930,box487),(90,box488),(180,box489),(30,box490),(60,box491),(150,box492),(30,box493),(30,box494),(30,box495),(90,box496),(480,box497),(240,box498),(240,box499),(30,box500),(90,box501),(30,box502),(180,box503),(60,box504),(60,box505),(240,box506)] [] 1050
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box507 : List (Fin 30) := [1,5,14,17,19,21,28]
private noncomputable def box508 : List (Fin 30) := [1,8,9,13,19,25,28]
private noncomputable def box509 : List (Fin 30) := [5,7,10,13,19,22,25]
private noncomputable def box510 : List (Fin 30) := [2,4,12,15,17,23,29]
private noncomputable def box511 : List (Fin 30) := [2,5,9,12,17,26,29]
private noncomputable def box512 : List (Fin 30) := [3,6,12,14,17,22,28]
private noncomputable def box513 : List (Fin 30) := [4,8,10,14,15,21,29]
private noncomputable def box514 : List (Fin 30) := [5,8,11,12,15,21,29]
private noncomputable def box515 : List (Fin 30) := [6,9,10,13,14,21,29]
private noncomputable def box516 : List (Fin 30) := [6,9,12,13,14,21,28]
private noncomputable def box517 : List (Fin 30) := [5,8,12,14,15,20,28]
private noncomputable def box518 : List (Fin 30) := [3,6,8,13,18,24,28]
private noncomputable def box519 : List (Fin 30) := [2,4,9,13,19,24,29]
private noncomputable def box520 : List (Fin 30) := [3,4,9,13,18,24,29]
private noncomputable def box521 : List (Fin 30) := [2,5,9,15,18,24,28]
private noncomputable def box522 : List (Fin 30) := [3,5,10,15,17,22,29]
private noncomputable def box523 : List (Fin 30) := [1,6,10,14,20,22,29]
private noncomputable def box524 : List (Fin 30) := [2,8,9,15,17,23,28]
private noncomputable def box525 : List (Fin 30) := [3,7,9,13,17,22,29]
private noncomputable def box526 : List (Fin 30) := [3,6,9,15,17,23,28]
private noncomputable def box527 : List (Fin 30) := [3,5,12,14,19,23,26]
private noncomputable def box528 : List (Fin 30) := [2,7,11,15,18,23,26]
private noncomputable def box529 : List (Fin 30) := [1,7,11,15,19,23,27]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(210,box507),(90,box508),(870,box509),(60,box510),(660,box15),(1860,box14),(1380,box391),(150,box511),(810,box512),(30,box513),(420,box514),(450,box515),(30,box516),(300,box517),(180,box518),(540,box519),(30,box520),(90,box521),(150,box522),(360,box523),(120,box524),(330,box525),(690,box526),(330,box527),(180,box528),(480,box529)] [] 2520
private theorem checked76 : leaf76.checkCount tally 6 475020 mask74 pos74 neg59 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq74 checked76
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg59 := SignCertificate.splitExcludes box487 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg59 := SignCertificate.splitExcludes box470 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg59 := SignCertificate.splitExcludes box457 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg59 := SignCertificate.splitExcludes box440 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg59 := SignCertificate.splitExcludes box428 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg59 := SignCertificate.splitExcludes box414 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg59 := SignCertificate.splitExcludes box400 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos9 neg59 := SignCertificate.splitExcludes box392 (by decide) ok62 ok61
private noncomputable def box530 : List (Fin 30) := [3,5,6,9,19,22,25]
private noncomputable def pos77 := box530 :: pos59
private noncomputable def neg77 := box530 :: neg0
private noncomputable def mask77 := fullMask 1 box530 ||| mask59
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box530 ||| a) eq59
private noncomputable def box531 : List (Fin 30) := [2,8,11,14,17,27,28]
private noncomputable def box532 : List (Fin 30) := [2,10,12,15,18,21,29]
private noncomputable def box533 : List (Fin 30) := [8,10,13,14,15,21,28]
private noncomputable def box534 : List (Fin 30) := [6,10,12,13,15,21,29]
private noncomputable def box535 : List (Fin 30) := [2,8,12,14,17,23,29]
private noncomputable def box536 : List (Fin 30) := [1,8,13,14,18,26,29]
private noncomputable def box537 : List (Fin 30) := [2,7,13,15,18,23,28]
private noncomputable def box538 : List (Fin 30) := [1,7,13,15,20,26,28]
private noncomputable def box539 : List (Fin 30) := [1,7,11,15,21,26,28]
private noncomputable def box540 : List (Fin 30) := [2,10,13,15,20,21,28]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(90,box15),(210,box530),(210,box14),(30,box531),(30,box532),(30,box533),(30,box534),(90,box535),(60,box536),(30,box537),(30,box538),(30,box539),(30,box540)] [] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask59 pos59 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos59 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq59 checked78
private noncomputable def box541 : List (Fin 30) := [2,8,12,13,15,19,22]
private noncomputable def pos79 := box541 :: pos77
private noncomputable def neg79 := box541 :: neg0
private noncomputable def mask79 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,11,16,20,27] [2,4,8,11,14,20,29] [3,6,8,12,15,19,28] [1,2,6,9,19,24,29] [0,9,12,15,17,21,26] [0,2,8,18,21,25,27] [3,5,6,9,19,22,25] [2,8,12,13,15,19,22]
private theorem cached79 : fullMask 1 box541 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box541 ||| a) eq77).trans cached79
private noncomputable def box542 : List (Fin 30) := [3,6,7,12,24,27,29]
private noncomputable def box543 : List (Fin 30) := [6,7,10,14,18,21,28]
private noncomputable def box544 : List (Fin 30) := [4,6,9,10,21,28,29]
private noncomputable def box545 : List (Fin 30) := [1,6,9,15,21,27,29]
private noncomputable def box546 : List (Fin 30) := [3,6,9,16,18,25,28]
private noncomputable def box547 : List (Fin 30) := [5,6,8,14,18,27,28]
private noncomputable def box548 : List (Fin 30) := [2,5,10,14,21,24,29]
private noncomputable def box549 : List (Fin 30) := [3,6,10,12,22,25,28]
private noncomputable def box550 : List (Fin 30) := [3,6,9,14,19,26,28]
private noncomputable def box551 : List (Fin 30) := [3,5,9,14,21,26,28]
private noncomputable def box552 : List (Fin 30) := [4,6,10,13,17,23,29]
private noncomputable def box553 : List (Fin 30) := [5,6,9,14,16,25,29]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(210,box542),(1020,box541),(1050,box14),(210,box13),(810,box15),(30,box543),(120,box544),(240,box545),(150,box546),(60,box547),(30,box548),(360,box152),(30,box549),(30,box550),(270,box551),(30,box552),(60,box553)] [(210,box54)] 1050
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box554 : List (Fin 30) := [2,5,8,12,15,22,29]
private noncomputable def pos81 := box554 :: pos79
private noncomputable def neg81 := box554 :: neg0
private noncomputable def mask81 := fullMask 1 box554 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box554 ||| a) eq79
private noncomputable def box555 : List (Fin 30) := [2,7,11,13,19,26,28]
private noncomputable def box556 : List (Fin 30) := [3,6,13,16,19,21,28]
private noncomputable def box557 : List (Fin 30) := [3,6,9,14,20,24,28]
private noncomputable def box558 : List (Fin 30) := [3,7,9,13,19,25,28]
private noncomputable def box559 : List (Fin 30) := [4,6,9,14,19,25,27]
private noncomputable def box560 : List (Fin 30) := [6,9,12,14,19,21,25]
private noncomputable def box561 : List (Fin 30) := [3,8,12,14,19,21,28]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(30,box555),(180,box14),(210,box554),(180,box15),(30,box556),(60,box13),(60,box557),(30,box558),(30,box559),(30,box560),(60,box561)] [] 210
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box562 : List (Fin 30) := [2,6,8,13,19,21,24]
private noncomputable def pos83 := box562 :: pos81
private noncomputable def neg83 := box562 :: neg0
private noncomputable def mask83 := fullMask 1 box562 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box562 ||| a) eq81
private noncomputable def box563 : List (Fin 30) := [5,9,12,14,15,22,28]
private noncomputable def box564 : List (Fin 30) := [3,5,11,15,18,23,29]
private noncomputable def box565 : List (Fin 30) := [1,4,12,14,22,27,29]
private noncomputable def box566 : List (Fin 30) := [1,5,9,15,22,26,29]
private noncomputable def box567 : List (Fin 30) := [3,7,10,12,18,26,28]
private noncomputable def box568 : List (Fin 30) := [3,5,10,14,17,26,29]
private noncomputable def box569 : List (Fin 30) := [3,9,10,14,17,23,28]
private noncomputable def box570 : List (Fin 30) := [1,9,11,14,17,28,29]
private noncomputable def box571 : List (Fin 30) := [3,7,12,15,17,22,28]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(180,box14),(240,box562),(120,box15),(60,box563),(60,box564),(30,box565),(60,box566),(30,box567),(30,box568),(30,box569),(30,box570),(30,box571)] [] 210
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box572 : List (Fin 30) := [2,3,6,10,14,27,29]
private noncomputable def pos85 := box572 :: pos83
private noncomputable def neg85 := box572 :: neg0
private noncomputable def mask85 := fullMask 1 box572 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box572 ||| a) eq83
private noncomputable def box573 : List (Fin 30) := [8,9,12,15,17,18,28]
private noncomputable def box574 : List (Fin 30) := [6,9,11,15,19,21,24]
private noncomputable def box575 : List (Fin 30) := [5,9,12,15,18,22,24]
private noncomputable def box576 : List (Fin 30) := [5,7,9,16,19,22,26]
private noncomputable def box577 : List (Fin 30) := [1,8,15,18,21,22,27]
private noncomputable def box578 : List (Fin 30) := [1,8,12,19,20,22,28]
private noncomputable def box579 : List (Fin 30) := [4,7,9,15,18,22,28]
private noncomputable def box580 : List (Fin 30) := [6,8,9,15,17,21,28]
private noncomputable def box581 : List (Fin 30) := [7,8,13,15,18,19,26]
private noncomputable def box582 : List (Fin 30) := [4,8,12,14,19,22,25]
private noncomputable def box583 : List (Fin 30) := [6,8,12,16,18,20,25]
private noncomputable def box584 : List (Fin 30) := [5,9,12,13,19,22,25]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(30,box573),(840,box572),(300,box15),(540,box13),(600,box14),(180,box574),(120,box575),(90,box576),(30,box577),(210,box578),(180,box579),(90,box580),(150,box581),(60,box582),(30,box583),(150,box584)] [] 840
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box585 : List (Fin 30) := [1,4,6,15,19,24,26]
private noncomputable def pos87 := box585 :: pos85
private noncomputable def neg87 := box585 :: neg0
private noncomputable def mask87 := fullMask 1 box585 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box585 ||| a) eq85
private noncomputable def box586 : List (Fin 30) := [2,10,12,13,20,22,28]
private noncomputable def box587 : List (Fin 30) := [3,8,10,12,19,22,29]
private noncomputable def box588 : List (Fin 30) := [3,8,11,13,18,22,28]
private noncomputable def box589 : List (Fin 30) := [2,8,11,14,17,23,29]
private noncomputable def box590 : List (Fin 30) := [3,9,12,14,17,21,28]
private noncomputable def box591 : List (Fin 30) := [3,8,11,14,17,23,27]
private noncomputable def box592 : List (Fin 30) := [7,8,9,14,18,20,28]
private noncomputable def box593 : List (Fin 30) := [5,8,9,14,17,20,29]
private noncomputable def box594 : List (Fin 30) := [8,9,11,13,18,21,25]
private noncomputable def box595 : List (Fin 30) := [2,5,9,13,21,25,29]
private noncomputable def box596 : List (Fin 30) := [5,8,11,12,16,22,28]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(720,box585),(120,box13),(390,box15),(120,box14),(90,box586),(150,box587),(150,box588),(120,box589),(300,box590),(30,box591),(120,box322),(30,box592),(30,box593),(60,box594),(210,box595),(60,box596)] [] 630
private theorem checked88 : leaf88.checkCount tally 6 475020 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box597 : List (Fin 30) := [2,3,9,12,18,22,29]
private noncomputable def pos89 := box597 :: pos87
private noncomputable def neg89 := box597 :: neg0
private noncomputable def mask89 := fullMask 1 box597 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box597 ||| a) eq87
private noncomputable def box598 : List (Fin 30) := [4,6,8,14,19,24,28]
private noncomputable def box599 : List (Fin 30) := [5,6,8,12,21,24,28]
private noncomputable def box600 : List (Fin 30) := [5,8,11,14,15,21,28]
private noncomputable def box601 : List (Fin 30) := [6,7,13,14,15,21,28]
private noncomputable def box602 : List (Fin 30) := [6,8,10,14,15,23,27]
private noncomputable def leaf90 : SignCertificate.Tree 30 := .leaf [(210,box597),(60,box13),(150,box15),(210,box14),(60,box598),(30,box599),(60,box600),(60,box601),(60,box602)] [] 210
private theorem checked90 : leaf90.checkCount tally 6 475020 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 29 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box603 : List (Fin 30) := [3,7,9,12,14,22,27]
private noncomputable def pos91 := box603 :: pos89
private noncomputable def neg91 := box603 :: neg0
private noncomputable def mask91 := fullMask 1 box603 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box603 ||| a) eq89
private noncomputable def box604 : List (Fin 30) := [1,6,10,15,21,25,28]
private noncomputable def box605 : List (Fin 30) := [2,5,10,15,19,26,28]
private noncomputable def box606 : List (Fin 30) := [2,6,13,17,19,21,28]
private noncomputable def box607 : List (Fin 30) := [5,6,10,14,18,21,28]
private noncomputable def box608 : List (Fin 30) := [2,5,8,17,19,25,29]
private noncomputable def box609 : List (Fin 30) := [2,8,13,15,18,20,29]
private noncomputable def box610 : List (Fin 30) := [5,8,10,13,15,21,29]
private noncomputable def box611 : List (Fin 30) := [1,6,11,15,18,25,29]
private noncomputable def box612 : List (Fin 30) := [1,6,13,15,19,23,29]
private noncomputable def box613 : List (Fin 30) := [4,6,8,15,18,24,28]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(150,box13),(150,box15),(390,box14),(420,box603),(60,box604),(30,box605),(120,box606),(30,box607),(90,box463),(150,box608),(30,box609),(60,box610),(60,box611),(30,box612),(30,box613)] [] 420
private theorem checked92 : leaf92.checkCount tally 6 475020 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box614 : List (Fin 30) := [3,5,9,15,19,21,23]
private noncomputable def pos93 := box614 :: pos91
private noncomputable def neg93 := box614 :: neg0
private noncomputable def mask93 := fullMask 1 box614 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box614 ||| a) eq91
private noncomputable def box615 : List (Fin 30) := [1,8,10,14,17,26,29]
private noncomputable def box616 : List (Fin 30) := [1,7,8,14,21,25,29]
private noncomputable def box617 : List (Fin 30) := [1,7,8,12,22,27,29]
private noncomputable def box618 : List (Fin 30) := [1,6,11,14,20,25,28]
private noncomputable def box619 : List (Fin 30) := [2,6,12,13,18,25,28]
private noncomputable def box620 : List (Fin 30) := [2,8,11,13,20,22,28]
private noncomputable def box621 : List (Fin 30) := [2,8,12,14,19,22,27]
private noncomputable def box622 : List (Fin 30) := [2,8,10,12,17,25,29]
private noncomputable def box623 : List (Fin 30) := [2,8,11,14,17,22,29]
private noncomputable def box624 : List (Fin 30) := [1,6,7,14,22,27,29]
private noncomputable def box625 : List (Fin 30) := [2,4,7,14,22,26,29]
private noncomputable def box626 : List (Fin 30) := [6,7,12,13,17,22,25]
private noncomputable def box627 : List (Fin 30) := [4,6,11,13,17,22,28]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(630,box614),(300,box15),(300,box615),(60,box616),(60,box617),(60,box618),(420,box14),(330,box619),(120,box620),(30,box621),(30,box622),(30,box623),(60,box624),(90,box625),(60,box626),(120,box627)] [] 630
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box628 : List (Fin 30) := [3,8,12,14,17,20,22]
private noncomputable def pos95 := box628 :: pos93
private noncomputable def neg95 := box628 :: neg0
private noncomputable def mask95 : Nat := unionDigits% 30 1 1 mask79 [2,5,8,12,15,22,29] [2,6,8,13,19,21,24] [2,3,6,10,14,27,29] [1,4,6,15,19,24,26] [2,3,9,12,18,22,29] [3,7,9,12,14,22,27] [3,5,9,15,19,21,23] [3,8,12,14,17,20,22]
private theorem cached95 : fullMask 1 box628 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box628 ||| a) eq93).trans cached95
private noncomputable def box629 : List (Fin 30) := [2,5,6,13,23,27,29]
private noncomputable def box630 : List (Fin 30) := [1,5,10,15,21,23,29]
private noncomputable def box631 : List (Fin 30) := [1,5,11,14,19,25,29]
private noncomputable def box632 : List (Fin 30) := [4,7,9,13,19,21,28]
private noncomputable def box633 : List (Fin 30) := [2,5,8,13,19,26,29]
private noncomputable def box634 : List (Fin 30) := [2,5,9,13,18,26,29]
private noncomputable def box635 : List (Fin 30) := [2,6,9,14,18,24,29]
private noncomputable def box636 : List (Fin 30) := [3,6,9,13,18,25,28]
private noncomputable def box637 : List (Fin 30) := [2,6,10,15,19,23,28]
private noncomputable def box638 : List (Fin 30) := [2,6,9,12,19,25,29]
private noncomputable def box639 : List (Fin 30) := [2,6,9,13,19,26,28]
private noncomputable def box640 : List (Fin 30) := [1,7,11,15,21,23,27]
private noncomputable def box641 : List (Fin 30) := [1,7,9,15,21,24,28]
private noncomputable def box642 : List (Fin 30) := [2,4,8,15,23,25,28]
private noncomputable def box643 : List (Fin 30) := [1,6,7,15,22,25,29]
private noncomputable def box644 : List (Fin 30) := [2,6,8,13,21,25,28]
private noncomputable def box645 : List (Fin 30) := [4,6,10,13,15,25,28]
private noncomputable def box646 : List (Fin 30) := [1,5,11,15,22,25,27]
private noncomputable def box647 : List (Fin 30) := [3,5,9,15,19,24,28]
private noncomputable def box648 : List (Fin 30) := [2,5,12,15,19,24,27]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(30,box629),(120,box630),(120,box631),(420,box14),(390,box15),(90,box632),(480,box628),(30,box633),(120,box634),(30,box635),(60,box636),(30,box637),(90,box638),(120,box639),(30,box640),(30,box641),(30,box642),(90,box643),(90,box644),(90,box645),(60,box646),(90,box647),(60,box648)] [] 630
private theorem checked96 : leaf96.checkCount tally 6 475020 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box649 : List (Fin 30) := [5,7,10,12,15,22,25]
private noncomputable def pos97 := box649 :: pos95
private noncomputable def neg97 := box649 :: neg0
private noncomputable def mask97 := fullMask 1 box649 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box649 ||| a) eq95
private noncomputable def box650 : List (Fin 30) := [6,9,13,14,16,18,25]
private noncomputable def box651 : List (Fin 30) := [2,8,10,14,18,23,27]
private noncomputable def box652 : List (Fin 30) := [3,6,8,13,19,24,28]
private noncomputable def box653 : List (Fin 30) := [2,4,9,14,20,24,29]
private noncomputable def box654 : List (Fin 30) := [1,8,12,15,18,21,29]
private noncomputable def box655 : List (Fin 30) := [1,8,12,14,19,21,29]
private noncomputable def box656 : List (Fin 30) := [2,6,13,15,18,21,28]
private noncomputable def box657 : List (Fin 30) := [2,8,14,15,17,20,28]
private noncomputable def box658 : List (Fin 30) := [2,9,12,15,17,20,28]
private noncomputable def box659 : List (Fin 30) := [2,6,9,15,19,22,29]
private noncomputable def box660 : List (Fin 30) := [2,6,9,16,18,22,29]
private noncomputable def box661 : List (Fin 30) := [1,3,8,17,21,26,29]
private noncomputable def box662 : List (Fin 30) := [1,3,11,17,21,25,28]
private noncomputable def box663 : List (Fin 30) := [1,8,9,14,21,25,27]
private noncomputable def box664 : List (Fin 30) := [2,4,8,14,22,25,28]
private noncomputable def box665 : List (Fin 30) := [4,7,9,14,18,21,27]
private noncomputable def box666 : List (Fin 30) := [1,5,8,14,19,27,29]
private noncomputable def box667 : List (Fin 30) := [3,9,11,14,17,21,27]
private noncomputable def box668 : List (Fin 30) := [2,5,13,17,18,22,27]
private noncomputable def box669 : List (Fin 30) := [2,8,11,14,17,23,27]
private noncomputable def box670 : List (Fin 30) := [2,6,12,14,18,23,27]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(750,box650),(780,box651),(450,box13),(8520,box649),(4140,box15),(1320,box652),(5760,box495),(2160,box653),(9960,box14),(390,box654),(2880,box655),(1950,box656),(240,box657),(1080,box658),(1260,box659),(870,box660),(3660,box661),(2550,box662),(630,box663),(540,box664),(780,box665),(2220,box666),(150,box667),(2250,box668),(780,box669),(1530,box670)] [] 13440
private theorem checked98 : leaf98.checkCount tally 6 475020 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box671 : List (Fin 30) := [1,7,11,16,18,23,25]
private noncomputable def box672 : List (Fin 30) := [1,7,11,13,17,24,27]
private noncomputable def box673 : List (Fin 30) := [1,6,12,13,18,22,28]
private noncomputable def box674 : List (Fin 30) := [2,7,11,15,19,21,25]
private noncomputable def box675 : List (Fin 30) := [2,5,9,10,19,24,29]
private noncomputable def box676 : List (Fin 30) := [0,5,15,19,21,23,25]
private noncomputable def box677 : List (Fin 30) := [0,6,7,14,23,26,28]
private noncomputable def box678 : List (Fin 30) := [0,6,7,16,21,26,28]
private noncomputable def box679 : List (Fin 30) := [0,6,8,13,22,24,29]
private noncomputable def box680 : List (Fin 30) := [2,4,14,15,17,22,27]
private noncomputable def box681 : List (Fin 30) := [2,4,12,15,17,20,29]
private noncomputable def box682 : List (Fin 30) := [3,4,11,16,17,23,26]
private noncomputable def box683 : List (Fin 30) := [3,4,10,15,17,23,27]
private noncomputable def box684 : List (Fin 30) := [5,8,9,14,18,20,25]
private noncomputable def box685 : List (Fin 30) := [5,8,10,13,17,19,26]
private noncomputable def box686 : List (Fin 30) := [5,9,10,13,16,19,26]
private noncomputable def box687 : List (Fin 30) := [3,6,10,14,18,20,27]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(240,box671),(2670,box672),(3810,box673),(1770,box674),(3000,box675),(1470,box676),(510,box677),(2400,box678),(2340,box679),(570,box680),(1380,box681),(3570,box682),(1530,box683),(1350,box684),(60,box685),(510,box686),(1620,box687)] [] 6720
private theorem checked99 : leaf99.checkCount tally 6 475020 mask97 pos97 neg0 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos97 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq97 checked99
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg0 := SignCertificate.splitExcludes box649 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg0 := SignCertificate.splitExcludes box628 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg0 := SignCertificate.splitExcludes box614 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos89 neg0 := SignCertificate.splitExcludes box603 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg0 := SignCertificate.splitExcludes box597 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg0 := SignCertificate.splitExcludes box585 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg0 := SignCertificate.splitExcludes box572 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg0 := SignCertificate.splitExcludes box562 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg0 := SignCertificate.splitExcludes box554 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg0 := SignCertificate.splitExcludes box541 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos59 neg0 := SignCertificate.splitExcludes box530 (by decide) ok79 ok78
private theorem ok59 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box391 (by decide) ok77 ok60
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box54 (by decide) ok59 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box37 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box31 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box24 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box688 : List (Fin 30) := [3,7,8,10,14,19,28]
private noncomputable def pos100 := box688 :: pos0
private noncomputable def neg100 := box688 :: seedNeg
private noncomputable def mask100 := fullMask 1 box688 ||| mask0
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box688 ||| a) eq0
private noncomputable def box689 : List (Fin 30) := [2,6,12,14,17,27,29]
private noncomputable def box690 : List (Fin 30) := [2,6,9,15,18,28,29]
private noncomputable def box691 : List (Fin 30) := [2,9,13,17,20,22,27]
private noncomputable def box692 : List (Fin 30) := [2,8,14,18,20,22,27]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(210,box13),(270,box688),(240,box14),(120,box689),(30,box690),(30,box691),(30,box692)] [(30,box0)] 210
private theorem checked101 : leaf101.checkCount tally 6 475020 mask0 pos0 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos0 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq0 checked101
private noncomputable def box693 : List (Fin 30) := [3,6,10,13,15,18,22]
private noncomputable def pos102 := box693 :: pos100
private noncomputable def neg102 := box693 :: seedNeg
private noncomputable def mask102 := fullMask 1 box693 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box693 ||| a) eq100
private noncomputable def box694 : List (Fin 30) := [2,6,8,14,23,25,29]
private noncomputable def box695 : List (Fin 30) := [4,5,8,13,19,28,29]
private noncomputable def box696 : List (Fin 30) := [1,7,8,19,21,28,29]
private noncomputable def box697 : List (Fin 30) := [2,8,9,18,19,23,29]
private noncomputable def box698 : List (Fin 30) := [2,6,9,14,19,26,29]
private noncomputable def box699 : List (Fin 30) := [1,5,9,18,22,27,29]
private noncomputable def box700 : List (Fin 30) := [2,7,8,12,22,28,29]
private noncomputable def box701 : List (Fin 30) := [4,7,9,14,20,23,28]
private noncomputable def box702 : List (Fin 30) := [1,8,9,14,23,27,29]
private noncomputable def box703 : List (Fin 30) := [2,8,9,14,21,26,28]
private noncomputable def box704 : List (Fin 30) := [2,7,9,16,19,24,29]
private noncomputable def box705 : List (Fin 30) := [2,7,8,19,22,25,28]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(90,box694),(30,box695),(90,box696),(2430,box14),(1770,box693),(150,box697),(270,box698),(60,box699),(210,box700),(90,box701),(360,box702),(330,box703),(210,box704),(210,box705)] [] 1470
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box706 : List (Fin 30) := [0,5,12,14,17,22,29]
private noncomputable def pos104 := box706 :: pos102
private noncomputable def neg104 := box706 :: seedNeg
private noncomputable def mask104 := fullMask 1 box706 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box706 ||| a) eq102
private noncomputable def box707 : List (Fin 30) := [3,4,7,9,16,23,26]
private noncomputable def pos105 := box707 :: pos102
private noncomputable def neg105 := box707 :: neg104
private noncomputable def mask105 := fullMask 1 box707 ||| mask102
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box707 ||| a) eq102
private noncomputable def box708 : List (Fin 30) := [2,8,11,15,19,24,28]
private noncomputable def box709 : List (Fin 30) := [2,10,13,17,19,21,28]
private noncomputable def box710 : List (Fin 30) := [6,8,10,15,19,21,27]
private noncomputable def box711 : List (Fin 30) := [2,10,13,14,19,25,27]
private noncomputable def box712 : List (Fin 30) := [1,10,14,15,20,25,28]
private noncomputable def box713 : List (Fin 30) := [2,8,11,13,20,25,28]
private noncomputable def box714 : List (Fin 30) := [2,8,9,15,21,25,28]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(120,box14),(210,box707),(210,box706),(30,box708),(60,box13),(60,box709),(60,box710),(30,box711),(30,box712),(60,box713),(30,box714)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask102 pos102 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos102 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq102 checked106
private noncomputable def box715 : List (Fin 30) := [3,6,8,9,18,21,27]
private noncomputable def pos107 := box715 :: pos105
private noncomputable def neg107 := box715 :: neg104
private noncomputable def mask107 := fullMask 1 box715 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box715 ||| a) eq105
private noncomputable def box716 : List (Fin 30) := [2,9,10,14,21,22,29]
private noncomputable def box717 : List (Fin 30) := [2,9,11,15,18,24,28]
private noncomputable def box718 : List (Fin 30) := [8,10,12,13,15,23,28]
private noncomputable def box719 : List (Fin 30) := [2,7,11,15,19,25,28]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(30,box716),(30,box717),(60,box13),(210,box14),(240,box715),(30,box718),(180,box706),(120,box719)] [] 210
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box720 : List (Fin 30) := [2,7,9,11,18,21,25]
private noncomputable def pos109 := box720 :: pos107
private noncomputable def neg109 := box720 :: neg104
private noncomputable def mask109 := fullMask 1 box720 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box720 ||| a) eq107
private noncomputable def box721 : List (Fin 30) := [3,6,9,15,19,26,28]
private noncomputable def box722 : List (Fin 30) := [3,5,8,16,21,27,28]
private noncomputable def box723 : List (Fin 30) := [1,6,10,17,23,27,28]
private noncomputable def box724 : List (Fin 30) := [4,6,8,14,20,26,28]
private noncomputable def box725 : List (Fin 30) := [5,6,8,14,22,24,28]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(180,box14),(330,box720),(210,box706),(60,box721),(30,box722),(30,box723),(30,box724),(30,box725)] [] 210
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box726 : List (Fin 30) := [1,4,7,11,20,24,25]
private noncomputable def pos111 := box726 :: pos109
private noncomputable def neg111 := box726 :: neg104
private noncomputable def mask111 := fullMask 1 box726 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box726 ||| a) eq109
private noncomputable def box727 : List (Fin 30) := [6,9,10,15,18,21,27]
private noncomputable def box728 : List (Fin 30) := [2,9,12,16,19,23,27]
private noncomputable def box729 : List (Fin 30) := [2,9,12,15,18,23,28]
private noncomputable def box730 : List (Fin 30) := [3,8,10,14,19,23,28]
private noncomputable def box731 : List (Fin 30) := [3,6,10,15,18,26,28]
private noncomputable def box732 : List (Fin 30) := [3,8,13,17,19,21,27]
private noncomputable def box733 : List (Fin 30) := [3,9,12,15,18,21,28]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(210,box706),(300,box726),(60,box727),(90,box728),(30,box729),(90,box730),(60,box731),(30,box732),(30,box733)] [] 210
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box734 : List (Fin 30) := [1,4,6,7,14,25,29]
private noncomputable def pos113 := box734 :: pos111
private noncomputable def neg113 := box734 :: neg104
private noncomputable def mask113 : Nat := unionDigits% 30 1 1 seedMask [0,7,10,16,18,23,27] [3,7,8,10,14,19,28] [3,6,10,13,15,18,22] [3,4,7,9,16,23,26] [3,6,8,9,18,21,27] [2,7,9,11,18,21,25] [1,4,7,11,20,24,25] [1,4,6,7,14,25,29]
private theorem cached113 : fullMask 1 box734 ||| mask111 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box734 ||| a) eq111).trans cached113
private noncomputable def box735 : List (Fin 30) := [2,8,10,16,20,23,28]
private noncomputable def box736 : List (Fin 30) := [3,10,13,16,18,21,27]
private noncomputable def box737 : List (Fin 30) := [3,9,13,15,19,21,27]
private noncomputable def box738 : List (Fin 30) := [3,9,12,15,18,22,27]
private noncomputable def box739 : List (Fin 30) := [2,9,13,15,19,23,27]
private noncomputable def box740 : List (Fin 30) := [3,8,11,14,19,22,28]
private noncomputable def box741 : List (Fin 30) := [2,9,13,16,18,22,28]
private noncomputable def box742 : List (Fin 30) := [2,10,13,15,18,22,28]
private noncomputable def box743 : List (Fin 30) := [2,8,11,18,19,22,28]
private noncomputable def box744 : List (Fin 30) := [8,10,12,16,18,21,24]
private noncomputable def box745 : List (Fin 30) := [3,9,11,16,17,22,28]
private noncomputable def box746 : List (Fin 30) := [2,8,12,17,19,23,27]
private noncomputable def box747 : List (Fin 30) := [3,9,10,13,20,23,28]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(180,box735),(630,box734),(60,box736),(450,box14),(180,box13),(120,box737),(30,box729),(300,box738),(30,box739),(30,box740),(30,box741),(120,box742),(120,box743),(180,box744),(30,box745),(120,box746),(90,box747)] [] 630
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box748 : List (Fin 30) := [2,3,6,9,18,26,28]
private noncomputable def pos115 := box748 :: pos113
private noncomputable def neg115 := box748 :: neg104
private noncomputable def mask115 := fullMask 1 box748 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box748 ||| a) eq113
private noncomputable def box749 : List (Fin 30) := [7,10,11,15,18,21,25]
private noncomputable def box750 : List (Fin 30) := [5,8,11,15,19,22,25]
private noncomputable def box751 : List (Fin 30) := [8,9,14,15,18,21,24]
private noncomputable def box752 : List (Fin 30) := [7,8,13,16,19,21,24]
private noncomputable def box753 : List (Fin 30) := [4,8,10,13,20,23,27]
private noncomputable def box754 : List (Fin 30) := [8,10,13,14,19,20,25]
private noncomputable def box755 : List (Fin 30) := [6,8,10,15,20,23,25]
private noncomputable def box756 : List (Fin 30) := [7,10,12,15,16,23,25]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(60,box13),(210,box748),(150,box14),(30,box749),(30,box750),(210,box706),(30,box751),(30,box752),(60,box753),(30,box754),(30,box755),(30,box756)] [] 210
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box757 : List (Fin 30) := [1,5,7,11,16,19,29]
private noncomputable def pos117 := box757 :: pos115
private noncomputable def neg117 := box757 :: neg104
private noncomputable def mask117 := fullMask 1 box757 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box757 ||| a) eq115
private noncomputable def box758 : List (Fin 30) := [2,8,9,13,22,26,28]
private noncomputable def box759 : List (Fin 30) := [3,6,10,14,21,23,28]
private noncomputable def box760 : List (Fin 30) := [3,8,12,15,18,22,27]
private noncomputable def box761 : List (Fin 30) := [4,8,10,14,18,23,27]
private noncomputable def box762 : List (Fin 30) := [2,9,10,15,18,25,28]
private noncomputable def box763 : List (Fin 30) := [2,8,12,14,22,23,27]
private noncomputable def box764 : List (Fin 30) := [6,8,9,14,20,22,27]
private noncomputable def box765 : List (Fin 30) := [2,8,9,14,21,25,28]
private noncomputable def box766 : List (Fin 30) := [2,8,10,14,21,26,27]
private noncomputable def box767 : List (Fin 30) := [2,8,10,15,22,24,27]
private noncomputable def box768 : List (Fin 30) := [3,6,9,14,23,26,27]
private noncomputable def box769 : List (Fin 30) := [4,6,9,13,20,25,28]
private noncomputable def box770 : List (Fin 30) := [4,9,13,14,19,22,25]
private noncomputable def box771 : List (Fin 30) := [6,9,12,13,15,24,27]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(240,box758),(2310,box14),(2940,box757),(1230,box759),(1440,box760),(150,box761),(870,box762),(180,box763),(150,box764),(480,box765),(1110,box13),(120,box766),(570,box767),(270,box768),(120,box769),(360,box770),(60,box771)] [] 2940
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box772 : List (Fin 30) := [1,2,8,12,15,24,29]
private noncomputable def pos119 := box772 :: pos117
private noncomputable def neg119 := box772 :: neg104
private noncomputable def mask119 := fullMask 1 box772 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box772 ||| a) eq117
private noncomputable def box773 : List (Fin 30) := [4,6,10,16,20,22,27]
private noncomputable def box774 : List (Fin 30) := [6,7,10,14,18,22,27]
private noncomputable def box775 : List (Fin 30) := [5,7,11,13,18,23,27]
private noncomputable def box776 : List (Fin 30) := [6,7,11,13,17,23,27]
private noncomputable def box777 : List (Fin 30) := [4,7,9,14,19,23,28]
private noncomputable def box778 : List (Fin 30) := [5,7,9,16,18,23,27]
private noncomputable def box779 : List (Fin 30) := [3,7,10,16,19,22,28]
private noncomputable def box780 : List (Fin 30) := [3,6,11,18,20,21,28]
private noncomputable def box781 : List (Fin 30) := [3,8,11,17,19,21,27]
private noncomputable def box782 : List (Fin 30) := [4,6,12,14,18,22,28]
private noncomputable def box783 : List (Fin 30) := [3,9,12,14,18,21,28]
private noncomputable def box784 : List (Fin 30) := [3,5,14,16,19,22,28]
private noncomputable def box785 : List (Fin 30) := [5,8,9,14,18,22,28]
private noncomputable def box786 : List (Fin 30) := [5,9,12,14,19,20,26]
private noncomputable def box787 : List (Fin 30) := [3,6,13,17,19,23,26]
private noncomputable def box788 : List (Fin 30) := [6,9,10,14,19,21,26]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(1470,box14),(2430,box772),(810,box773),(390,box774),(510,box775),(120,box776),(210,box777),(450,box778),(90,box706),(1140,box13),(90,box251),(840,box779),(180,box780),(150,box781),(30,box782),(570,box783),(180,box784),(90,box785),(60,box786),(90,box787),(480,box788),(420,box550)] [] 2520
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box789 : List (Fin 30) := [2,7,8,10,15,25,27]
private noncomputable def pos121 := box789 :: pos119
private noncomputable def neg121 := box789 :: neg104
private noncomputable def mask121 := fullMask 1 box789 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box789 ||| a) eq119
private noncomputable def box790 : List (Fin 30) := [6,9,13,16,19,22,23]
private noncomputable def box791 : List (Fin 30) := [3,6,12,17,19,21,28]
private noncomputable def box792 : List (Fin 30) := [3,5,9,18,21,23,28]
private noncomputable def box793 : List (Fin 30) := [8,9,12,17,19,21,23]
private noncomputable def box794 : List (Fin 30) := [3,7,11,13,19,23,28]
private noncomputable def leaf122 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box789),(30,box790),(210,box706),(90,box791),(90,box792),(30,box793),(30,box794)] [] 210
private theorem checked122 : leaf122.checkCount tally 6 475020 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 29 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box795 : List (Fin 30) := [3,7,8,13,18,21,25]
private noncomputable def pos123 := box795 :: pos121
private noncomputable def neg123 := box795 :: neg104
private noncomputable def mask123 := fullMask 1 box795 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box795 ||| a) eq121
private noncomputable def box796 : List (Fin 30) := [1,6,10,15,22,27,28]
private noncomputable def box797 : List (Fin 30) := [2,9,10,15,19,23,28]
private noncomputable def box798 : List (Fin 30) := [2,6,10,12,25,27,28]
private noncomputable def box799 : List (Fin 30) := [5,6,10,14,19,23,27]
private noncomputable def box800 : List (Fin 30) := [2,5,9,14,19,27,29]
private noncomputable def box801 : List (Fin 30) := [2,6,9,17,22,25,27]
private noncomputable def box802 : List (Fin 30) := [5,6,9,15,19,22,28]
private noncomputable def leaf124 : SignCertificate.Tree 30 := .leaf [(30,box796),(210,box795),(210,box14),(180,box706),(120,box797),(30,box798),(30,box799),(30,box800),(30,box801),(30,box802)] [] 210
private theorem checked124 : leaf124.checkCount tally 6 475020 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 29 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box803 : List (Fin 30) := [1,2,3,13,22,24,29]
private noncomputable def pos125 := box803 :: pos123
private noncomputable def neg125 := box803 :: neg104
private noncomputable def mask125 := fullMask 1 box803 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box803 ||| a) eq123
private noncomputable def box804 : List (Fin 30) := [7,8,11,12,17,22,27]
private noncomputable def box805 : List (Fin 30) := [4,7,9,16,20,21,28]
private noncomputable def box806 : List (Fin 30) := [5,8,10,12,17,23,28]
private noncomputable def box807 : List (Fin 30) := [7,9,10,14,17,20,27]
private noncomputable def box808 : List (Fin 30) := [5,7,10,14,18,21,28]
private noncomputable def box809 : List (Fin 30) := [6,8,10,15,18,21,26]
private noncomputable def box810 : List (Fin 30) := [6,9,12,14,16,19,27]
private noncomputable def box811 : List (Fin 30) := [4,8,9,14,19,23,27]
private noncomputable def box812 : List (Fin 30) := [6,8,9,15,18,23,26]
private noncomputable def box813 : List (Fin 30) := [6,8,10,11,19,23,28]
private noncomputable def box814 : List (Fin 30) := [5,7,12,15,18,19,28]
private noncomputable def leaf126 : SignCertificate.Tree 30 := .leaf [(60,box13),(210,box803),(30,box804),(30,box805),(150,box14),(30,box806),(30,box807),(60,box808),(60,box809),(90,box810),(30,box811),(30,box812),(30,box813),(60,box814)] [] 210
private theorem checked126 : leaf126.checkCount tally 6 475020 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 29 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box815 : List (Fin 30) := [5,8,9,12,14,18,22]
private noncomputable def pos127 := box815 :: pos125
private noncomputable def neg127 := box815 :: neg104
private noncomputable def mask127 := fullMask 1 box815 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box815 ||| a) eq125
private noncomputable def box816 : List (Fin 30) := [1,6,8,18,19,28,29]
private noncomputable def box817 : List (Fin 30) := [2,3,12,18,21,26,28]
private noncomputable def box818 : List (Fin 30) := [1,3,10,16,23,27,29]
private noncomputable def box819 : List (Fin 30) := [2,3,7,20,23,27,29]
private noncomputable def box820 : List (Fin 30) := [3,7,13,15,19,21,27]
private noncomputable def box821 : List (Fin 30) := [1,7,13,15,21,23,28]
private noncomputable def box822 : List (Fin 30) := [1,7,10,17,19,27,28]
private noncomputable def box823 : List (Fin 30) := [2,6,13,15,19,24,27]
private noncomputable def box824 : List (Fin 30) := [2,7,9,13,19,25,29]
private noncomputable def box825 : List (Fin 30) := [2,7,10,14,19,25,28]
private noncomputable def box826 : List (Fin 30) := [2,6,10,15,19,25,28]
private noncomputable def box827 : List (Fin 30) := [2,7,10,13,20,25,28]
private noncomputable def leaf128 : SignCertificate.Tree 30 := .leaf [(30,box816),(390,box815),(420,box14),(30,box817),(150,box818),(90,box819),(90,box820),(60,box186),(30,box821),(120,box706),(30,box822),(30,box823),(30,box824),(30,box825),(150,box826),(60,box13),(60,box827)] [] 420
private theorem checked128 : leaf128.checkCount tally 6 475020 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 29 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box828 : List (Fin 30) := [2,5,6,9,12,27,29]
private noncomputable def pos129 := box828 :: pos127
private noncomputable def neg129 := box828 :: neg104
private noncomputable def mask129 : Nat := unionDigits% 30 1 1 mask113 [2,3,6,9,18,26,28] [1,5,7,11,16,19,29] [1,2,8,12,15,24,29] [2,7,8,10,15,25,27] [3,7,8,13,18,21,25] [1,2,3,13,22,24,29] [5,8,9,12,14,18,22] [2,5,6,9,12,27,29]
private theorem cached129 : fullMask 1 box828 ||| mask127 = mask129 := by decide +kernel
private theorem eq129 : fullUnion 1 pos129 = mask129 := (congrArg (fun a => fullMask 1 box828 ||| a) eq127).trans cached129
private noncomputable def box829 : List (Fin 30) := [4,7,10,15,19,22,26]
private noncomputable def box830 : List (Fin 30) := [2,8,14,17,19,22,25]
private noncomputable def box831 : List (Fin 30) := [3,8,11,17,19,22,25]
private noncomputable def box832 : List (Fin 30) := [1,8,13,16,19,22,28]
private noncomputable def box833 : List (Fin 30) := [3,8,13,14,18,21,27]
private noncomputable def box834 : List (Fin 30) := [3,6,10,15,18,23,28]
private noncomputable def box835 : List (Fin 30) := [3,9,10,15,18,21,28]
private noncomputable def box836 : List (Fin 30) := [7,10,13,15,18,19,24]
private noncomputable def box837 : List (Fin 30) := [1,8,12,15,19,23,28]
private noncomputable def box838 : List (Fin 30) := [3,10,12,15,18,22,25]
private noncomputable def box839 : List (Fin 30) := [3,8,10,14,20,21,28]
private noncomputable def leaf130 : SignCertificate.Tree 30 := .leaf [(120,box13),(180,box828),(30,box706),(180,box14),(30,box829),(30,box830),(30,box831),(60,box832),(30,box833),(60,box834),(30,box835),(30,box836),(30,box837),(30,box838),(30,box839)] [] 210
private theorem checked130 : leaf130.checkCount tally 6 475020 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 29 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box840 : List (Fin 30) := [2,8,12,14,16,18,22]
private noncomputable def pos131 := box840 :: pos129
private noncomputable def neg131 := box840 :: neg104
private noncomputable def mask131 := fullMask 1 box840 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box840 ||| a) eq129
private noncomputable def box841 : List (Fin 30) := [3,6,9,10,23,26,29]
private noncomputable def box842 : List (Fin 30) := [1,6,7,15,21,28,29]
private noncomputable def box843 : List (Fin 30) := [1,5,10,15,21,27,28]
private noncomputable def box844 : List (Fin 30) := [1,5,7,18,23,25,29]
private noncomputable def box845 : List (Fin 30) := [5,6,9,13,19,25,27]
private noncomputable def box846 : List (Fin 30) := [3,7,10,13,21,23,27]
private noncomputable def box847 : List (Fin 30) := [1,7,9,13,19,28,29]
private noncomputable def box848 : List (Fin 30) := [3,7,9,15,20,23,27]
private noncomputable def box849 : List (Fin 30) := [1,4,9,15,23,25,29]
private noncomputable def box850 : List (Fin 30) := [3,6,10,11,19,25,29]
private noncomputable def box851 : List (Fin 30) := [3,5,9,15,19,25,28]
private noncomputable def leaf132 : SignCertificate.Tree 30 := .leaf [(210,box840),(180,box14),(30,box841),(60,box842),(60,box843),(30,box844),(30,box456),(60,box845),(60,box846),(30,box847),(30,box848),(30,box849),(30,box850),(30,box851),(30,box13)] [] 210
private theorem checked132 : leaf132.checkCount tally 6 475020 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 29 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box852 : List (Fin 30) := [6,7,9,12,13,19,27]
private noncomputable def pos133 := box852 :: pos131
private noncomputable def neg133 := box852 :: neg104
private noncomputable def mask133 := fullMask 1 box852 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box852 ||| a) eq131
private noncomputable def box853 : List (Fin 30) := [2,5,8,15,21,25,28]
private noncomputable def box854 : List (Fin 30) := [3,7,10,14,18,22,28]
private noncomputable def box855 : List (Fin 30) := [2,6,10,14,18,23,29]
private noncomputable def box856 : List (Fin 30) := [1,3,9,18,23,25,29]
private noncomputable def box857 : List (Fin 30) := [2,4,10,15,20,23,29]
private noncomputable def box858 : List (Fin 30) := [2,8,9,15,19,23,28]
private noncomputable def box859 : List (Fin 30) := [2,3,8,16,21,26,29]
private noncomputable def box860 : List (Fin 30) := [2,7,10,15,19,22,28]
private noncomputable def box861 : List (Fin 30) := [3,6,10,15,18,24,27]
private noncomputable def box862 : List (Fin 30) := [3,8,10,15,17,20,29]
private noncomputable def box863 : List (Fin 30) := [2,7,13,15,18,21,28]
private noncomputable def box864 : List (Fin 30) := [1,8,10,15,21,23,28]
private noncomputable def box865 : List (Fin 30) := [2,4,8,15,21,24,29]
private noncomputable def leaf134 : SignCertificate.Tree 30 := .leaf [(150,box853),(780,box14),(330,box854),(600,box852),(420,box13),(120,box855),(270,box706),(180,box856),(30,box857),(60,box858),(180,box859),(60,box489),(180,box860),(120,box861),(30,box862),(30,box863),(30,box864),(30,box865)] [] 840
private theorem checked134 : leaf134.checkCount tally 6 475020 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 29 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box866 : List (Fin 30) := [2,9,10,12,14,19,29]
private noncomputable def pos135 := box866 :: pos133
private noncomputable def neg135 := box866 :: neg104
private noncomputable def mask135 := fullMask 1 box866 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box866 ||| a) eq133
private noncomputable def box867 : List (Fin 30) := [5,6,8,15,19,23,27]
private noncomputable def box868 : List (Fin 30) := [3,7,8,17,18,23,28]
private noncomputable def box869 : List (Fin 30) := [3,6,8,15,18,22,29]
private noncomputable def box870 : List (Fin 30) := [3,6,8,13,22,26,27]
private noncomputable def box871 : List (Fin 30) := [3,7,11,13,18,23,27]
private noncomputable def box872 : List (Fin 30) := [3,7,8,13,18,27,28]
private noncomputable def box873 : List (Fin 30) := [1,6,8,15,22,25,28]
private noncomputable def box874 : List (Fin 30) := [2,5,8,18,20,25,27]
private noncomputable def box875 : List (Fin 30) := [1,7,8,17,20,25,28]
private noncomputable def box876 : List (Fin 30) := [1,6,7,17,21,27,28]
private noncomputable def box877 : List (Fin 30) := [3,7,9,15,18,22,28]
private noncomputable def box878 : List (Fin 30) := [3,8,10,14,18,22,27]
private noncomputable def box879 : List (Fin 30) := [3,7,10,14,19,22,27]
private noncomputable def box880 : List (Fin 30) := [2,7,13,16,19,21,26]
private noncomputable def box881 : List (Fin 30) := [3,6,7,17,20,25,27]
private noncomputable def box882 : List (Fin 30) := [3,7,12,16,18,21,26]
private noncomputable def box883 : List (Fin 30) := [4,6,8,13,21,24,27]
private noncomputable def box884 : List (Fin 30) := [2,5,8,16,21,23,28]
private noncomputable def box885 : List (Fin 30) := [2,6,8,15,19,25,28]
private noncomputable def box886 : List (Fin 30) := [3,6,10,15,18,23,27]
private noncomputable def box887 : List (Fin 30) := [3,7,8,15,21,23,27]
private noncomputable def box888 : List (Fin 30) := [5,7,10,13,19,21,27]
private noncomputable def leaf136 : SignCertificate.Tree 30 := .leaf [(3000,box13),(5460,box14),(4410,box866),(270,box867),(540,box868),(1800,box706),(300,box869),(270,box870),(1050,box871),(120,box872),(1740,box873),(630,box874),(270,box875),(750,box876),(2100,box877),(210,box878),(90,box879),(480,box880),(150,box881),(300,box882),(1050,box883),(270,box884),(720,box885),(1260,box886),(120,box887),(540,box888)] [] 6510
private theorem checked136 : leaf136.checkCount tally 6 475020 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 29 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box889 : List (Fin 30) := [8,9,12,13,17,19,25]
private noncomputable def box890 : List (Fin 30) := [1,5,10,12,20,25,29]
private noncomputable def box891 : List (Fin 30) := [1,6,11,12,21,25,28]
private noncomputable def box892 : List (Fin 30) := [6,8,10,14,17,23,24]
private noncomputable def box893 : List (Fin 30) := [2,6,9,14,21,23,27]
private noncomputable def box894 : List (Fin 30) := [2,5,8,18,20,22,28]
private noncomputable def box895 : List (Fin 30) := [2,7,10,14,20,22,27]
private noncomputable def box896 : List (Fin 30) := [3,6,9,15,19,22,27]
private noncomputable def box897 : List (Fin 30) := [2,7,9,15,19,23,27]
private noncomputable def box898 : List (Fin 30) := [2,7,9,14,20,22,28]
private noncomputable def box899 : List (Fin 30) := [3,6,10,13,18,21,29]
private noncomputable def box900 : List (Fin 30) := [5,7,10,15,18,21,25]
private noncomputable def box901 : List (Fin 30) := [4,7,12,15,18,21,24]
private noncomputable def box902 : List (Fin 30) := [1,6,10,13,19,27,28]
private noncomputable def box903 : List (Fin 30) := [1,5,8,13,23,26,28]
private noncomputable def box904 : List (Fin 30) := [1,8,10,14,18,25,28]
private noncomputable def box905 : List (Fin 30) := [3,6,9,13,17,25,28]
private noncomputable def box906 : List (Fin 30) := [2,6,8,15,18,25,28]
private noncomputable def box907 : List (Fin 30) := [2,4,8,15,22,25,27]
private noncomputable def box908 : List (Fin 30) := [2,6,7,13,22,25,28]
private noncomputable def box909 : List (Fin 30) := [3,8,12,16,17,21,25]
private noncomputable def box910 : List (Fin 30) := [2,3,8,17,21,25,28]
private noncomputable def box911 : List (Fin 30) := [4,6,8,13,17,25,28]
private noncomputable def box912 : List (Fin 30) := [3,7,10,13,19,22,27]
private noncomputable def box913 : List (Fin 30) := [3,7,10,12,19,22,28]
private noncomputable def box914 : List (Fin 30) := [4,8,11,13,19,23,24]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(5580,box889),(10470,box890),(29130,box891),(163440,box706),(2070,box13),(232500,box14),(8370,box892),(26640,box893),(25920,box894),(2340,box895),(31860,box896),(172500,box897),(13320,box898),(110640,box899),(30600,box900),(20760,box901),(9000,box902),(52050,box903),(70440,box904),(34650,box905),(26190,box906),(2640,box907),(2340,box908),(52050,box909),(12660,box910),(5730,box911),(39570,box912),(3120,box913),(22920,box914)] [] 284550
private theorem checked137 : leaf137.checkCount tally 6 475020 mask135 pos135 neg104 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos135 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq135 checked137
private theorem ok135 : SignCertificate.Excludes 29 6 pos133 neg104 := SignCertificate.splitExcludes box866 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 29 6 pos131 neg104 := SignCertificate.splitExcludes box852 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 29 6 pos129 neg104 := SignCertificate.splitExcludes box840 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 29 6 pos127 neg104 := SignCertificate.splitExcludes box828 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 29 6 pos125 neg104 := SignCertificate.splitExcludes box815 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 29 6 pos123 neg104 := SignCertificate.splitExcludes box803 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 29 6 pos121 neg104 := SignCertificate.splitExcludes box795 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg104 := SignCertificate.splitExcludes box789 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg104 := SignCertificate.splitExcludes box772 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg104 := SignCertificate.splitExcludes box757 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg104 := SignCertificate.splitExcludes box748 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg104 := SignCertificate.splitExcludes box734 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg104 := SignCertificate.splitExcludes box726 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg104 := SignCertificate.splitExcludes box720 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg104 := SignCertificate.splitExcludes box715 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.splitExcludes box707 (by decide) ok107 ok106
private noncomputable def box915 : List (Fin 30) := [1,5,6,9,14,24,29]
private noncomputable def pos138 := box915 :: pos104
private noncomputable def neg138 := box915 :: seedNeg
private noncomputable def mask138 := fullMask 1 box915 ||| mask104
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box915 ||| a) eq104
private noncomputable def box916 : List (Fin 30) := [2,8,13,17,20,21,28]
private noncomputable def box917 : List (Fin 30) := [2,10,12,16,18,22,28]
private noncomputable def box918 : List (Fin 30) := [3,8,10,15,19,22,28]
private noncomputable def box919 : List (Fin 30) := [2,10,12,17,19,22,27]
private noncomputable def box920 : List (Fin 30) := [3,7,11,15,19,23,27]
private noncomputable def box921 : List (Fin 30) := [4,7,11,15,18,21,28]
private noncomputable def box922 : List (Fin 30) := [4,8,12,15,18,20,28]
private noncomputable def box923 : List (Fin 30) := [2,8,12,16,19,23,27]
private noncomputable def box924 : List (Fin 30) := [3,8,13,15,18,22,27]
private noncomputable def box925 : List (Fin 30) := [3,9,12,14,19,21,28]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(30,box916),(240,box915),(150,box14),(60,box917),(30,box39),(60,box918),(120,box13),(60,box919),(30,box920),(30,box921),(30,box922),(30,box923),(60,box924),(30,box925)] [(30,box706),(30,box5)] 210
private theorem checked139 : leaf139.checkCount tally 6 475020 mask104 pos104 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos104 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq104 checked139
private noncomputable def box926 : List (Fin 30) := [2,6,10,13,17,19,23]
private noncomputable def pos140 := box926 :: pos138
private noncomputable def neg140 := box926 :: seedNeg
private noncomputable def mask140 := fullMask 1 box926 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box926 ||| a) eq138
private noncomputable def box927 : List (Fin 30) := [1,7,9,14,22,28,29]
private noncomputable def box928 : List (Fin 30) := [1,7,8,15,25,27,29]
private noncomputable def box929 : List (Fin 30) := [5,8,9,12,17,26,28]
private noncomputable def box930 : List (Fin 30) := [5,7,9,14,15,26,29]
private noncomputable def box931 : List (Fin 30) := [3,5,8,14,22,27,28]
private noncomputable def box932 : List (Fin 30) := [1,5,9,17,22,27,29]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(270,box14),(360,box926),(120,box927),(30,box928),(30,box929),(30,box930),(60,box931),(30,box932)] [(30,box15)] 210
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box933 : List (Fin 30) := [2,6,7,10,16,22,27]
private noncomputable def pos142 := box933 :: pos140
private noncomputable def neg142 := box933 :: seedNeg
private noncomputable def mask142 := fullMask 1 box933 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box933 ||| a) eq140
private noncomputable def box934 : List (Fin 30) := [4,9,12,14,18,20,28]
private noncomputable def box935 : List (Fin 30) := [1,5,12,15,21,26,29]
private noncomputable def box936 : List (Fin 30) := [1,9,12,15,19,24,29]
private noncomputable def box937 : List (Fin 30) := [3,5,9,13,18,28,29]
private noncomputable def box938 : List (Fin 30) := [3,5,12,14,19,25,28]
private noncomputable def box939 : List (Fin 30) := [3,8,12,13,15,26,29]
private noncomputable def box940 : List (Fin 30) := [1,10,14,15,19,23,29]
private noncomputable def box941 : List (Fin 30) := [1,8,13,14,18,28,29]
private noncomputable def box942 : List (Fin 30) := [3,9,13,15,17,21,28]
private noncomputable def box943 : List (Fin 30) := [5,9,14,15,17,19,28]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(1200,box933),(690,box14),(150,box934),(60,box935),(420,box936),(540,box13),(120,box937),(30,box938),(180,box561),(90,box939),(120,box940),(30,box941),(60,box942),(90,box943)] [(180,box15)] 840
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box944 : List (Fin 30) := [0,2,8,16,22,23,29]
private noncomputable def pos144 := box944 :: pos142
private noncomputable def neg144 := box944 :: seedNeg
private noncomputable def mask144 : Nat := unionDigits% 30 1 1 seedMask [0,7,10,16,18,23,27] [3,7,8,10,14,19,28] [3,6,10,13,15,18,22] [0,5,12,14,17,22,29] [1,5,6,9,14,24,29] [2,6,10,13,17,19,23] [2,6,7,10,16,22,27] [0,2,8,16,22,23,29]
private theorem cached144 : fullMask 1 box944 ||| mask142 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box944 ||| a) eq142).trans cached144
private noncomputable def box945 : List (Fin 30) := [5,7,9,12,15,18,27]
private noncomputable def pos145 := box945 :: pos142
private noncomputable def neg145 := box945 :: neg144
private noncomputable def mask145 : Nat := unionDigits% 30 1 1 seedMask [0,7,10,16,18,23,27] [3,7,8,10,14,19,28] [3,6,10,13,15,18,22] [0,5,12,14,17,22,29] [1,5,6,9,14,24,29] [2,6,10,13,17,19,23] [2,6,7,10,16,22,27] [5,7,9,12,15,18,27]
private theorem cached145 : fullMask 1 box945 ||| mask142 = mask145 := by decide +kernel
private theorem eq145 : fullUnion 1 pos145 = mask145 := (congrArg (fun a => fullMask 1 box945 ||| a) eq142).trans cached145
private noncomputable def box946 : List (Fin 30) := [2,8,11,14,19,24,28]
private noncomputable def box947 : List (Fin 30) := [4,6,10,14,20,21,29]
private noncomputable def box948 : List (Fin 30) := [3,6,10,13,21,24,28]
private noncomputable def box949 : List (Fin 30) := [3,6,12,14,21,22,28]
private noncomputable def box950 : List (Fin 30) := [3,12,13,18,19,21,25]
private noncomputable def box951 : List (Fin 30) := [3,6,10,14,18,26,28]
private noncomputable def box952 : List (Fin 30) := [3,8,10,14,19,21,29]
private noncomputable def box953 : List (Fin 30) := [2,10,13,14,19,22,28]
private noncomputable def box954 : List (Fin 30) := [3,7,10,14,18,24,28]
private noncomputable def box955 : List (Fin 30) := [3,9,10,14,17,24,28]
private noncomputable def leaf146 : SignCertificate.Tree 30 := .leaf [(30,box946),(510,box944),(660,box945),(30,box947),(600,box14),(90,box759),(60,box948),(30,box949),(90,box950),(240,box13),(150,box951),(90,box952),(90,box953),(60,box954),(60,box955)] [(90,box15)] 630
private theorem checked146 : leaf146.checkCount tally 6 475020 mask142 pos142 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 29 6 pos142 neg145 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf146 thresholdOK eq142 checked146
private noncomputable def box956 : List (Fin 30) := [5,6,9,13,14,21,25]
private noncomputable def pos147 := box956 :: pos145
private noncomputable def neg147 := box956 :: neg144
private noncomputable def mask147 := fullMask 1 box956 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box956 ||| a) eq145
private noncomputable def box957 : List (Fin 30) := [3,10,12,16,18,20,27]
private noncomputable def box958 : List (Fin 30) := [3,10,12,15,18,19,29]
private noncomputable def box959 : List (Fin 30) := [1,6,12,17,19,26,28]
private noncomputable def box960 : List (Fin 30) := [3,7,10,15,17,24,28]
private noncomputable def box961 : List (Fin 30) := [3,6,11,12,18,27,28]
private noncomputable def box962 : List (Fin 30) := [2,7,11,15,18,24,28]
private noncomputable def box963 : List (Fin 30) := [4,10,14,15,17,19,28]
private noncomputable def box964 : List (Fin 30) := [3,10,11,15,17,22,27]
private noncomputable def box965 : List (Fin 30) := [3,8,12,14,18,22,27]
private noncomputable def box966 : List (Fin 30) := [1,6,14,15,19,27,28]
private noncomputable def box967 : List (Fin 30) := [3,6,9,15,19,26,27]
private noncomputable def box968 : List (Fin 30) := [3,7,12,14,18,23,27]
private noncomputable def box969 : List (Fin 30) := [1,8,10,17,19,26,28]
private noncomputable def box970 : List (Fin 30) := [3,7,12,17,19,20,28]
private noncomputable def box971 : List (Fin 30) := [2,7,12,17,18,22,28]
private noncomputable def leaf148 : SignCertificate.Tree 30 := .leaf [(870,box944),(1050,box956),(90,box957),(180,box958),(60,box959),(930,box14),(60,box960),(330,box438),(30,box961),(60,box962),(120,box963),(30,box964),(30,box965),(90,box966),(90,box967),(180,box968),(150,box969),(30,box970),(120,box971)] [] 1050
private theorem checked148 : leaf148.checkCount tally 6 475020 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 29 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box972 : List (Fin 30) := [3,5,12,13,15,18,28]
private noncomputable def pos149 := box972 :: pos147
private noncomputable def neg149 := box972 :: neg144
private noncomputable def mask149 := fullMask 1 box972 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box972 ||| a) eq147
private noncomputable def box973 : List (Fin 30) := [2,6,10,14,21,25,27]
private noncomputable def box974 : List (Fin 30) := [5,9,10,17,20,21,25]
private noncomputable def box975 : List (Fin 30) := [5,7,10,17,19,23,25]
private noncomputable def box976 : List (Fin 30) := [6,8,9,14,19,22,27]
private noncomputable def box977 : List (Fin 30) := [5,7,10,14,19,22,27]
private noncomputable def box978 : List (Fin 30) := [5,8,9,12,19,25,27]
private noncomputable def box979 : List (Fin 30) := [1,7,9,14,21,25,29]
private noncomputable def box980 : List (Fin 30) := [2,5,9,17,21,25,27]
private noncomputable def leaf150 : SignCertificate.Tree 30 := .leaf [(60,box973),(330,box944),(420,box972),(420,box14),(120,box788),(30,box974),(90,box975),(30,box976),(120,box977),(60,box978),(150,box979),(30,box980)] [(60,box706)] 420
private theorem checked150 : leaf150.checkCount tally 6 475020 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 29 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box981 : List (Fin 30) := [1,3,8,11,20,24,27]
private noncomputable def pos151 := box981 :: pos149
private noncomputable def neg151 := box981 :: neg144
private noncomputable def mask151 := fullMask 1 box981 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box981 ||| a) eq149
private noncomputable def box982 : List (Fin 30) := [5,7,11,15,19,22,25]
private noncomputable def box983 : List (Fin 30) := [7,12,14,15,17,19,25]
private noncomputable def box984 : List (Fin 30) := [5,6,11,14,19,21,28]
private noncomputable def box985 : List (Fin 30) := [6,8,12,14,18,19,28]
private noncomputable def box986 : List (Fin 30) := [4,10,13,14,18,19,28]
private noncomputable def box987 : List (Fin 30) := [5,9,12,15,17,21,25]
private noncomputable def box988 : List (Fin 30) := [5,6,12,15,17,25,26]
private noncomputable def box989 : List (Fin 30) := [4,6,7,15,17,26,29]
private noncomputable def box990 : List (Fin 30) := [4,7,10,15,18,21,28]
private noncomputable def box991 : List (Fin 30) := [2,6,13,15,18,23,28]
private noncomputable def box992 : List (Fin 30) := [2,6,7,15,19,26,29]
private noncomputable def box993 : List (Fin 30) := [5,7,12,14,18,22,26]
private noncomputable def box994 : List (Fin 30) := [2,6,10,13,18,25,29]
private noncomputable def box995 : List (Fin 30) := [6,9,13,16,17,19,26]
private noncomputable def box996 : List (Fin 30) := [2,6,10,14,19,25,28]
private noncomputable def box997 : List (Fin 30) := [4,6,12,15,18,23,26]
private noncomputable def box998 : List (Fin 30) := [4,6,10,14,15,26,29]
private noncomputable def box999 : List (Fin 30) := [5,11,13,15,16,19,28]
private noncomputable def box1000 : List (Fin 30) := [4,7,12,13,17,21,29]
private noncomputable def leaf152 : SignCertificate.Tree 30 := .leaf [(2520,box944),(3990,box981),(270,box982),(90,box983),(90,box984),(90,box985),(930,box986),(420,box987),(480,box988),(1170,box13),(300,box14),(270,box989),(1410,box990),(60,box991),(150,box992),(1200,box993),(60,box994),(960,box995),(1200,box996),(240,box997),(390,box998),(210,box999),(600,box1000)] [] 3990
private theorem checked152 : leaf152.checkCount tally 6 475020 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 29 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box1001 : List (Fin 30) := [2,8,9,12,18,19,27]
private noncomputable def pos153 := box1001 :: pos151
private noncomputable def neg153 := box1001 :: neg144
private noncomputable def mask153 := fullMask 1 box1001 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box1001 ||| a) eq151
private noncomputable def box1002 : List (Fin 30) := [1,6,12,14,18,26,29]
private noncomputable def box1003 : List (Fin 30) := [5,6,10,14,17,23,28]
private noncomputable def box1004 : List (Fin 30) := [3,7,11,15,17,22,28]
private noncomputable def box1005 : List (Fin 30) := [3,7,10,14,15,25,29]
private noncomputable def box1006 : List (Fin 30) := [3,6,11,14,19,22,28]
private noncomputable def box1007 : List (Fin 30) := [3,6,7,14,21,23,29]
private noncomputable def box1008 : List (Fin 30) := [1,6,13,15,20,24,28]
private noncomputable def box1009 : List (Fin 30) := [1,5,7,15,22,27,29]
private noncomputable def box1010 : List (Fin 30) := [1,6,10,15,22,23,29]
private noncomputable def box1011 : List (Fin 30) := [1,6,7,15,21,27,29]
private noncomputable def box1012 : List (Fin 30) := [6,7,10,13,17,22,28]
private noncomputable def box1013 : List (Fin 30) := [1,6,9,13,22,25,29]
private noncomputable def box1014 : List (Fin 30) := [1,6,10,14,22,26,28]
private noncomputable def box1015 : List (Fin 30) := [1,6,11,13,22,26,28]
private noncomputable def box1016 : List (Fin 30) := [3,6,9,15,18,22,29]
private noncomputable def box1017 : List (Fin 30) := [5,6,10,13,18,23,28]
private noncomputable def box1018 : List (Fin 30) := [4,6,12,14,17,22,28]
private noncomputable def box1019 : List (Fin 30) := [3,5,10,15,21,22,28]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(360,box944),(150,box1002),(2910,box1001),(1770,box13),(2790,box14),(300,box1003),(150,box1004),(1320,box1005),(240,box1006),(600,box1007),(360,box1008),(390,box1009),(90,box1010),(120,box1011),(570,box1012),(60,box1013),(180,box1014),(30,box1015),(60,box1016),(30,box1017),(360,box1018),(660,box1019)] [] 3150
private theorem checked154 : leaf154.checkCount tally 6 475020 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box1020 : List (Fin 30) := [3,5,6,12,18,23,27]
private noncomputable def pos155 := box1020 :: pos153
private noncomputable def neg155 := box1020 :: neg144
private noncomputable def mask155 := fullMask 1 box1020 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box1020 ||| a) eq153
private noncomputable def box1021 : List (Fin 30) := [4,8,10,14,17,21,28]
private noncomputable def box1022 : List (Fin 30) := [1,9,11,17,19,22,28]
private noncomputable def box1023 : List (Fin 30) := [1,6,9,14,20,25,29]
private noncomputable def box1024 : List (Fin 30) := [1,9,12,15,19,21,29]
private noncomputable def box1025 : List (Fin 30) := [2,8,12,15,17,22,28]
private noncomputable def box1026 : List (Fin 30) := [2,10,13,15,19,22,25]
private noncomputable def box1027 : List (Fin 30) := [2,7,12,15,19,21,28]
private noncomputable def box1028 : List (Fin 30) := [7,9,10,14,17,21,26]
private noncomputable def box1029 : List (Fin 30) := [1,7,11,13,19,25,29]
private noncomputable def box1030 : List (Fin 30) := [1,8,10,14,18,25,29]
private noncomputable def box1031 : List (Fin 30) := [1,7,9,15,21,25,28]
private noncomputable def leaf156 : SignCertificate.Tree 30 := .leaf [(60,box944),(210,box1020),(60,box1021),(30,box1022),(150,box14),(60,box1023),(30,box1024),(60,box1025),(60,box1026),(30,box1027),(60,box1028),(30,box1029),(30,box1030),(30,box1031)] [] 210
private theorem checked156 : leaf156.checkCount tally 6 475020 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 29 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box1032 : List (Fin 30) := [2,5,7,9,13,28,29]
private noncomputable def pos157 := box1032 :: pos155
private noncomputable def neg157 := box1032 :: neg144
private noncomputable def mask157 := fullMask 1 box1032 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box1032 ||| a) eq155
private noncomputable def box1033 : List (Fin 30) := [1,5,10,18,21,25,27]
private noncomputable def box1034 : List (Fin 30) := [6,8,12,14,18,20,25]
private noncomputable def box1035 : List (Fin 30) := [3,7,9,14,18,23,28]
private noncomputable def box1036 : List (Fin 30) := [1,8,10,17,19,23,28]
private noncomputable def box1037 : List (Fin 30) := [3,9,10,14,17,23,27]
private noncomputable def box1038 : List (Fin 30) := [1,9,10,14,22,23,28]
private noncomputable def box1039 : List (Fin 30) := [3,6,10,15,18,22,28]
private noncomputable def box1040 : List (Fin 30) := [3,6,12,15,19,21,27]
private noncomputable def box1041 : List (Fin 30) := [6,10,12,15,18,19,24]
private noncomputable def box1042 : List (Fin 30) := [3,8,12,15,18,22,25]
private noncomputable def box1043 : List (Fin 30) := [7,10,12,14,17,19,25]
private noncomputable def box1044 : List (Fin 30) := [1,10,13,15,19,22,27]
private noncomputable def box1045 : List (Fin 30) := [6,7,11,14,19,21,25]
private noncomputable def box1046 : List (Fin 30) := [6,8,10,14,18,21,26]
private noncomputable def box1047 : List (Fin 30) := [5,9,12,14,17,19,27]
private noncomputable def box1048 : List (Fin 30) := [4,9,10,14,18,23,25]
private noncomputable def box1049 : List (Fin 30) := [3,6,10,14,19,24,27]
private noncomputable def box1050 : List (Fin 30) := [6,9,10,14,19,22,24]
private noncomputable def box1051 : List (Fin 30) := [4,7,10,14,18,22,27]
private noncomputable def leaf158 : SignCertificate.Tree 30 := .leaf [(1020,box1033),(4110,box944),(8280,box1032),(690,box1034),(11700,box14),(1320,box1035),(1410,box1036),(1140,box1037),(30,box1038),(1350,box1039),(4320,box1040),(390,box1041),(4020,box1042),(1590,box1043),(2310,box1044),(4200,box13),(690,box1045),(2160,box1046),(1380,box1047),(180,box1048),(240,box1049),(60,box1050),(510,box1051)] [] 12390
private theorem checked158 : leaf158.checkCount tally 6 475020 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 29 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box1052 : List (Fin 30) := [2,9,12,15,17,21,25]
private noncomputable def pos159 := box1052 :: pos157
private noncomputable def neg159 := box1052 :: neg144
private noncomputable def mask159 := fullMask 1 box1052 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box1052 ||| a) eq157
private noncomputable def box1053 : List (Fin 30) := [5,8,11,14,18,21,24]
private noncomputable def box1054 : List (Fin 30) := [5,8,12,14,17,21,24]
private noncomputable def box1055 : List (Fin 30) := [3,8,12,14,17,21,26]
private noncomputable def box1056 : List (Fin 30) := [5,7,10,14,19,20,27]
private noncomputable def box1057 : List (Fin 30) := [3,6,10,15,18,21,28]
private noncomputable def box1058 : List (Fin 30) := [1,6,9,13,19,25,29]
private noncomputable def box1059 : List (Fin 30) := [3,6,9,13,19,25,27]
private noncomputable def box1060 : List (Fin 30) := [1,6,10,12,18,27,29]
private noncomputable def box1061 : List (Fin 30) := [3,5,10,15,19,23,27]
private noncomputable def box1062 : List (Fin 30) := [3,7,10,12,17,24,28]
private noncomputable def box1063 : List (Fin 30) := [2,5,10,14,20,23,28]
private noncomputable def box1064 : List (Fin 30) := [3,7,12,13,18,22,27]
private noncomputable def box1065 : List (Fin 30) := [3,6,12,14,18,22,27]
private noncomputable def box1066 : List (Fin 30) := [4,7,10,13,18,22,27]
private noncomputable def box1067 : List (Fin 30) := [1,5,8,14,22,26,28]
private noncomputable def box1068 : List (Fin 30) := [3,7,9,13,18,23,28]
private noncomputable def box1069 : List (Fin 30) := [2,5,7,13,19,26,29]
private noncomputable def box1070 : List (Fin 30) := [5,7,11,14,17,20,27]
private noncomputable def box1071 : List (Fin 30) := [2,5,8,14,19,27,28]
private noncomputable def box1072 : List (Fin 30) := [1,7,12,15,18,23,28]
private noncomputable def box1073 : List (Fin 30) := [5,6,10,14,19,21,27]
private noncomputable def box1074 : List (Fin 30) := [4,7,11,14,19,21,25]
private noncomputable def box1075 : List (Fin 30) := [3,6,8,14,20,24,27]
private noncomputable def leaf160 : SignCertificate.Tree 30 := .leaf [(1650,box944),(210,box1053),(510,box1054),(300,box1055),(120,box1056),(2430,box14),(1050,box1057),(1620,box1058),(480,box1059),(120,box1060),(660,box1061),(390,box1062),(1200,box1052),(330,box1063),(150,box1064),(240,box1065),(870,box1066),(660,box1067),(270,box1068),(180,box1069),(660,box1070),(210,box1071),(660,box1072),(30,box1073),(270,box1074),(30,box1075)] [] 3570
private theorem checked160 : leaf160.checkCount tally 6 475020 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 29 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box1076 : List (Fin 30) := [1,5,12,14,19,23,26]
private noncomputable def box1077 : List (Fin 30) := [2,6,7,15,20,24,25]
private noncomputable def box1078 : List (Fin 30) := [6,9,11,12,13,20,27]
private noncomputable def box1079 : List (Fin 30) := [0,5,11,18,21,22,26]
private noncomputable def box1080 : List (Fin 30) := [0,5,12,15,20,23,28]
private noncomputable def box1081 : List (Fin 30) := [0,1,5,17,24,28,29]
private noncomputable def box1082 : List (Fin 30) := [1,3,4,14,20,26,29]
private noncomputable def box1083 : List (Fin 30) := [2,3,4,15,18,27,29]
private noncomputable def box1084 : List (Fin 30) := [2,3,4,12,24,27,28]
private noncomputable def box1085 : List (Fin 30) := [8,9,10,15,17,18,21]
private noncomputable def box1086 : List (Fin 30) := [8,9,10,13,17,19,21]
private noncomputable def box1087 : List (Fin 30) := [7,9,10,16,17,18,21]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(330,box1076),(690,box1077),(330,box1078),(450,box1079),(930,box1080),(90,box1081),(1140,box1082),(240,box1083),(450,box1084),(330,box1085),(1140,box1086),(180,box1087)] [] 1470
private theorem checked161 : leaf161.checkCount tally 6 475020 mask159 pos159 neg144 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos159 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq159 checked161
private theorem ok159 : SignCertificate.Excludes 29 6 pos157 neg144 := SignCertificate.splitExcludes box1052 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 29 6 pos155 neg144 := SignCertificate.splitExcludes box1032 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 29 6 pos153 neg144 := SignCertificate.splitExcludes box1020 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 29 6 pos151 neg144 := SignCertificate.splitExcludes box1001 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 29 6 pos149 neg144 := SignCertificate.splitExcludes box981 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 29 6 pos147 neg144 := SignCertificate.splitExcludes box972 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 29 6 pos145 neg144 := SignCertificate.splitExcludes box956 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 29 6 pos142 neg144 := SignCertificate.splitExcludes box945 (by decide) ok147 ok146
private noncomputable def box1088 : List (Fin 30) := [2,6,10,12,14,18,29]
private noncomputable def pos162 := box1088 :: pos144
private noncomputable def neg162 := box1088 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1088 ||| mask144
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1088 ||| a) eq144
private noncomputable def box1089 : List (Fin 30) := [3,8,9,15,20,22,28]
private noncomputable def box1090 : List (Fin 30) := [3,7,9,16,21,23,27]
private noncomputable def box1091 : List (Fin 30) := [3,8,9,17,19,23,27]
private noncomputable def box1092 : List (Fin 30) := [3,6,8,15,19,26,28]
private noncomputable def box1093 : List (Fin 30) := [5,7,9,13,19,22,28]
private noncomputable def box1094 : List (Fin 30) := [3,7,9,13,21,26,27]
private noncomputable def box1095 : List (Fin 30) := [1,7,9,17,22,26,28]
private noncomputable def box1096 : List (Fin 30) := [1,7,9,19,21,26,28]
private noncomputable def box1097 : List (Fin 30) := [3,7,9,14,18,25,28]
private noncomputable def box1098 : List (Fin 30) := [4,8,9,15,19,22,27]
private noncomputable def box1099 : List (Fin 30) := [3,6,8,18,22,24,27]
private noncomputable def leaf163 : SignCertificate.Tree 30 := .leaf [(600,box14),(660,box1088),(180,box1089),(570,box13),(30,box1090),(30,box1091),(240,box1092),(30,box1093),(30,box1094),(60,box1095),(60,box1096),(60,box1097),(150,box1098),(30,box1099)] [(30,box706)] 630
private theorem checked163 : leaf163.checkCount tally 6 475020 mask144 pos144 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 29 6 pos144 neg162 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf163 thresholdOK eq144 checked163
private noncomputable def box1100 : List (Fin 30) := [1,3,7,12,17,25,28]
private noncomputable def pos164 := box1100 :: pos162
private noncomputable def neg164 := box1100 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1100 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1100 ||| a) eq162
private noncomputable def box1101 : List (Fin 30) := [6,9,13,15,19,22,23]
private noncomputable def box1102 : List (Fin 30) := [2,6,14,18,20,22,27]
private noncomputable def box1103 : List (Fin 30) := [6,9,10,14,18,21,26]
private noncomputable def box1104 : List (Fin 30) := [5,8,10,14,19,21,26]
private noncomputable def box1105 : List (Fin 30) := [5,9,10,14,19,20,27]
private noncomputable def box1106 : List (Fin 30) := [2,7,10,15,20,22,29]
private noncomputable def box1107 : List (Fin 30) := [5,6,9,14,18,22,29]
private noncomputable def box1108 : List (Fin 30) := [2,5,13,14,21,23,29]
private noncomputable def box1109 : List (Fin 30) := [2,8,10,15,18,23,29]
private noncomputable def leaf165 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box1100),(120,box1101),(30,box1102),(30,box1103),(60,box1104),(30,box1105),(30,box1106),(30,box1107),(30,box1108),(60,box1109)] [] 210
private theorem checked165 : leaf165.checkCount tally 6 475020 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 29 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1110 : List (Fin 30) := [1,3,8,10,15,27,29]
private noncomputable def pos166 := box1110 :: pos164
private noncomputable def neg166 := box1110 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1110 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1110 ||| a) eq164
private noncomputable def box1111 : List (Fin 30) := [4,6,9,14,19,23,28]
private noncomputable def box1112 : List (Fin 30) := [2,9,13,14,18,22,28]
private noncomputable def box1113 : List (Fin 30) := [4,7,12,14,18,22,26]
private noncomputable def box1114 : List (Fin 30) := [6,7,12,13,18,22,26]
private noncomputable def box1115 : List (Fin 30) := [2,7,11,16,19,22,28]
private noncomputable def box1116 : List (Fin 30) := [6,9,12,16,18,20,24]
private noncomputable def box1117 : List (Fin 30) := [2,6,11,14,20,24,28]
private noncomputable def box1118 : List (Fin 30) := [5,7,9,14,19,21,28]
private noncomputable def box1119 : List (Fin 30) := [2,6,14,18,19,24,26]
private noncomputable def box1120 : List (Fin 30) := [5,9,12,14,19,20,25]
private noncomputable def box1121 : List (Fin 30) := [6,8,12,14,18,22,24]
private noncomputable def box1122 : List (Fin 30) := [5,8,12,14,18,21,25]
private noncomputable def box1123 : List (Fin 30) := [2,6,8,18,20,25,28]
private noncomputable def leaf167 : SignCertificate.Tree 30 := .leaf [(360,box14),(150,box1111),(30,box1112),(630,box1110),(480,box13),(120,box1113),(120,box1114),(300,box1115),(150,box1116),(30,box1117),(90,box1118),(30,box1119),(60,box1120),(60,box1121),(60,box1122),(30,box1123)] [] 630
private theorem checked167 : leaf167.checkCount tally 6 475020 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 29 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1124 : List (Fin 30) := [1,8,12,15,17,19,22]
private noncomputable def pos168 := box1124 :: pos166
private noncomputable def neg168 := box1124 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1124 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1124 ||| a) eq166
private noncomputable def box1125 : List (Fin 30) := [7,9,10,14,17,19,28]
private noncomputable def box1126 : List (Fin 30) := [2,5,10,16,18,25,29]
private noncomputable def box1127 : List (Fin 30) := [3,6,7,13,21,25,29]
private noncomputable def box1128 : List (Fin 30) := [3,5,7,14,21,25,29]
private noncomputable def box1129 : List (Fin 30) := [3,6,10,14,21,23,27]
private noncomputable def box1130 : List (Fin 30) := [2,6,9,14,20,26,28]
private noncomputable def box1131 : List (Fin 30) := [2,5,10,13,20,25,29]
private noncomputable def box1132 : List (Fin 30) := [5,6,9,10,23,27,28]
private noncomputable def box1133 : List (Fin 30) := [3,6,9,10,22,27,29]
private noncomputable def box1134 : List (Fin 30) := [4,7,9,14,18,23,27]
private noncomputable def box1135 : List (Fin 30) := [2,5,7,13,23,28,29]
private noncomputable def box1136 : List (Fin 30) := [2,7,10,13,18,25,29]
private noncomputable def box1137 : List (Fin 30) := [3,6,9,14,18,25,28]
private noncomputable def leaf169 : SignCertificate.Tree 30 := .leaf [(3360,box14),(30,box1125),(3360,box1124),(480,box1126),(390,box1127),(150,box1128),(330,box1129),(870,box846),(780,box1130),(870,box1131),(240,box1132),(240,box1133),(690,box1134),(930,box1135),(300,box1136),(1380,box1137)] [] 3360
private theorem checked169 : leaf169.checkCount tally 6 475020 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 29 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1138 : List (Fin 30) := [1,7,9,12,17,23,27]
private noncomputable def pos170 := box1138 :: pos168
private noncomputable def neg170 := box1138 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1138 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1138 ||| a) eq168
private noncomputable def box1139 : List (Fin 30) := [2,6,10,14,20,24,28]
private noncomputable def box1140 : List (Fin 30) := [3,6,8,16,19,22,29]
private noncomputable def box1141 : List (Fin 30) := [3,5,7,16,19,25,29]
private noncomputable def box1142 : List (Fin 30) := [2,5,8,14,19,27,29]
private noncomputable def box1143 : List (Fin 30) := [2,8,12,15,19,21,28]
private noncomputable def box1144 : List (Fin 30) := [3,8,14,15,18,22,25]
private noncomputable def box1145 : List (Fin 30) := [2,6,13,15,19,22,28]
private noncomputable def box1146 : List (Fin 30) := [3,6,12,14,18,22,28]
private noncomputable def box1147 : List (Fin 30) := [3,6,10,13,19,22,29]
private noncomputable def box1148 : List (Fin 30) := [2,5,8,15,20,25,29]
private noncomputable def box1149 : List (Fin 30) := [2,5,10,15,18,25,29]
private noncomputable def leaf171 : SignCertificate.Tree 30 := .leaf [(120,box1139),(1410,box1138),(1260,box14),(180,box13),(150,box1140),(30,box1141),(210,box1142),(360,box1143),(90,box1019),(390,box1144),(30,box1145),(360,box607),(120,box1146),(480,box1147),(150,box1148),(240,box1149)] [(180,box15)] 1260
private theorem checked171 : leaf171.checkCount tally 6 475020 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 29 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1150 : List (Fin 30) := [1,3,7,14,21,24,27]
private noncomputable def pos172 := box1150 :: pos170
private noncomputable def neg172 := box1150 :: seedNeg
private noncomputable def mask172 := fullMask 1 box1150 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1150 ||| a) eq170
private noncomputable def box1151 : List (Fin 30) := [4,7,9,12,18,23,28]
private noncomputable def box1152 : List (Fin 30) := [5,6,9,12,17,23,29]
private noncomputable def box1153 : List (Fin 30) := [2,6,10,16,19,23,28]
private noncomputable def box1154 : List (Fin 30) := [5,9,12,13,16,19,28]
private noncomputable def box1155 : List (Fin 30) := [2,9,10,13,18,23,29]
private noncomputable def box1156 : List (Fin 30) := [2,8,10,15,18,22,29]
private noncomputable def box1157 : List (Fin 30) := [2,6,12,15,18,22,29]
private noncomputable def box1158 : List (Fin 30) := [6,8,10,12,18,20,28]
private noncomputable def box1159 : List (Fin 30) := [6,8,12,13,15,20,28]
private noncomputable def box1160 : List (Fin 30) := [5,9,11,15,17,19,26]
private noncomputable def box1161 : List (Fin 30) := [4,6,8,13,19,22,29]
private noncomputable def leaf173 : SignCertificate.Tree 30 := .leaf [(210,box1150),(60,box13),(150,box14),(30,box1151),(30,box1152),(60,box1153),(60,box1154),(30,box1155),(90,box1156),(30,box1157),(30,box1158),(30,box1159),(60,box1160),(30,box1161)] [] 210
private theorem checked173 : leaf173.checkCount tally 6 475020 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 29 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1162 : List (Fin 30) := [2,5,7,14,18,21,28]
private noncomputable def pos174 := box1162 :: pos172
private noncomputable def neg174 := box1162 :: seedNeg
private noncomputable def mask174 := fullMask 1 box1162 ||| mask172
private theorem eq174 : fullUnion 1 pos174 = mask174 := congrArg (fun a => fullMask 1 box1162 ||| a) eq172
private noncomputable def box1163 : List (Fin 30) := [6,9,11,12,18,21,25]
private noncomputable def box1164 : List (Fin 30) := [4,8,10,14,20,23,24]
private noncomputable def box1165 : List (Fin 30) := [3,7,10,13,19,23,27]
private noncomputable def box1166 : List (Fin 30) := [1,9,11,13,19,25,29]
private noncomputable def box1167 : List (Fin 30) := [1,8,12,13,19,25,29]
private noncomputable def box1168 : List (Fin 30) := [1,8,10,13,19,27,29]
private noncomputable def box1169 : List (Fin 30) := [2,9,12,15,17,23,27]
private noncomputable def box1170 : List (Fin 30) := [3,8,10,15,17,22,27]
private noncomputable def box1171 : List (Fin 30) := [6,9,11,12,15,22,27]
private noncomputable def box1172 : List (Fin 30) := [3,6,10,15,17,25,27]
private noncomputable def box1173 : List (Fin 30) := [6,7,9,16,17,23,25]
private noncomputable def box1174 : List (Fin 30) := [5,8,9,13,17,23,26]
private noncomputable def box1175 : List (Fin 30) := [5,8,10,13,15,23,27]
private noncomputable def box1176 : List (Fin 30) := [6,8,9,14,19,21,25]
private noncomputable def box1177 : List (Fin 30) := [1,8,9,15,23,25,28]
private noncomputable def box1178 : List (Fin 30) := [1,5,9,15,23,25,29]
private noncomputable def box1179 : List (Fin 30) := [1,7,10,15,19,25,29]
private noncomputable def leaf175 : SignCertificate.Tree 30 := .leaf [(420,box1163),(30,box1164),(2520,box13),(7950,box14),(7560,box1162),(90,box1165),(2970,box1166),(210,box1167),(1110,box1168),(2910,box373),(420,box1169),(4740,box1170),(330,box1171),(240,box1172),(30,box1173),(30,box1174),(1050,box1175),(390,box1176),(420,box1177),(480,box1178),(300,box1179)] [] 7980
private theorem checked175 : leaf175.checkCount tally 6 475020 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 29 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1180 : List (Fin 30) := [5,8,9,12,14,18,25]
private noncomputable def pos176 := box1180 :: pos174
private noncomputable def neg176 := box1180 :: seedNeg
private noncomputable def mask176 : Nat := unionDigits% 30 1 1 mask144 [2,6,10,12,14,18,29] [1,3,7,12,17,25,28] [1,3,8,10,15,27,29] [1,8,12,15,17,19,22] [1,7,9,12,17,23,27] [1,3,7,14,21,24,27] [2,5,7,14,18,21,28] [5,8,9,12,14,18,25]
private theorem cached176 : fullMask 1 box1180 ||| mask174 = mask176 := by decide +kernel
private theorem eq176 : fullUnion 1 pos176 = mask176 := (congrArg (fun a => fullMask 1 box1180 ||| a) eq174).trans cached176
private noncomputable def box1181 : List (Fin 30) := [1,3,10,17,22,26,29]
private noncomputable def box1182 : List (Fin 30) := [1,3,9,18,21,28,29]
private noncomputable def box1183 : List (Fin 30) := [2,7,10,13,21,23,28]
private noncomputable def box1184 : List (Fin 30) := [2,6,10,15,20,23,28]
private noncomputable def box1185 : List (Fin 30) := [2,7,13,15,17,21,29]
private noncomputable def box1186 : List (Fin 30) := [2,7,10,14,19,22,29]
private noncomputable def box1187 : List (Fin 30) := [2,6,12,15,19,22,28]
private noncomputable def box1188 : List (Fin 30) := [2,7,14,15,19,22,26]
private noncomputable def box1189 : List (Fin 30) := [1,3,8,18,23,27,29]
private noncomputable def box1190 : List (Fin 30) := [3,6,10,15,19,22,27]
private noncomputable def box1191 : List (Fin 30) := [2,3,7,17,23,27,29]
private noncomputable def box1192 : List (Fin 30) := [1,7,13,15,19,22,29]
private noncomputable def box1193 : List (Fin 30) := [1,6,13,17,19,23,28]
private noncomputable def box1194 : List (Fin 30) := [3,7,11,14,17,21,28]
private noncomputable def box1195 : List (Fin 30) := [2,3,8,17,21,27,29]
private noncomputable def box1196 : List (Fin 30) := [2,7,9,16,21,22,28]
private noncomputable def leaf177 : SignCertificate.Tree 30 := .leaf [(1260,box14),(1110,box1180),(240,box1181),(120,box1182),(390,box1183),(90,box1184),(90,box1185),(60,box1186),(180,box1187),(60,box1188),(30,box1189),(150,box842),(480,box1190),(240,box13),(240,box1191),(210,box1192),(270,box1193),(30,box1194),(120,box1195),(30,box1196)] [] 1260
private theorem checked177 : leaf177.checkCount tally 6 475020 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 29 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1197 : List (Fin 30) := [3,7,9,13,17,22,27]
private noncomputable def pos178 := box1197 :: pos176
private noncomputable def neg178 := box1197 :: seedNeg
private noncomputable def mask178 := fullMask 1 box1197 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1197 ||| a) eq176
private noncomputable def box1198 : List (Fin 30) := [2,7,10,12,18,23,29]
private noncomputable def box1199 : List (Fin 30) := [3,7,10,14,19,21,26]
private noncomputable def box1200 : List (Fin 30) := [4,5,9,12,19,23,28]
private noncomputable def box1201 : List (Fin 30) := [5,7,12,15,18,21,23]
private noncomputable def box1202 : List (Fin 30) := [5,8,12,14,17,19,25]
private noncomputable def box1203 : List (Fin 30) := [2,6,12,14,20,21,28]
private noncomputable def box1204 : List (Fin 30) := [2,5,12,13,18,25,28]
private noncomputable def box1205 : List (Fin 30) := [2,5,10,13,19,25,28]
private noncomputable def box1206 : List (Fin 30) := [2,6,8,15,21,23,28]
private noncomputable def box1207 : List (Fin 30) := [4,8,10,14,17,21,25]
private noncomputable def box1208 : List (Fin 30) := [1,8,10,15,18,25,28]
private noncomputable def box1209 : List (Fin 30) := [1,6,12,15,18,23,29]
private noncomputable def box1210 : List (Fin 30) := [1,6,12,14,19,23,29]
private noncomputable def box1211 : List (Fin 30) := [1,5,10,18,19,23,29]
private noncomputable def box1212 : List (Fin 30) := [2,9,10,15,18,21,28]
private noncomputable def box1213 : List (Fin 30) := [1,5,10,15,19,25,29]
private noncomputable def box1214 : List (Fin 30) := [2,5,11,15,19,22,28]
private noncomputable def box1215 : List (Fin 30) := [2,5,8,14,19,24,29]
private noncomputable def box1216 : List (Fin 30) := [1,6,8,12,21,27,29]
private noncomputable def box1217 : List (Fin 30) := [2,6,10,14,20,23,27]
private noncomputable def box1218 : List (Fin 30) := [2,5,12,16,18,23,27]
private noncomputable def box1219 : List (Fin 30) := [1,5,12,16,20,23,28]
private noncomputable def box1220 : List (Fin 30) := [2,9,12,16,18,21,25]
private noncomputable def box1221 : List (Fin 30) := [3,6,8,12,20,23,28]
private noncomputable def box1222 : List (Fin 30) := [2,8,12,14,18,22,26]
private noncomputable def box1223 : List (Fin 30) := [3,6,9,14,18,22,28]
private noncomputable def leaf179 : SignCertificate.Tree 30 := .leaf [(14070,box14),(1110,box1198),(2280,box1199),(11250,box1197),(120,box1200),(1740,box1201),(630,box1202),(300,box1203),(120,box1204),(2700,box1205),(1980,box1206),(2190,box1207),(4290,box1208),(3570,box1209),(3030,box1210),(30,box1211),(2310,box13),(1050,box1212),(1440,box1213),(2310,box1214),(3840,box1215),(3360,box1216),(1290,box1217),(480,box1218),(660,box1219),(1170,box1220),(60,box1221),(30,box1222),(2790,box1223)] [] 16380
private theorem checked179 : leaf179.checkCount tally 6 475020 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 29 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1224 : List (Fin 30) := [1,6,9,16,19,22,27]
private noncomputable def box1225 : List (Fin 30) := [1,6,9,14,20,22,28]
private noncomputable def box1226 : List (Fin 30) := [1,5,11,14,17,26,27]
private noncomputable def box1227 : List (Fin 30) := [0,6,8,13,20,25,29]
private noncomputable def box1228 : List (Fin 30) := [0,6,8,16,22,24,28]
private noncomputable def box1229 : List (Fin 30) := [0,6,8,18,20,25,27]
private noncomputable def box1230 : List (Fin 30) := [2,3,4,18,20,25,29]
private noncomputable def box1231 : List (Fin 30) := [2,3,4,15,21,26,29]
private noncomputable def box1232 : List (Fin 30) := [2,3,4,11,24,27,29]
private noncomputable def box1233 : List (Fin 30) := [7,9,12,14,15,16,24]
private noncomputable def box1234 : List (Fin 30) := [7,10,11,13,15,16,25]
private noncomputable def box1235 : List (Fin 30) := [4,5,13,14,19,20,23]
private noncomputable def box1236 : List (Fin 30) := [3,5,13,15,19,20,23]
private noncomputable def box1237 : List (Fin 30) := [2,5,12,16,19,22,23]
private noncomputable def box1238 : List (Fin 30) := [0,5,12,17,21,23,26]
private noncomputable def box1239 : List (Fin 30) := [4,5,11,13,21,22,23]
private noncomputable def leaf180 : SignCertificate.Tree 30 := .leaf [(1170,box1224),(570,box1225),(270,box1226),(330,box1227),(180,box1228),(210,box1229),(150,box1230),(570,box1231),(420,box1232),(450,box1233),(780,box1234),(180,box1235),(30,box1236),(90,box1237),(750,box1238),(150,box1239)] [] 1470
private theorem checked180 : leaf180.checkCount tally 6 475020 mask178 pos178 seedNeg := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 29 6 pos178 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf180 thresholdOK eq178 checked180
private theorem ok178 : SignCertificate.Excludes 29 6 pos176 seedNeg := SignCertificate.splitExcludes box1197 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 29 6 pos174 seedNeg := SignCertificate.splitExcludes box1180 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 29 6 pos172 seedNeg := SignCertificate.splitExcludes box1162 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 29 6 pos170 seedNeg := SignCertificate.splitExcludes box1150 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 29 6 pos168 seedNeg := SignCertificate.splitExcludes box1138 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 29 6 pos166 seedNeg := SignCertificate.splitExcludes box1124 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 29 6 pos164 seedNeg := SignCertificate.splitExcludes box1110 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 29 6 pos162 seedNeg := SignCertificate.splitExcludes box1100 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 29 6 pos144 seedNeg := SignCertificate.splitExcludes box1088 (by decide) ok164 ok163
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 seedNeg := SignCertificate.splitExcludes box944 (by decide) ok162 ok145
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 seedNeg := SignCertificate.splitExcludes box933 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 seedNeg := SignCertificate.splitExcludes box926 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos104 seedNeg := SignCertificate.splitExcludes box915 (by decide) ok140 ok139
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 seedNeg := SignCertificate.splitExcludes box706 (by decide) ok138 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 seedNeg := SignCertificate.splitExcludes box693 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box688 (by decide) ok102 ok101
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok100 ok1

theorem region2 : SignCertificate.Excludes 29 6 [[0,3,13,14,19,24,28],[1,5,10,14,17,21,23],[1,3,7,14,18,22,27],[2,3,6,9,14,19,29],[1,5,9,13,18,21,25],[0,5,9,14,16,25,28],[3,7,9,12,14,18,22],[1,5,8,10,15,21,28],[3,5,7,10,14,18,25],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,5,13,17,21,23,25],[0,4,11,16,20,24,26]] := ok0

end MMSConjecture.N30K7
