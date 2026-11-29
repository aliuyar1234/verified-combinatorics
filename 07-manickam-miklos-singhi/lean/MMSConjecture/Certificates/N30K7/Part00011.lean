import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,7,9,19,20,23,27]
private noncomputable def box1 : List (Fin 30) := [1,4,10,14,17,22,25]
private noncomputable def box2 : List (Fin 30) := [1,3,6,9,20,24,27]
private noncomputable def box3 : List (Fin 30) := [1,3,7,9,13,22,29]
private noncomputable def box4 : List (Fin 30) := [0,4,11,14,18,26,28]
private noncomputable def box5 : List (Fin 30) := [0,8,10,16,17,24,27]
private noncomputable def box6 : List (Fin 30) := [0,3,6,13,19,23,29]
private noncomputable def box7 : List (Fin 30) := [1,6,8,11,17,23,25]
private noncomputable def box8 : List (Fin 30) := [2,4,8,11,15,23,25]
private noncomputable def box9 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box10 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box11 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box12 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box13 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def seedNeg : List (List (Fin 30)) := [box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [2,4,8,11,15,23,25] [1,6,8,11,17,23,25] [0,3,6,13,19,23,29] [0,8,10,16,17,24,27] [0,4,11,14,18,26,28] [1,3,7,9,13,22,29] [1,3,6,9,20,24,27] [1,4,10,14,17,22,25] [0,7,9,19,20,23,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box15 : List (Fin 30) := [0,8,11,18,22,23,26]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 30) := [2,4,7,10,15,24,27]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 30) := [3,7,8,13,19,25,29]
private noncomputable def box18 : List (Fin 30) := [4,5,9,14,18,25,29]
private noncomputable def box19 : List (Fin 30) := [6,9,13,14,18,20,26]
private noncomputable def box20 : List (Fin 30) := [9,12,13,14,19,20,25]
private noncomputable def box21 : List (Fin 30) := [3,8,12,14,18,20,29]
private noncomputable def box22 : List (Fin 30) := [3,9,12,14,17,20,29]
private noncomputable def box23 : List (Fin 30) := [3,10,13,14,20,22,26]
private noncomputable def box24 : List (Fin 30) := [3,9,13,17,19,23,25]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(30,box17),(30,box18),(1020,box14),(660,box15),(1350,box16),(90,box19),(120,box20),(60,box21),(30,box22),(90,box23),(120,box24)] [] 840
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box25 : List (Fin 30) := [1,6,10,13,16,20,25]
private noncomputable def pos3 := box25 :: pos1
private noncomputable def neg3 := box25 :: neg0
private noncomputable def mask3 := fullMask 1 box25 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 30) := [4,6,8,15,22,23,28]
private noncomputable def box27 : List (Fin 30) := [3,8,9,14,22,24,27]
private noncomputable def box28 : List (Fin 30) := [3,4,9,14,23,26,29]
private noncomputable def box29 : List (Fin 30) := [2,4,8,18,23,27,29]
private noncomputable def box30 : List (Fin 30) := [3,8,9,12,18,24,29]
private noncomputable def box31 : List (Fin 30) := [4,5,8,15,20,24,29]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(30,box26),(180,box14),(60,box27),(30,box15),(390,box25),(120,box28),(30,box29),(30,box30),(30,box31)] [] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box32 : List (Fin 30) := [3,4,8,12,14,19,24]
private noncomputable def pos5 := box32 :: pos3
private noncomputable def neg5 := box32 :: neg0
private noncomputable def mask5 := fullMask 1 box32 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box32 ||| a) eq3
private noncomputable def box33 : List (Fin 30) := [1,7,11,17,23,26,28]
private noncomputable def box34 : List (Fin 30) := [2,6,10,18,24,25,27]
private noncomputable def box35 : List (Fin 30) := [2,6,11,16,23,25,27]
private noncomputable def box36 : List (Fin 30) := [2,7,10,15,18,24,29]
private noncomputable def box37 : List (Fin 30) := [1,7,11,15,22,25,29]
private noncomputable def box38 : List (Fin 30) := [1,7,9,16,22,27,29]
private noncomputable def box39 : List (Fin 30) := [2,7,10,15,24,26,27]
private noncomputable def box40 : List (Fin 30) := [2,6,10,16,17,27,29]
private noncomputable def box41 : List (Fin 30) := [2,6,7,15,23,27,29]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(60,box33),(360,box14),(540,box32),(30,box34),(60,box35),(120,box36),(30,box37),(120,box38),(270,box15),(60,box39),(120,box40),(30,box41)] [] 420
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box42 : List (Fin 30) := [0,3,14,16,22,24,27]
private noncomputable def pos7 := box42 :: pos5
private noncomputable def neg7 := box42 :: neg0
private noncomputable def mask7 := fullMask 1 box42 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box42 ||| a) eq5
private noncomputable def box43 : List (Fin 30) := [4,6,9,12,15,17,20]
private noncomputable def pos8 := box43 :: pos5
private noncomputable def neg8 := box43 :: neg7
private noncomputable def mask8 := fullMask 1 box43 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box43 ||| a) eq5
private noncomputable def box44 : List (Fin 30) := [2,7,10,11,22,27,29]
private noncomputable def box45 : List (Fin 30) := [2,5,10,13,21,26,29]
private noncomputable def box46 : List (Fin 30) := [1,5,8,19,24,28,29]
private noncomputable def box47 : List (Fin 30) := [2,7,8,13,24,25,29]
private noncomputable def box48 : List (Fin 30) := [2,7,8,17,21,26,28]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(210,box42),(60,box14),(270,box43),(90,box44),(120,box15),(60,box45),(30,box46),(30,box47),(30,box48)] [] 210
private theorem checked9 : leaf9.checkCount tally 6 475020 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box49 : List (Fin 30) := [1,6,8,11,13,18,29]
private noncomputable def pos10 := box49 :: pos8
private noncomputable def neg10 := box49 :: neg7
private noncomputable def mask10 := fullMask 1 box49 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box49 ||| a) eq8
private noncomputable def box50 : List (Fin 30) := [5,9,12,15,19,23,24]
private noncomputable def box51 : List (Fin 30) := [4,7,9,16,20,25,26]
private noncomputable def box52 : List (Fin 30) := [4,7,10,15,20,23,26]
private noncomputable def box53 : List (Fin 30) := [2,7,9,17,19,25,28]
private noncomputable def box54 : List (Fin 30) := [5,9,10,12,21,25,26]
private noncomputable def box55 : List (Fin 30) := [3,9,10,19,23,24,25]
private noncomputable def box56 : List (Fin 30) := [2,8,9,14,21,25,28]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(210,box42),(30,box50),(210,box49),(30,box51),(150,box52),(30,box53),(150,box14),(30,box54),(30,box55),(30,box56)] [] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box57 : List (Fin 30) := [4,7,8,10,15,18,26]
private noncomputable def pos12 := box57 :: pos10
private noncomputable def neg12 := box57 :: neg7
private noncomputable def mask12 := fullMask 1 box57 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box57 ||| a) eq10
private noncomputable def box58 : List (Fin 30) := [2,9,11,13,22,25,27]
private noncomputable def box59 : List (Fin 30) := [2,6,11,13,20,24,29]
private noncomputable def box60 : List (Fin 30) := [2,6,8,14,21,25,29]
private noncomputable def box61 : List (Fin 30) := [1,6,13,14,22,25,29]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(210,box42),(270,box57),(210,box14),(30,box58),(150,box59),(60,box15),(30,box60),(30,box61)] [(30,box5),(60,box4)] 210
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box62 : List (Fin 30) := [1,2,7,15,20,24,27]
private noncomputable def pos14 := box62 :: pos12
private noncomputable def neg14 := box62 :: neg7
private noncomputable def mask14 := fullMask 1 box62 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box62 ||| a) eq12
private noncomputable def box63 : List (Fin 30) := [5,9,10,14,20,21,26]
private noncomputable def box64 : List (Fin 30) := [4,8,10,12,18,21,29]
private noncomputable def box65 : List (Fin 30) := [6,9,11,14,17,23,25]
private noncomputable def box66 : List (Fin 30) := [3,7,9,12,17,26,29]
private noncomputable def box67 : List (Fin 30) := [4,8,11,13,18,25,26]
private noncomputable def box68 : List (Fin 30) := [4,8,10,13,20,24,26]
private noncomputable def box69 : List (Fin 30) := [4,7,10,13,21,25,26]
private noncomputable def box70 : List (Fin 30) := [3,6,9,14,19,22,29]
private noncomputable def box71 : List (Fin 30) := [4,6,9,14,18,22,29]
private noncomputable def box72 : List (Fin 30) := [3,8,10,13,17,24,28]
private noncomputable def box73 : List (Fin 30) := [4,8,10,14,19,23,26]
private noncomputable def box74 : List (Fin 30) := [4,8,10,13,17,25,27]
private noncomputable def box75 : List (Fin 30) := [3,6,10,13,18,23,29]
private noncomputable def box76 : List (Fin 30) := [4,9,11,14,17,23,26]
private noncomputable def box77 : List (Fin 30) := [4,7,10,11,17,25,29]
private noncomputable def box78 : List (Fin 30) := [4,8,9,13,17,22,29]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(60,box63),(30,box64),(570,box14),(720,box62),(210,box65),(30,box66),(90,box67),(240,box15),(30,box68),(30,box69),(150,box70),(60,box71),(60,box72),(90,box73),(90,box74),(210,box75),(60,box76),(30,box77),(120,box78)] [(180,box0)] 630
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box79 : List (Fin 30) := [2,6,8,10,13,20,29]
private noncomputable def pos16 := box79 :: pos14
private noncomputable def neg16 := box79 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,10,15,24,27] [1,6,10,13,16,20,25] [3,4,8,12,14,19,24] [4,6,9,12,15,17,20] [1,6,8,11,13,18,29] [4,7,8,10,15,18,26] [1,2,7,15,20,24,27] [2,6,8,10,13,20,29]
private theorem cached16 : fullMask 1 box79 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box79 ||| a) eq14).trans cached16
private noncomputable def box80 : List (Fin 30) := [4,7,9,14,18,25,27]
private noncomputable def box81 : List (Fin 30) := [4,7,9,12,18,25,28]
private noncomputable def box82 : List (Fin 30) := [4,7,11,16,19,23,25]
private noncomputable def box83 : List (Fin 30) := [4,7,10,16,21,24,25]
private noncomputable def box84 : List (Fin 30) := [4,7,13,15,18,23,25]
private noncomputable def box85 : List (Fin 30) := [4,6,11,15,19,24,26]
private noncomputable def box86 : List (Fin 30) := [4,7,10,15,21,22,26]
private noncomputable def box87 : List (Fin 30) := [4,7,11,13,19,25,26]
private noncomputable def box88 : List (Fin 30) := [3,9,11,15,17,25,26]
private noncomputable def box89 : List (Fin 30) := [5,7,9,15,20,23,26]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(360,box42),(420,box79),(360,box14),(120,box80),(60,box81),(180,box15),(30,box82),(30,box83),(60,box84),(30,box85),(30,box86),(60,box87),(60,box88),(60,box89)] [(60,box0)] 420
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box90 : List (Fin 30) := [2,4,8,13,18,20,26]
private noncomputable def pos18 := box90 :: pos16
private noncomputable def neg18 := box90 :: neg7
private noncomputable def mask18 := fullMask 1 box90 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box90 ||| a) eq16
private noncomputable def box91 : List (Fin 30) := [3,7,11,12,18,22,29]
private noncomputable def box92 : List (Fin 30) := [6,7,9,11,17,24,29]
private noncomputable def box93 : List (Fin 30) := [1,7,11,15,22,25,28]
private noncomputable def box94 : List (Fin 30) := [1,8,10,15,21,24,29]
private noncomputable def box95 : List (Fin 30) := [1,7,10,15,20,25,29]
private noncomputable def box96 : List (Fin 30) := [1,9,10,15,19,25,29]
private noncomputable def box97 : List (Fin 30) := [1,6,9,15,24,25,29]
private noncomputable def box98 : List (Fin 30) := [6,9,10,12,17,23,27]
private noncomputable def box99 : List (Fin 30) := [5,6,10,12,17,23,29]
private noncomputable def box100 : List (Fin 30) := [1,9,11,15,20,23,29]
private noncomputable def box101 : List (Fin 30) := [6,9,11,14,17,22,25]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(30,box91),(360,box42),(360,box14),(870,box90),(180,box92),(330,box93),(60,box94),(90,box95),(60,box96),(30,box97),(90,box98),(150,box99),(30,box100),(120,box101)] [(60,box4)] 630
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box102 : List (Fin 30) := [1,7,10,13,17,21,25]
private noncomputable def pos20 := box102 :: pos18
private noncomputable def neg20 := box102 :: neg7
private noncomputable def mask20 := fullMask 1 box102 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box102 ||| a) eq18
private noncomputable def box103 : List (Fin 30) := [2,4,11,15,18,28,29]
private noncomputable def box104 : List (Fin 30) := [4,6,9,15,20,23,27]
private noncomputable def box105 : List (Fin 30) := [2,5,9,15,20,24,29]
private noncomputable def box106 : List (Fin 30) := [3,6,8,12,19,26,29]
private noncomputable def box107 : List (Fin 30) := [3,6,9,11,20,25,29]
private noncomputable def box108 : List (Fin 30) := [4,5,8,12,19,26,29]
private noncomputable def box109 : List (Fin 30) := [4,6,9,15,17,24,28]
private noncomputable def box110 : List (Fin 30) := [3,4,11,18,20,24,28]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(90,box42),(120,box14),(330,box102),(30,box103),(90,box104),(60,box105),(60,box106),(30,box107),(30,box108),(30,box109),(30,box110)] [] 210
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box111 : List (Fin 30) := [1,3,6,9,20,25,29]
private noncomputable def pos22 := box111 :: pos20
private noncomputable def neg22 := box111 :: neg7
private noncomputable def mask22 := fullMask 1 box111 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box111 ||| a) eq20
private noncomputable def box112 : List (Fin 30) := [4,7,11,14,18,23,26]
private noncomputable def box113 : List (Fin 30) := [2,7,13,15,18,24,27]
private noncomputable def box114 : List (Fin 30) := [2,8,10,17,20,23,27]
private noncomputable def box115 : List (Fin 30) := [7,9,11,15,17,22,24]
private noncomputable def box116 : List (Fin 30) := [4,8,11,13,17,22,27]
private noncomputable def box117 : List (Fin 30) := [2,10,13,15,19,22,26]
private noncomputable def box118 : List (Fin 30) := [5,8,9,14,17,23,27]
private noncomputable def box119 : List (Fin 30) := [4,8,10,14,19,22,26]
private noncomputable def box120 : List (Fin 30) := [2,9,12,14,17,23,28]
private noncomputable def box121 : List (Fin 30) := [4,8,10,13,17,24,27]
private noncomputable def box122 : List (Fin 30) := [2,8,12,15,21,23,26]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(210,box111),(30,box42),(180,box14),(90,box112),(90,box113),(30,box114),(30,box15),(60,box115),(30,box116),(30,box117),(30,box118),(30,box119),(30,box120),(30,box121),(30,box122)] [(30,box0)] 210
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box123 : List (Fin 30) := [1,5,7,10,17,23,29]
private noncomputable def pos24 := box123 :: pos22
private noncomputable def neg24 := box123 :: neg7
private noncomputable def mask24 := fullMask 1 box123 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box123 ||| a) eq22
private noncomputable def box124 : List (Fin 30) := [4,8,12,14,19,21,25]
private noncomputable def box125 : List (Fin 30) := [2,9,10,13,21,25,27]
private noncomputable def box126 : List (Fin 30) := [4,8,11,13,18,22,26]
private noncomputable def box127 : List (Fin 30) := [4,8,11,15,19,20,26]
private noncomputable def box128 : List (Fin 30) := [2,6,11,14,19,24,28]
private noncomputable def box129 : List (Fin 30) := [3,6,9,13,18,25,28]
private noncomputable def box130 : List (Fin 30) := [2,4,13,17,21,25,27]
private noncomputable def box131 : List (Fin 30) := [2,9,12,15,18,24,26]
private noncomputable def box132 : List (Fin 30) := [2,8,13,15,20,22,26]
private noncomputable def box133 : List (Fin 30) := [2,9,11,15,19,22,27]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(120,box42),(210,box123),(60,box124),(30,box125),(30,box126),(90,box14),(90,box127),(30,box128),(90,box129),(30,box130),(60,box131),(30,box132),(30,box133)] [] 210
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box134 : List (Fin 30) := [4,7,9,11,14,20,25]
private noncomputable def pos26 := box134 :: pos24
private noncomputable def neg26 := box134 :: neg7
private noncomputable def mask26 := fullMask 1 box134 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box134 ||| a) eq24
private noncomputable def box135 : List (Fin 30) := [2,5,8,16,21,26,28]
private noncomputable def box136 : List (Fin 30) := [2,6,9,13,18,26,29]
private noncomputable def box137 : List (Fin 30) := [2,8,10,13,18,23,29]
private noncomputable def box138 : List (Fin 30) := [2,5,8,13,22,26,29]
private noncomputable def box139 : List (Fin 30) := [1,6,8,16,22,26,29]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(210,box42),(270,box134),(210,box14),(30,box135),(90,box136),(60,box137),(30,box138),(30,box139)] [(30,box4)] 210
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box140 : List (Fin 30) := [0,1,3,15,24,26,29]
private noncomputable def pos28 := box140 :: pos26
private noncomputable def neg28 := box140 :: neg7
private noncomputable def mask28 := fullMask 1 box140 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box140 ||| a) eq26
private noncomputable def box141 : List (Fin 30) := [5,8,12,14,18,20,25]
private noncomputable def box142 : List (Fin 30) := [5,8,11,15,18,20,25]
private noncomputable def box143 : List (Fin 30) := [2,7,10,15,18,23,28]
private noncomputable def box144 : List (Fin 30) := [4,7,10,12,19,23,27]
private noncomputable def box145 : List (Fin 30) := [4,7,9,13,17,23,28]
private noncomputable def box146 : List (Fin 30) := [5,7,10,14,17,21,27]
private noncomputable def box147 : List (Fin 30) := [4,6,9,14,18,22,28]
private noncomputable def box148 : List (Fin 30) := [6,9,11,13,17,20,26]
private noncomputable def box149 : List (Fin 30) := [6,7,10,14,19,22,25]
private noncomputable def box150 : List (Fin 30) := [4,7,11,14,20,22,25]
private noncomputable def box151 : List (Fin 30) := [4,8,9,13,18,23,27]
private noncomputable def box152 : List (Fin 30) := [4,8,12,14,17,22,25]
private noncomputable def box153 : List (Fin 30) := [2,8,11,17,19,21,27]
private noncomputable def box154 : List (Fin 30) := [2,6,10,18,20,23,27]
private noncomputable def box155 : List (Fin 30) := [2,9,11,13,20,23,27]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(210,box140),(30,box141),(30,box142),(60,box143),(30,box144),(30,box145),(30,box146),(60,box147),(120,box14),(60,box148),(60,box149),(60,box150),(60,box151),(30,box152),(60,box153),(30,box154),(60,box155)] [(60,box0),(60,box4)] 210
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box156 : List (Fin 30) := [1,4,9,12,17,22,29]
private noncomputable def pos30 := box156 :: pos28
private noncomputable def neg30 := box156 :: neg7
private noncomputable def mask30 := fullMask 1 box156 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box156 ||| a) eq28
private noncomputable def box157 : List (Fin 30) := [1,4,11,14,22,26,29]
private noncomputable def box158 : List (Fin 30) := [3,9,10,16,19,21,26]
private noncomputable def box159 : List (Fin 30) := [3,8,10,13,20,23,26]
private noncomputable def box160 : List (Fin 30) := [2,8,10,15,21,24,26]
private noncomputable def box161 : List (Fin 30) := [6,8,11,15,17,20,25]
private noncomputable def box162 : List (Fin 30) := [5,8,10,14,19,21,25]
private noncomputable def box163 : List (Fin 30) := [2,8,11,14,19,25,26]
private noncomputable def box164 : List (Fin 30) := [2,7,10,15,20,23,27]
private noncomputable def box165 : List (Fin 30) := [2,7,10,16,18,25,27]
private noncomputable def box166 : List (Fin 30) := [3,6,7,14,21,25,28]
private noncomputable def box167 : List (Fin 30) := [3,7,10,14,19,24,26]
private noncomputable def box168 : List (Fin 30) := [3,6,7,15,20,25,28]
private noncomputable def box169 : List (Fin 30) := [2,6,11,15,18,25,27]
private noncomputable def box170 : List (Fin 30) := [2,7,8,15,24,25,27]
private noncomputable def box171 : List (Fin 30) := [6,7,8,14,20,24,26]
private noncomputable def box172 : List (Fin 30) := [3,6,8,14,19,24,28]
private noncomputable def box173 : List (Fin 30) := [5,7,11,15,18,23,24]
private noncomputable def box174 : List (Fin 30) := [3,8,11,15,21,23,24]
private noncomputable def box175 : List (Fin 30) := [3,7,8,14,21,24,27]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(30,box157),(2490,box42),(20970,box156),(30,box158),(5520,box159),(1140,box160),(30,box161),(2220,box162),(3000,box15),(1650,box163),(15510,box14),(3210,box164),(2220,box165),(1290,box166),(6660,box167),(810,box168),(12510,box169),(270,box170),(2970,box171),(3390,box172),(3270,box173),(510,box174),(300,box175)] [] 21000
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box176 : List (Fin 30) := [1,4,7,8,22,26,29]
private noncomputable def pos32 := box176 :: pos30
private noncomputable def neg32 := box176 :: neg7
private noncomputable def mask32 : Nat := unionDigits% 30 1 1 mask16 [2,4,8,13,18,20,26] [1,7,10,13,17,21,25] [1,3,6,9,20,25,29] [1,5,7,10,17,23,29] [4,7,9,11,14,20,25] [0,1,3,15,24,26,29] [1,4,9,12,17,22,29] [1,4,7,8,22,26,29]
private theorem cached32 : fullMask 1 box176 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box176 ||| a) eq30).trans cached32
private noncomputable def box177 : List (Fin 30) := [3,10,12,15,18,20,25]
private noncomputable def box178 : List (Fin 30) := [3,9,13,15,18,20,25]
private noncomputable def box179 : List (Fin 30) := [2,7,11,17,20,24,25]
private noncomputable def box180 : List (Fin 30) := [2,11,13,15,17,24,25]
private noncomputable def box181 : List (Fin 30) := [2,10,13,16,17,23,25]
private noncomputable def box182 : List (Fin 30) := [2,8,11,15,20,24,25]
private noncomputable def box183 : List (Fin 30) := [2,6,11,13,19,24,28]
private noncomputable def box184 : List (Fin 30) := [3,6,10,14,18,23,27]
private noncomputable def box185 : List (Fin 30) := [6,9,11,15,17,20,24]
private noncomputable def box186 : List (Fin 30) := [2,9,13,14,19,23,25]
private noncomputable def box187 : List (Fin 30) := [2,9,13,15,18,20,27]
private noncomputable def box188 : List (Fin 30) := [3,10,11,13,17,21,27]
private noncomputable def box189 : List (Fin 30) := [5,10,11,13,18,21,24]
private noncomputable def box190 : List (Fin 30) := [2,8,10,13,18,24,28]
private noncomputable def box191 : List (Fin 30) := [2,9,11,13,17,23,28]
private noncomputable def box192 : List (Fin 30) := [2,6,11,14,17,25,28]
private noncomputable def box193 : List (Fin 30) := [2,8,11,13,18,25,27]
private noncomputable def box194 : List (Fin 30) := [5,10,12,13,17,20,25]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(240,box177),(60,box178),(360,box42),(2100,box176),(1890,box14),(150,box179),(270,box180),(150,box181),(450,box182),(30,box183),(1260,box184),(750,box185),(420,box186),(330,box187),(180,box188),(30,box189),(60,box190),(60,box191),(60,box192),(120,box193),(180,box194)] [(150,box0)] 2100
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box195 : List (Fin 30) := [1,6,8,15,20,23,26]
private noncomputable def pos34 := box195 :: pos32
private noncomputable def neg34 := box195 :: neg7
private noncomputable def mask34 := fullMask 1 box195 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box195 ||| a) eq32
private noncomputable def box196 : List (Fin 30) := [2,5,10,13,19,24,29]
private noncomputable def box197 : List (Fin 30) := [3,5,11,13,17,24,28]
private noncomputable def box198 : List (Fin 30) := [4,9,10,14,18,21,25]
private noncomputable def box199 : List (Fin 30) := [4,8,9,12,18,23,27]
private noncomputable def box200 : List (Fin 30) := [2,9,11,14,17,20,29]
private noncomputable def box201 : List (Fin 30) := [2,7,11,13,17,22,29]
private noncomputable def box202 : List (Fin 30) := [2,6,10,12,18,25,29]
private noncomputable def box203 : List (Fin 30) := [2,7,10,12,18,24,29]
private noncomputable def box204 : List (Fin 30) := [4,7,11,12,17,22,27]
private noncomputable def box205 : List (Fin 30) := [2,7,12,13,18,24,27]
private noncomputable def box206 : List (Fin 30) := [2,4,9,13,19,28,29]
private noncomputable def box207 : List (Fin 30) := [2,4,11,17,18,26,28]
private noncomputable def box208 : List (Fin 30) := [4,7,9,11,17,25,28]
private noncomputable def box209 : List (Fin 30) := [2,3,11,17,19,25,29]
private noncomputable def box210 : List (Fin 30) := [3,7,11,13,17,22,27]
private noncomputable def box211 : List (Fin 30) := [3,5,9,15,18,25,27]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(600,box196),(210,box197),(1200,box14),(1020,box42),(960,box198),(120,box199),(120,box200),(2070,box195),(240,box201),(390,box202),(150,box203),(120,box204),(120,box205),(270,box206),(90,box207),(540,box208),(120,box209),(660,box210),(90,box211)] [(90,box0)] 2100
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box212 : List (Fin 30) := [1,9,11,14,18,23,24]
private noncomputable def pos36 := box212 :: pos34
private noncomputable def neg36 := box212 :: neg7
private noncomputable def mask36 := fullMask 1 box212 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box212 ||| a) eq34
private noncomputable def box213 : List (Fin 30) := [3,6,8,13,18,24,28]
private noncomputable def box214 : List (Fin 30) := [3,6,11,13,20,22,26]
private noncomputable def box215 : List (Fin 30) := [3,7,11,14,17,22,26]
private noncomputable def box216 : List (Fin 30) := [3,6,10,15,19,22,26]
private noncomputable def box217 : List (Fin 30) := [2,6,10,13,20,25,27]
private noncomputable def box218 : List (Fin 30) := [2,4,8,15,20,25,29]
private noncomputable def box219 : List (Fin 30) := [3,6,8,10,18,27,29]
private noncomputable def box220 : List (Fin 30) := [3,6,8,12,16,25,29]
private noncomputable def box221 : List (Fin 30) := [3,7,9,15,17,22,27]
private noncomputable def box222 : List (Fin 30) := [1,6,7,17,21,26,29]
private noncomputable def box223 : List (Fin 30) := [1,5,7,17,22,26,29]
private noncomputable def box224 : List (Fin 30) := [4,7,8,11,17,26,28]
private noncomputable def box225 : List (Fin 30) := [4,7,10,13,17,22,26]
private noncomputable def box226 : List (Fin 30) := [2,6,7,17,22,26,27]
private noncomputable def box227 : List (Fin 30) := [3,7,11,13,15,25,27]
private noncomputable def box228 : List (Fin 30) := [1,6,12,15,22,24,27]
private noncomputable def box229 : List (Fin 30) := [2,3,7,15,23,27,29]
private noncomputable def box230 : List (Fin 30) := [4,6,11,14,15,23,27]
private noncomputable def box231 : List (Fin 30) := [1,5,8,14,23,26,29]
private noncomputable def box232 : List (Fin 30) := [3,7,11,13,17,23,26]
private noncomputable def box233 : List (Fin 30) := [3,6,7,15,20,23,28]
private noncomputable def box234 : List (Fin 30) := [3,5,7,13,20,26,28]
private noncomputable def box235 : List (Fin 30) := [3,6,8,12,21,25,27]
private noncomputable def box236 : List (Fin 30) := [3,7,8,15,19,23,27]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(210,box213),(330,box42),(2130,box212),(2400,box14),(90,box214),(60,box215),(300,box216),(990,box217),(1590,box218),(390,box219),(180,box220),(600,box221),(240,box222),(120,box223),(60,box224),(1050,box225),(120,box226),(60,box227),(60,box228),(30,box229),(30,box230),(180,box231),(300,box232),(30,box233),(30,box234),(90,box235),(30,box236)] [] 2730
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box237 : List (Fin 30) := [1,3,10,15,20,27,29]
private noncomputable def box238 : List (Fin 30) := [2,6,9,11,20,25,28]
private noncomputable def box239 : List (Fin 30) := [2,6,10,15,18,23,27]
private noncomputable def box240 : List (Fin 30) := [4,7,10,13,18,20,26]
private noncomputable def box241 : List (Fin 30) := [4,8,11,14,17,19,25]
private noncomputable def box242 : List (Fin 30) := [4,7,9,15,18,21,25]
private noncomputable def box243 : List (Fin 30) := [1,6,9,13,19,26,29]
private noncomputable def box244 : List (Fin 30) := [1,7,9,13,19,25,29]
private noncomputable def box245 : List (Fin 30) := [1,3,8,15,22,27,29]
private noncomputable def box246 : List (Fin 30) := [3,7,9,12,17,23,27]
private noncomputable def box247 : List (Fin 30) := [1,5,9,14,22,24,29]
private noncomputable def box248 : List (Fin 30) := [2,4,10,15,20,23,28]
private noncomputable def box249 : List (Fin 30) := [4,7,11,13,17,23,24]
private noncomputable def box250 : List (Fin 30) := [4,6,11,13,18,22,25]
private noncomputable def box251 : List (Fin 30) := [3,8,10,15,17,20,26]
private noncomputable def box252 : List (Fin 30) := [4,8,11,13,16,20,26]
private noncomputable def box253 : List (Fin 30) := [2,7,10,13,20,24,26]
private noncomputable def box254 : List (Fin 30) := [2,8,11,14,17,24,26]
private noncomputable def box255 : List (Fin 30) := [1,6,9,14,19,25,29]
private noncomputable def box256 : List (Fin 30) := [3,6,10,14,17,22,26]
private noncomputable def box257 : List (Fin 30) := [1,3,8,18,23,25,29]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(90,box42),(510,box14),(30,box237),(60,box238),(210,box239),(60,box240),(120,box241),(120,box242),(90,box243),(60,box244),(180,box245),(120,box246),(120,box247),(60,box248),(120,box249),(120,box250),(30,box15),(30,box251),(30,box252),(150,box253),(150,box254),(60,box255),(90,box256),(90,box257)] [] 630
private theorem checked38 : leaf38.checkCount tally 6 475020 mask36 pos36 neg7 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq36 checked38
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg7 := SignCertificate.splitExcludes box212 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg7 := SignCertificate.splitExcludes box195 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg7 := SignCertificate.splitExcludes box176 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg7 := SignCertificate.splitExcludes box156 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg7 := SignCertificate.splitExcludes box140 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg7 := SignCertificate.splitExcludes box134 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg7 := SignCertificate.splitExcludes box123 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg7 := SignCertificate.splitExcludes box111 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg7 := SignCertificate.splitExcludes box102 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg7 := SignCertificate.splitExcludes box90 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg7 := SignCertificate.splitExcludes box79 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg7 := SignCertificate.splitExcludes box62 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg7 := SignCertificate.splitExcludes box57 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg7 := SignCertificate.splitExcludes box49 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.splitExcludes box43 (by decide) ok10 ok9
private noncomputable def box258 : List (Fin 30) := [0,5,9,14,16,25,29]
private noncomputable def pos39 := box258 :: pos7
private noncomputable def neg39 := box258 :: neg0
private noncomputable def mask39 := fullMask 1 box258 ||| mask7
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box258 ||| a) eq7
private noncomputable def box259 : List (Fin 30) := [3,7,8,10,15,19,24]
private noncomputable def pos40 := box259 :: pos7
private noncomputable def neg40 := box259 :: neg39
private noncomputable def mask40 := fullMask 1 box259 ||| mask7
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box259 ||| a) eq7
private noncomputable def box260 : List (Fin 30) := [2,4,13,18,20,27,28]
private noncomputable def box261 : List (Fin 30) := [2,6,11,18,21,24,27]
private noncomputable def box262 : List (Fin 30) := [2,6,12,14,23,26,27]
private noncomputable def box263 : List (Fin 30) := [1,4,12,16,23,27,29]
private noncomputable def box264 : List (Fin 30) := [4,6,13,14,18,22,27]
private noncomputable def box265 : List (Fin 30) := [2,4,10,14,23,26,29]
private noncomputable def box266 : List (Fin 30) := [2,4,12,14,21,26,29]
private noncomputable def box267 : List (Fin 30) := [2,6,13,17,20,24,27]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(90,box258),(240,box259),(180,box14),(30,box260),(30,box261),(30,box262),(60,box263),(120,box15),(30,box264),(30,box265),(30,box266),(60,box267)] [(30,box0)] 210
private theorem checked41 : leaf41.checkCount tally 6 475020 mask7 pos7 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos7 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq7 checked41
private noncomputable def box268 : List (Fin 30) := [3,4,10,13,17,20,24]
private noncomputable def pos42 := box268 :: pos40
private noncomputable def neg42 := box268 :: neg39
private noncomputable def mask42 := fullMask 1 box268 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box268 ||| a) eq40
private noncomputable def box269 : List (Fin 30) := [2,8,10,17,19,25,27]
private noncomputable def box270 : List (Fin 30) := [6,8,9,12,20,23,27]
private noncomputable def box271 : List (Fin 30) := [5,7,9,14,19,22,27]
private noncomputable def box272 : List (Fin 30) := [2,6,8,15,23,26,28]
private noncomputable def box273 : List (Fin 30) := [2,6,12,17,21,23,27]
private noncomputable def box274 : List (Fin 30) := [2,7,12,17,21,22,27]
private noncomputable def box275 : List (Fin 30) := [2,6,12,14,22,26,27]
private noncomputable def box276 : List (Fin 30) := [2,7,11,15,21,24,27]
private noncomputable def box277 : List (Fin 30) := [2,6,7,14,22,27,29]
private noncomputable def box278 : List (Fin 30) := [6,8,12,14,15,23,27]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(30,box269),(930,box268),(570,box14),(750,box258),(30,box270),(60,box271),(270,box272),(30,box273),(30,box274),(120,box275),(270,box276),(90,box277),(450,box15),(60,box278)] [(90,box42)] 840
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box279 : List (Fin 30) := [1,3,10,12,18,21,28]
private noncomputable def pos44 := box279 :: pos42
private noncomputable def neg44 := box279 :: neg39
private noncomputable def mask44 := fullMask 1 box279 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box279 ||| a) eq42
private noncomputable def box280 : List (Fin 30) := [2,7,12,17,20,24,26]
private noncomputable def box281 : List (Fin 30) := [4,7,11,14,17,23,27]
private noncomputable def box282 : List (Fin 30) := [5,7,8,15,19,24,27]
private noncomputable def box283 : List (Fin 30) := [2,8,12,15,19,23,27]
private noncomputable def box284 : List (Fin 30) := [4,6,11,17,19,22,26]
private noncomputable def box285 : List (Fin 30) := [4,7,8,14,20,25,27]
private noncomputable def box286 : List (Fin 30) := [4,6,12,15,18,24,26]
private noncomputable def box287 : List (Fin 30) := [2,6,12,16,20,24,27]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(210,box258),(60,box280),(300,box279),(60,box281),(60,box282),(30,box283),(60,box284),(90,box15),(30,box285),(60,box286),(30,box287)] [(90,box4)] 210
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box288 : List (Fin 30) := [1,4,11,15,18,22,26]
private noncomputable def pos46 := box288 :: pos44
private noncomputable def neg46 := box288 :: neg39
private noncomputable def mask46 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,10,15,24,27] [1,6,10,13,16,20,25] [3,4,8,12,14,19,24] [0,3,14,16,22,24,27] [3,7,8,10,15,19,24] [3,4,10,13,17,20,24] [1,3,10,12,18,21,28] [1,4,11,15,18,22,26]
private theorem cached46 : fullMask 1 box288 ||| mask44 = mask46 := by decide +kernel
private theorem eq46 : fullUnion 1 pos46 = mask46 := (congrArg (fun a => fullMask 1 box288 ||| a) eq44).trans cached46
private noncomputable def box289 : List (Fin 30) := [3,7,8,13,19,27,28]
private noncomputable def box290 : List (Fin 30) := [5,8,10,17,20,21,25]
private noncomputable def box291 : List (Fin 30) := [3,6,10,14,21,24,27]
private noncomputable def box292 : List (Fin 30) := [3,7,9,14,21,24,27]
private noncomputable def box293 : List (Fin 30) := [3,7,10,14,20,23,27]
private noncomputable def box294 : List (Fin 30) := [2,8,10,12,19,24,29]
private noncomputable def box295 : List (Fin 30) := [2,8,12,13,21,25,27]
private noncomputable def box296 : List (Fin 30) := [3,6,9,13,20,24,28]
private noncomputable def box297 : List (Fin 30) := [2,7,8,13,23,24,29]
private noncomputable def box298 : List (Fin 30) := [4,8,10,12,16,24,28]
private noncomputable def box299 : List (Fin 30) := [4,7,8,13,20,23,28]
private noncomputable def box300 : List (Fin 30) := [2,8,10,14,18,25,28]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(1170,box288),(630,box14),(570,box258),(120,box289),(30,box290),(30,box291),(30,box292),(450,box293),(60,box294),(120,box295),(240,box296),(210,box297),(120,box121),(30,box298),(30,box299),(120,box300)] [(30,box42),(330,box4)] 840
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box301 : List (Fin 30) := [2,6,9,12,14,17,27]
private noncomputable def pos48 := box301 :: pos46
private noncomputable def neg48 := box301 :: neg39
private noncomputable def mask48 := fullMask 1 box301 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box301 ||| a) eq46
private noncomputable def box302 : List (Fin 30) := [3,4,8,17,22,24,29]
private noncomputable def box303 : List (Fin 30) := [3,4,7,19,21,25,29]
private noncomputable def box304 : List (Fin 30) := [4,7,10,17,20,21,26]
private noncomputable def box305 : List (Fin 30) := [4,7,10,15,21,23,25]
private noncomputable def box306 : List (Fin 30) := [3,7,11,17,21,23,25]
private noncomputable def box307 : List (Fin 30) := [3,4,15,18,19,24,28]
private noncomputable def box308 : List (Fin 30) := [1,4,13,20,23,24,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(180,box15),(120,box14),(90,box258),(30,box302),(270,box301),(60,box303),(30,box304),(30,box305),(30,box306),(30,box307),(30,box308)] [] 210
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box309 : List (Fin 30) := [3,4,7,9,14,17,29]
private noncomputable def pos50 := box309 :: pos48
private noncomputable def neg50 := box309 :: neg39
private noncomputable def mask50 := fullMask 1 box309 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box309 ||| a) eq48
private noncomputable def box310 : List (Fin 30) := [2,10,11,15,20,24,26]
private noncomputable def box311 : List (Fin 30) := [2,6,14,15,24,25,26]
private noncomputable def box312 : List (Fin 30) := [2,6,11,20,23,24,26]
private noncomputable def box313 : List (Fin 30) := [1,10,11,19,22,24,27]
private noncomputable def box314 : List (Fin 30) := [5,6,12,14,20,24,25]
private noncomputable def box315 : List (Fin 30) := [2,8,10,15,20,25,27]
private noncomputable def box316 : List (Fin 30) := [2,6,9,18,22,25,27]
private noncomputable def box317 : List (Fin 30) := [2,5,10,18,23,25,27]
private noncomputable def box318 : List (Fin 30) := [2,9,12,13,20,24,27]
private noncomputable def box319 : List (Fin 30) := [1,10,12,15,22,25,27]
private noncomputable def box320 : List (Fin 30) := [1,8,13,15,24,25,27]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(630,box309),(630,box14),(60,box310),(90,box311),(30,box312),(480,box15),(60,box313),(180,box314),(120,box315),(30,box316),(120,box317),(180,box318),(60,box319),(30,box320)] [] 630
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box321 : List (Fin 30) := [1,2,4,9,23,27,29]
private noncomputable def pos52 := box321 :: pos50
private noncomputable def neg52 := box321 :: neg39
private noncomputable def mask52 := fullMask 1 box321 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box321 ||| a) eq50
private noncomputable def box322 : List (Fin 30) := [3,8,11,14,20,22,26]
private noncomputable def box323 : List (Fin 30) := [6,7,10,16,18,22,25]
private noncomputable def box324 : List (Fin 30) := [6,8,12,13,18,20,26]
private noncomputable def box325 : List (Fin 30) := [3,8,13,15,18,23,25]
private noncomputable def box326 : List (Fin 30) := [3,8,10,15,18,25,26]
private noncomputable def box327 : List (Fin 30) := [3,7,11,15,18,24,26]
private noncomputable def box328 : List (Fin 30) := [7,10,12,14,16,20,25]
private noncomputable def box329 : List (Fin 30) := [6,10,13,15,17,20,24]
private noncomputable def box330 : List (Fin 30) := [7,8,11,14,17,21,25]
private noncomputable def box331 : List (Fin 30) := [6,8,10,14,17,23,25]
private noncomputable def box332 : List (Fin 30) := [3,9,12,14,20,22,25]
private noncomputable def box333 : List (Fin 30) := [3,10,13,14,17,22,26]
private noncomputable def box334 : List (Fin 30) := [6,7,13,15,18,22,24]
private noncomputable def box335 : List (Fin 30) := [6,9,11,15,17,20,25]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(420,box321),(150,box322),(420,box14),(60,box323),(60,box324),(30,box325),(30,box326),(150,box327),(60,box328),(60,box329),(60,box330),(90,box331),(30,box332),(30,box333),(90,box334),(60,box335)] [] 420
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box336 : List (Fin 30) := [2,4,8,13,20,23,27]
private noncomputable def pos54 := box336 :: pos52
private noncomputable def neg54 := box336 :: neg39
private noncomputable def mask54 := fullMask 1 box336 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box336 ||| a) eq52
private noncomputable def box337 : List (Fin 30) := [3,7,11,15,18,23,26]
private noncomputable def box338 : List (Fin 30) := [3,9,11,16,17,22,26]
private noncomputable def box339 : List (Fin 30) := [3,7,10,12,21,22,28]
private noncomputable def box340 : List (Fin 30) := [3,7,10,18,19,22,26]
private noncomputable def box341 : List (Fin 30) := [1,7,9,15,22,24,29]
private noncomputable def box342 : List (Fin 30) := [5,10,11,14,15,22,26]
private noncomputable def box343 : List (Fin 30) := [3,9,11,14,21,22,25]
private noncomputable def box344 : List (Fin 30) := [7,10,11,15,17,19,25]
private noncomputable def box345 : List (Fin 30) := [3,7,11,14,21,22,26]
private noncomputable def box346 : List (Fin 30) := [6,9,10,15,18,22,24]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(540,box14),(630,box336),(360,box337),(60,box338),(570,box258),(90,box339),(60,box340),(60,box341),(90,box15),(30,box342),(30,box343),(30,box344),(30,box345),(120,box346)] [] 630
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box347 : List (Fin 30) := [1,4,6,10,17,27,29]
private noncomputable def pos56 := box347 :: pos54
private noncomputable def neg56 := box347 :: neg39
private noncomputable def mask56 := fullMask 1 box347 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box347 ||| a) eq54
private noncomputable def box348 : List (Fin 30) := [5,7,11,13,20,23,24]
private noncomputable def box349 : List (Fin 30) := [2,7,12,14,21,24,26]
private noncomputable def box350 : List (Fin 30) := [3,7,13,14,20,22,25]
private noncomputable def box351 : List (Fin 30) := [3,8,9,13,16,24,28]
private noncomputable def box352 : List (Fin 30) := [2,8,13,17,18,24,25]
private noncomputable def box353 : List (Fin 30) := [4,8,11,15,18,21,24]
private noncomputable def box354 : List (Fin 30) := [2,9,12,15,19,24,25]
private noncomputable def box355 : List (Fin 30) := [3,7,10,15,18,24,26]
private noncomputable def box356 : List (Fin 30) := [3,8,14,15,18,23,24]
private noncomputable def box357 : List (Fin 30) := [2,7,9,14,22,23,28]
private noncomputable def box358 : List (Fin 30) := [3,8,9,15,20,23,26]
private noncomputable def box359 : List (Fin 30) := [2,7,11,16,18,24,27]
private noncomputable def box360 : List (Fin 30) := [6,7,11,16,19,20,24]
private noncomputable def box361 : List (Fin 30) := [3,8,11,14,18,24,25]
private noncomputable def box362 : List (Fin 30) := [7,8,11,15,16,21,24]
private noncomputable def box363 : List (Fin 30) := [2,8,11,15,20,23,26]
private noncomputable def box364 : List (Fin 30) := [3,9,11,13,18,22,26]
private noncomputable def box365 : List (Fin 30) := [2,9,13,15,20,22,25]
private noncomputable def box366 : List (Fin 30) := [4,7,9,14,17,24,26]
private noncomputable def box367 : List (Fin 30) := [5,7,9,13,18,23,26]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(3570,box15),(15330,box14),(900,box258),(18000,box347),(630,box348),(2220,box349),(6180,box350),(300,box351),(840,box352),(840,box353),(4020,box354),(1350,box355),(2460,box356),(3270,box357),(2070,box358),(900,box359),(960,box360),(3810,box361),(510,box362),(4500,box363),(2730,box364),(3150,box365),(60,box366),(2400,box367)] [] 18900
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box368 : List (Fin 30) := [1,7,10,13,18,23,27]
private noncomputable def pos58 := box368 :: pos56
private noncomputable def neg58 := box368 :: neg39
private noncomputable def mask58 := fullMask 1 box368 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box368 ||| a) eq56
private noncomputable def box369 : List (Fin 30) := [2,4,12,17,20,24,28]
private noncomputable def box370 : List (Fin 30) := [2,4,8,17,20,25,29]
private noncomputable def box371 : List (Fin 30) := [3,7,11,15,17,22,26]
private noncomputable def box372 : List (Fin 30) := [3,6,11,15,19,22,26]
private noncomputable def box373 : List (Fin 30) := [4,8,9,12,20,22,26]
private noncomputable def box374 : List (Fin 30) := [2,6,9,14,20,24,28]
private noncomputable def box375 : List (Fin 30) := [2,6,8,16,20,24,28]
private noncomputable def box376 : List (Fin 30) := [3,8,12,15,19,21,24]
private noncomputable def box377 : List (Fin 30) := [4,8,11,14,18,21,24]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(90,box369),(60,box370),(210,box368),(150,box258),(60,box14),(30,box371),(150,box372),(30,box373),(30,box374),(30,box375),(30,box376),(30,box377)] [] 210
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box378 : List (Fin 30) := [4,6,8,13,15,20,26]
private noncomputable def pos60 := box378 :: pos58
private noncomputable def neg60 := box378 :: neg39
private noncomputable def mask60 := fullMask 1 box378 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box378 ||| a) eq58
private noncomputable def box379 : List (Fin 30) := [1,5,12,14,22,23,29]
private noncomputable def box380 : List (Fin 30) := [4,7,9,12,17,22,27]
private noncomputable def box381 : List (Fin 30) := [2,9,10,14,21,22,27]
private noncomputable def box382 : List (Fin 30) := [2,8,11,17,21,23,24]
private noncomputable def box383 : List (Fin 30) := [2,9,11,17,20,22,24]
private noncomputable def box384 : List (Fin 30) := [1,3,12,19,23,25,28]
private noncomputable def box385 : List (Fin 30) := [1,3,9,18,21,26,29]
private noncomputable def box386 : List (Fin 30) := [1,3,8,18,23,26,29]
private noncomputable def box387 : List (Fin 30) := [1,3,10,16,24,25,29]
private noncomputable def box388 : List (Fin 30) := [1,3,10,14,24,27,29]
private noncomputable def box389 : List (Fin 30) := [2,7,9,12,19,23,29]
private noncomputable def box390 : List (Fin 30) := [2,7,11,14,18,24,27]
private noncomputable def box391 : List (Fin 30) := [2,7,11,16,18,22,27]
private noncomputable def box392 : List (Fin 30) := [2,7,11,12,21,23,28]
private noncomputable def box393 : List (Fin 30) := [3,7,11,15,20,22,24]
private noncomputable def box394 : List (Fin 30) := [3,7,10,13,18,23,27]
private noncomputable def box395 : List (Fin 30) := [1,7,10,17,22,25,27]
private noncomputable def box396 : List (Fin 30) := [3,7,10,16,21,23,24]
private noncomputable def box397 : List (Fin 30) := [1,4,10,18,23,25,28]
private noncomputable def box398 : List (Fin 30) := [2,10,11,15,19,22,25]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(90,box379),(240,box380),(1920,box378),(1800,box14),(1230,box258),(150,box381),(450,box382),(420,box383),(270,box384),(270,box385),(330,box386),(120,box387),(450,box388),(30,box389),(600,box390),(360,box391),(90,box392),(180,box393),(600,box394),(120,box395),(300,box396),(360,box397),(420,box398)] [] 2520
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box399 : List (Fin 30) := [1,10,13,15,19,22,25]
private noncomputable def box400 : List (Fin 30) := [2,4,7,13,19,27,29]
private noncomputable def box401 : List (Fin 30) := [0,7,8,15,24,25,29]
private noncomputable def box402 : List (Fin 30) := [5,6,10,12,17,21,27]
private noncomputable def box403 : List (Fin 30) := [6,8,11,12,20,21,22]
private noncomputable def box404 : List (Fin 30) := [3,9,11,12,18,21,25]
private noncomputable def box405 : List (Fin 30) := [1,3,8,18,23,26,28]
private noncomputable def box406 : List (Fin 30) := [1,4,9,11,23,27,29]
private noncomputable def box407 : List (Fin 30) := [1,3,9,17,22,26,28]
private noncomputable def box408 : List (Fin 30) := [1,3,8,16,20,26,29]
private noncomputable def box409 : List (Fin 30) := [3,5,7,17,22,24,26]
private noncomputable def box410 : List (Fin 30) := [3,4,14,15,20,23,26]
private noncomputable def box411 : List (Fin 30) := [3,6,7,15,22,24,26]
private noncomputable def box412 : List (Fin 30) := [2,7,12,15,17,20,27]
private noncomputable def box413 : List (Fin 30) := [2,8,12,17,18,20,24]
private noncomputable def box414 : List (Fin 30) := [4,7,10,13,19,20,26]
private noncomputable def box415 : List (Fin 30) := [4,8,11,13,17,21,23]
private noncomputable def box416 : List (Fin 30) := [4,7,10,15,18,20,24]
private noncomputable def box417 : List (Fin 30) := [2,6,11,14,19,24,26]
private noncomputable def box418 : List (Fin 30) := [2,5,9,10,21,24,29]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(9900,box399),(4260,box400),(510,box401),(3900,box402),(1050,box403),(2790,box404),(14340,box405),(2280,box406),(20610,box258),(6780,box407),(510,box408),(3180,box409),(930,box410),(4380,box411),(11400,box412),(1140,box413),(3390,box414),(16260,box415),(6690,box416),(12690,box14),(12270,box417),(5640,box418)] [] 33810
private theorem checked62 : leaf62.checkCount tally 6 475020 mask60 pos60 neg39 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg39 := SignCertificate.splitExcludes box378 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg39 := SignCertificate.splitExcludes box368 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg39 := SignCertificate.splitExcludes box347 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg39 := SignCertificate.splitExcludes box336 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg39 := SignCertificate.splitExcludes box321 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg39 := SignCertificate.splitExcludes box309 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg39 := SignCertificate.splitExcludes box301 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg39 := SignCertificate.splitExcludes box288 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg39 := SignCertificate.splitExcludes box279 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg39 := SignCertificate.splitExcludes box268 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos7 neg39 := SignCertificate.splitExcludes box259 (by decide) ok42 ok41
private noncomputable def box419 : List (Fin 30) := [1,2,8,13,17,25,29]
private noncomputable def pos63 := box419 :: pos39
private noncomputable def neg63 := box419 :: neg0
private noncomputable def mask63 := fullMask 1 box419 ||| mask39
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box419 ||| a) eq39
private noncomputable def box420 : List (Fin 30) := [5,7,11,14,17,22,26]
private noncomputable def box421 : List (Fin 30) := [6,9,10,15,20,23,24]
private noncomputable def box422 : List (Fin 30) := [5,8,10,16,21,23,24]
private noncomputable def box423 : List (Fin 30) := [3,6,10,14,20,24,27]
private noncomputable def box424 : List (Fin 30) := [3,6,11,15,19,23,27]
private noncomputable def box425 : List (Fin 30) := [3,7,10,16,20,23,26]
private noncomputable def box426 : List (Fin 30) := [3,6,11,19,21,22,26]
private noncomputable def box427 : List (Fin 30) := [4,7,9,11,20,24,28]
private noncomputable def box428 : List (Fin 30) := [4,7,11,12,22,24,26]
private noncomputable def box429 : List (Fin 30) := [4,6,9,14,20,23,27]
private noncomputable def box430 : List (Fin 30) := [4,7,9,14,22,23,26]
private noncomputable def box431 : List (Fin 30) := [4,6,10,12,18,24,28]
private noncomputable def box432 : List (Fin 30) := [4,10,12,15,18,23,24]
private noncomputable def box433 : List (Fin 30) := [3,7,11,14,18,23,27]
private noncomputable def box434 : List (Fin 30) := [4,6,9,15,18,24,27]
private noncomputable def box435 : List (Fin 30) := [3,9,10,15,20,22,26]
private noncomputable def box436 : List (Fin 30) := [4,6,10,14,20,22,27]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(750,box14),(30,box420),(840,box419),(150,box421),(60,box422),(30,box423),(60,box424),(30,box425),(30,box426),(60,box427),(30,box428),(60,box429),(90,box15),(150,box430),(30,box431),(30,box432),(210,box433),(120,box434),(330,box327),(150,box435),(360,box436)] [] 840
private theorem checked64 : leaf64.checkCount tally 6 475020 mask39 pos39 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos39 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq39 checked64
private noncomputable def box437 : List (Fin 30) := [4,6,8,10,14,15,25]
private noncomputable def pos65 := box437 :: pos63
private noncomputable def neg65 := box437 :: neg0
private noncomputable def mask65 := fullMask 1 box437 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box437 ||| a) eq63
private noncomputable def box438 : List (Fin 30) := [2,3,13,17,22,26,29]
private noncomputable def box439 : List (Fin 30) := [2,7,9,13,20,24,29]
private noncomputable def box440 : List (Fin 30) := [2,7,9,17,23,24,27]
private noncomputable def box441 : List (Fin 30) := [1,3,17,20,22,27,29]
private noncomputable def box442 : List (Fin 30) := [2,7,11,15,20,24,27]
private noncomputable def box443 : List (Fin 30) := [3,7,11,13,18,24,27]
private noncomputable def box444 : List (Fin 30) := [2,7,12,18,19,24,26]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box437),(60,box438),(120,box15),(60,box439),(30,box440),(90,box441),(30,box442),(60,box443),(30,box444)] [] 210
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box445 : List (Fin 30) := [1,4,9,15,17,20,27]
private noncomputable def pos67 := box445 :: pos65
private noncomputable def neg67 := box445 :: neg0
private noncomputable def mask67 : Nat := unionDigits% 30 1 1 seedMask [2,4,7,10,15,24,27] [1,6,10,13,16,20,25] [3,4,8,12,14,19,24] [0,3,14,16,22,24,27] [0,5,9,14,16,25,29] [1,2,8,13,17,25,29] [4,6,8,10,14,15,25] [1,4,9,15,17,20,27]
private theorem cached67 : fullMask 1 box445 ||| mask65 = mask67 := by decide +kernel
private theorem eq67 : fullUnion 1 pos67 = mask67 := (congrArg (fun a => fullMask 1 box445 ||| a) eq65).trans cached67
private noncomputable def box446 : List (Fin 30) := [3,7,12,14,21,24,25]
private noncomputable def box447 : List (Fin 30) := [3,6,9,13,16,26,29]
private noncomputable def box448 : List (Fin 30) := [3,6,8,12,21,24,29]
private noncomputable def box449 : List (Fin 30) := [3,7,8,13,19,23,29]
private noncomputable def box450 : List (Fin 30) := [2,6,8,14,22,24,29]
private noncomputable def box451 : List (Fin 30) := [2,6,11,13,19,26,28]
private noncomputable def box452 : List (Fin 30) := [2,6,10,13,21,25,28]
private noncomputable def box453 : List (Fin 30) := [2,7,11,13,19,22,29]
private noncomputable def box454 : List (Fin 30) := [2,7,9,14,19,23,29]
private noncomputable def box455 : List (Fin 30) := [2,7,11,14,16,25,29]
private noncomputable def box456 : List (Fin 30) := [3,6,10,13,18,24,28]
private noncomputable def box457 : List (Fin 30) := [3,5,10,13,18,24,29]
private noncomputable def box458 : List (Fin 30) := [2,7,10,13,17,26,29]
private noncomputable def box459 : List (Fin 30) := [2,8,10,14,18,24,28]
private noncomputable def box460 : List (Fin 30) := [3,6,10,11,19,25,29]
private noncomputable def box461 : List (Fin 30) := [5,7,10,13,19,22,26]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(3390,box14),(2730,box446),(630,box447),(7200,box445),(180,box448),(390,box449),(2130,box450),(3570,box15),(150,box451),(1050,box452),(480,box453),(30,box454),(1380,box455),(1440,box456),(210,box457),(150,box458),(30,box459),(720,box460),(1800,box461)] [(660,box0)] 6300
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box462 : List (Fin 30) := [1,7,8,10,18,23,27]
private noncomputable def pos69 := box462 :: pos67
private noncomputable def neg69 := box462 :: neg0
private noncomputable def mask69 := fullMask 1 box462 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box462 ||| a) eq67
private noncomputable def box463 : List (Fin 30) := [3,6,12,14,19,24,26]
private noncomputable def box464 : List (Fin 30) := [3,6,11,14,20,24,26]
private noncomputable def box465 : List (Fin 30) := [4,6,14,15,18,24,25]
private noncomputable def box466 : List (Fin 30) := [4,9,13,14,17,21,25]
private noncomputable def box467 : List (Fin 30) := [2,4,9,17,21,25,29]
private noncomputable def box468 : List (Fin 30) := [2,4,11,15,20,25,29]
private noncomputable def box469 : List (Fin 30) := [3,9,12,14,17,22,26]
private noncomputable def box470 : List (Fin 30) := [2,4,9,15,23,25,29]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(270,box462),(270,box14),(30,box463),(90,box464),(30,box465),(30,box466),(30,box467),(60,box468),(90,box469),(60,box470)] [(60,box0)] 210
private theorem checked70 : leaf70.checkCount tally 6 475020 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box471 : List (Fin 30) := [2,6,7,10,19,20,24]
private noncomputable def pos71 := box471 :: pos69
private noncomputable def neg71 := box471 :: neg0
private noncomputable def mask71 := fullMask 1 box471 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box471 ||| a) eq69
private noncomputable def box472 : List (Fin 30) := [1,4,13,15,22,27,29]
private noncomputable def box473 : List (Fin 30) := [3,8,12,14,17,23,26]
private noncomputable def box474 : List (Fin 30) := [1,8,12,14,18,27,29]
private noncomputable def box475 : List (Fin 30) := [1,4,9,17,25,27,29]
private noncomputable def box476 : List (Fin 30) := [3,8,9,15,17,26,27]
private noncomputable def box477 : List (Fin 30) := [1,8,13,15,18,25,29]
private noncomputable def box478 : List (Fin 30) := [4,9,12,13,15,23,27]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(300,box471),(150,box15),(210,box14),(60,box472),(60,box473),(30,box474),(90,box475),(60,box476),(30,box477),(60,box478)] [(150,box0)] 210
private theorem checked72 : leaf72.checkCount tally 6 475020 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box479 : List (Fin 30) := [2,4,7,10,15,20,29]
private noncomputable def pos73 := box479 :: pos71
private noncomputable def neg73 := box479 :: neg0
private noncomputable def mask73 := fullMask 1 box479 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box479 ||| a) eq71
private noncomputable def box480 : List (Fin 30) := [3,6,9,14,21,24,27]
private noncomputable def box481 : List (Fin 30) := [3,8,10,13,17,25,27]
private noncomputable def box482 : List (Fin 30) := [4,6,13,17,18,22,25]
private noncomputable def box483 : List (Fin 30) := [5,6,13,14,18,24,25]
private noncomputable def box484 : List (Fin 30) := [1,8,11,17,24,25,27]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(210,box479),(210,box14),(150,box15),(90,box480),(60,box469),(60,box481),(30,box482),(30,box483),(60,box484)] [] 210
private theorem checked74 : leaf74.checkCount tally 6 475020 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box485 : List (Fin 30) := [1,2,6,10,23,27,29]
private noncomputable def pos75 := box485 :: pos73
private noncomputable def neg75 := box485 :: neg0
private noncomputable def mask75 := fullMask 1 box485 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box485 ||| a) eq73
private noncomputable def box486 : List (Fin 30) := [3,7,11,15,18,22,26]
private noncomputable def box487 : List (Fin 30) := [5,8,11,14,18,20,25]
private noncomputable def box488 : List (Fin 30) := [4,8,9,14,17,25,26]
private noncomputable def box489 : List (Fin 30) := [3,9,12,14,17,24,25]
private noncomputable def box490 : List (Fin 30) := [4,8,13,17,18,20,24]
private noncomputable def box491 : List (Fin 30) := [3,9,11,15,18,22,25]
private noncomputable def box492 : List (Fin 30) := [4,8,11,13,17,22,26]
private noncomputable def box493 : List (Fin 30) := [5,7,9,14,18,22,26]
private noncomputable def box494 : List (Fin 30) := [3,8,13,15,18,20,26]
private noncomputable def box495 : List (Fin 30) := [4,7,11,15,20,22,24]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(210,box485),(210,box14),(30,box486),(30,box487),(60,box488),(90,box489),(30,box490),(30,box491),(30,box492),(30,box493),(60,box494),(90,box495)] [] 210
private theorem checked76 : leaf76.checkCount tally 6 475020 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box496 : List (Fin 30) := [2,7,9,13,14,23,24]
private noncomputable def pos77 := box496 :: pos75
private noncomputable def neg77 := box496 :: neg0
private noncomputable def mask77 := fullMask 1 box496 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box496 ||| a) eq75
private noncomputable def box497 : List (Fin 30) := [3,4,8,15,20,25,29]
private noncomputable def box498 : List (Fin 30) := [3,6,10,15,18,22,27]
private noncomputable def box499 : List (Fin 30) := [1,5,10,17,20,26,29]
private noncomputable def box500 : List (Fin 30) := [3,4,11,17,20,25,27]
private noncomputable def box501 : List (Fin 30) := [4,6,8,14,18,25,27]
private noncomputable def box502 : List (Fin 30) := [1,6,11,17,18,26,29]
private noncomputable def box503 : List (Fin 30) := [1,4,10,17,22,26,29]
private noncomputable def box504 : List (Fin 30) := [1,4,11,16,22,26,29]
private noncomputable def box505 : List (Fin 30) := [3,8,10,15,19,20,27]
private noncomputable def box506 : List (Fin 30) := [4,8,10,15,16,20,27]
private noncomputable def box507 : List (Fin 30) := [3,6,8,11,20,25,29]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(210,box14),(60,box15),(30,box497),(210,box496),(90,box498),(30,box499),(30,box500),(30,box501),(30,box502),(30,box503),(60,box504),(30,box505),(30,box506),(30,box507)] [] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box508 : List (Fin 30) := [1,4,9,15,20,23,27]
private noncomputable def pos79 := box508 :: pos77
private noncomputable def neg79 := box508 :: neg0
private noncomputable def mask79 := fullMask 1 box508 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box508 ||| a) eq77
private noncomputable def box509 : List (Fin 30) := [2,6,9,13,18,25,29]
private noncomputable def box510 : List (Fin 30) := [6,7,10,13,17,24,25]
private noncomputable def box511 : List (Fin 30) := [3,6,8,12,17,26,29]
private noncomputable def box512 : List (Fin 30) := [2,6,8,14,21,25,28]
private noncomputable def box513 : List (Fin 30) := [2,7,8,14,20,25,28]
private noncomputable def box514 : List (Fin 30) := [2,7,8,13,21,26,28]
private noncomputable def box515 : List (Fin 30) := [3,8,11,14,18,22,25]
private noncomputable def box516 : List (Fin 30) := [3,7,10,13,19,24,26]
private noncomputable def box517 : List (Fin 30) := [3,7,11,13,19,22,26]
private noncomputable def box518 : List (Fin 30) := [3,6,11,13,17,24,27]
private noncomputable def box519 : List (Fin 30) := [5,7,10,11,17,24,27]
private noncomputable def box520 : List (Fin 30) := [2,6,11,14,17,23,29]
private noncomputable def box521 : List (Fin 30) := [2,5,7,14,22,26,29]
private noncomputable def box522 : List (Fin 30) := [3,8,10,14,18,22,26]
private noncomputable def box523 : List (Fin 30) := [2,7,10,14,16,25,29]
private noncomputable def box524 : List (Fin 30) := [2,6,10,13,18,24,29]
private noncomputable def box525 : List (Fin 30) := [2,7,11,17,20,22,26]
private noncomputable def box526 : List (Fin 30) := [2,7,8,12,21,25,29]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(120,box509),(270,box15),(1110,box14),(1260,box508),(150,box371),(330,box510),(180,box511),(30,box512),(90,box513),(30,box514),(360,box515),(150,box516),(120,box517),(90,box518),(30,box519),(210,box520),(120,box521),(210,box522),(240,box523),(300,box524),(30,box525),(90,box526)] [(120,box0)] 1260
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box527 : List (Fin 30) := [3,7,9,13,14,19,25]
private noncomputable def pos81 := box527 :: pos79
private noncomputable def neg81 := box527 :: neg0
private noncomputable def mask81 := fullMask 1 box527 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box527 ||| a) eq79
private noncomputable def box528 : List (Fin 30) := [2,5,11,15,18,24,28]
private noncomputable def box529 : List (Fin 30) := [1,6,11,16,20,23,29]
private noncomputable def box530 : List (Fin 30) := [1,6,9,18,21,24,29]
private noncomputable def box531 : List (Fin 30) := [2,6,8,15,18,24,29]
private noncomputable def box532 : List (Fin 30) := [2,4,8,17,22,24,29]
private noncomputable def box533 : List (Fin 30) := [4,7,10,12,17,23,26]
private noncomputable def box534 : List (Fin 30) := [1,4,11,14,23,27,29]
private noncomputable def box535 : List (Fin 30) := [1,4,9,17,22,27,29]
private noncomputable def box536 : List (Fin 30) := [1,4,10,16,21,27,29]
private noncomputable def box537 : List (Fin 30) := [4,5,10,15,17,23,27]
private noncomputable def box538 : List (Fin 30) := [2,6,11,17,19,24,26]
private noncomputable def box539 : List (Fin 30) := [2,6,10,15,20,24,27]
private noncomputable def box540 : List (Fin 30) := [1,6,11,17,24,25,27]
private noncomputable def box541 : List (Fin 30) := [4,6,8,15,17,24,27]
private noncomputable def box542 : List (Fin 30) := [1,4,11,18,22,27,28]
private noncomputable def box543 : List (Fin 30) := [2,6,11,15,17,23,28]
private noncomputable def box544 : List (Fin 30) := [2,4,7,15,23,26,29]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(60,box528),(60,box529),(1470,box527),(1260,box14),(930,box15),(30,box530),(390,box531),(90,box532),(210,box533),(30,box534),(600,box535),(180,box536),(150,box537),(150,box538),(600,box539),(90,box540),(60,box541),(60,box542),(90,box543),(90,box544)] [(300,box0)] 1470
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box545 : List (Fin 30) := [3,6,11,13,15,20,24]
private noncomputable def pos83 := box545 :: pos81
private noncomputable def neg83 := box545 :: neg0
private noncomputable def mask83 : Nat := unionDigits% 30 1 1 mask67 [1,7,8,10,18,23,27] [2,6,7,10,19,20,24] [2,4,7,10,15,20,29] [1,2,6,10,23,27,29] [2,7,9,13,14,23,24] [1,4,9,15,20,23,27] [3,7,9,13,14,19,25] [3,6,11,13,15,20,24]
private theorem cached83 : fullMask 1 box545 ||| mask81 = mask83 := by decide +kernel
private theorem eq83 : fullUnion 1 pos83 = mask83 := (congrArg (fun a => fullMask 1 box545 ||| a) eq81).trans cached83
private noncomputable def box546 : List (Fin 30) := [2,5,7,12,22,26,29]
private noncomputable def box547 : List (Fin 30) := [1,6,9,13,21,26,29]
private noncomputable def box548 : List (Fin 30) := [1,6,9,17,22,25,28]
private noncomputable def box549 : List (Fin 30) := [4,7,9,10,19,24,28]
private noncomputable def box550 : List (Fin 30) := [2,8,10,15,18,22,27]
private noncomputable def box551 : List (Fin 30) := [1,4,10,15,22,26,29]
private noncomputable def box552 : List (Fin 30) := [1,4,9,17,23,25,29]
private noncomputable def box553 : List (Fin 30) := [1,4,8,16,23,27,29]
private noncomputable def box554 : List (Fin 30) := [2,8,10,14,17,25,27]
private noncomputable def box555 : List (Fin 30) := [2,6,10,14,18,23,28]
private noncomputable def box556 : List (Fin 30) := [2,7,10,13,17,24,28]
private noncomputable def box557 : List (Fin 30) := [2,7,9,14,18,24,28]
private noncomputable def box558 : List (Fin 30) := [2,7,10,14,18,25,27]
private noncomputable def box559 : List (Fin 30) := [3,5,8,14,22,24,27]
private noncomputable def box560 : List (Fin 30) := [4,7,8,14,20,22,26]
private noncomputable def box561 : List (Fin 30) := [3,7,8,14,19,23,27]
private noncomputable def box562 : List (Fin 30) := [3,7,9,14,21,22,26]
private noncomputable def box563 : List (Fin 30) := [5,7,8,12,17,24,27]
private noncomputable def box564 : List (Fin 30) := [1,8,10,13,18,26,29]
private noncomputable def box565 : List (Fin 30) := [1,6,8,17,22,24,29]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(1200,box546),(2160,box547),(90,box548),(3270,box15),(16140,box545),(690,box549),(17160,box14),(5670,box550),(480,box551),(14040,box552),(150,box553),(2550,box554),(390,box555),(270,box556),(720,box557),(8520,box558),(90,box559),(3960,box560),(1470,box561),(1620,box562),(870,box563),(750,box564),(540,box565)] [] 19320
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box566 : List (Fin 30) := [3,4,9,13,18,23,27]
private noncomputable def pos85 := box566 :: pos83
private noncomputable def neg85 := box566 :: neg0
private noncomputable def mask85 := fullMask 1 box566 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box566 ||| a) eq83
private noncomputable def box567 : List (Fin 30) := [1,7,10,13,20,24,29]
private noncomputable def box568 : List (Fin 30) := [4,6,9,15,17,22,26]
private noncomputable def box569 : List (Fin 30) := [2,6,10,15,19,25,26]
private noncomputable def box570 : List (Fin 30) := [1,6,10,14,19,25,29]
private noncomputable def box571 : List (Fin 30) := [3,7,11,14,18,22,25]
private noncomputable def box572 : List (Fin 30) := [2,7,11,15,17,22,27]
private noncomputable def box573 : List (Fin 30) := [2,6,8,14,17,24,29]
private noncomputable def box574 : List (Fin 30) := [1,5,9,14,22,25,29]
private noncomputable def box575 : List (Fin 30) := [2,8,11,15,17,23,26]
private noncomputable def box576 : List (Fin 30) := [1,8,10,14,20,24,28]
private noncomputable def box577 : List (Fin 30) := [1,7,10,12,20,25,29]
private noncomputable def box578 : List (Fin 30) := [4,6,8,15,17,24,26]
private noncomputable def box579 : List (Fin 30) := [1,6,8,16,20,25,29]
private noncomputable def box580 : List (Fin 30) := [2,6,10,14,21,24,26]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(30,box15),(180,box14),(150,box566),(60,box567),(30,box568),(30,box569),(30,box570),(60,box571),(60,box572),(30,box573),(30,box574),(60,box575),(30,box576),(30,box577),(30,box578),(30,box579),(30,box580)] [] 210
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box581 : List (Fin 30) := [1,9,10,12,21,25,27]
private noncomputable def box582 : List (Fin 30) := [2,4,8,9,24,27,29]
private noncomputable def box583 : List (Fin 30) := [0,7,8,13,24,27,29]
private noncomputable def box584 : List (Fin 30) := [0,7,10,14,21,26,29]
private noncomputable def box585 : List (Fin 30) := [3,5,12,15,18,22,25]
private noncomputable def box586 : List (Fin 30) := [4,5,12,14,17,19,27]
private noncomputable def box587 : List (Fin 30) := [4,5,11,15,18,21,25]
private noncomputable def box588 : List (Fin 30) := [4,5,11,14,18,22,25]
private noncomputable def box589 : List (Fin 30) := [0,3,10,16,24,27,29]
private noncomputable def box590 : List (Fin 30) := [1,3,6,17,22,27,29]
private noncomputable def box591 : List (Fin 30) := [1,7,10,13,18,24,28]
private noncomputable def box592 : List (Fin 30) := [3,7,8,12,15,24,28]
private noncomputable def box593 : List (Fin 30) := [2,7,11,13,20,24,25]
private noncomputable def box594 : List (Fin 30) := [2,7,10,14,19,24,25]
private noncomputable def box595 : List (Fin 30) := [2,6,13,15,17,23,25]
private noncomputable def box596 : List (Fin 30) := [2,7,11,15,19,21,25]
private noncomputable def box597 : List (Fin 30) := [3,9,11,15,17,20,23]
private noncomputable def box598 : List (Fin 30) := [3,8,10,13,18,20,26]
private noncomputable def box599 : List (Fin 30) := [4,6,10,13,18,20,26]
private noncomputable def box600 : List (Fin 30) := [4,7,9,15,18,22,23]
private noncomputable def box601 : List (Fin 30) := [1,4,9,14,22,24,29]
private noncomputable def box602 : List (Fin 30) := [1,6,11,16,22,23,26]
private noncomputable def box603 : List (Fin 30) := [1,9,11,14,19,22,26]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(30,box581),(390,box582),(180,box583),(120,box584),(30,box585),(180,box586),(60,box587),(120,box588),(30,box589),(240,box590),(720,box14),(240,box591),(90,box592),(30,box593),(150,box594),(360,box595),(120,box596),(270,box597),(390,box598),(90,box599),(120,box600),(90,box601),(300,box602),(150,box603)] [] 1050
private theorem checked87 : leaf87.checkCount tally 6 475020 mask85 pos85 neg0 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq85 checked87
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg0 := SignCertificate.splitExcludes box566 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg0 := SignCertificate.splitExcludes box545 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg0 := SignCertificate.splitExcludes box527 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg0 := SignCertificate.splitExcludes box508 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos75 neg0 := SignCertificate.splitExcludes box496 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg0 := SignCertificate.splitExcludes box485 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 29 6 pos71 neg0 := SignCertificate.splitExcludes box479 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 29 6 pos69 neg0 := SignCertificate.splitExcludes box471 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg0 := SignCertificate.splitExcludes box462 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg0 := SignCertificate.splitExcludes box445 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg0 := SignCertificate.splitExcludes box437 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos39 neg0 := SignCertificate.splitExcludes box419 (by decide) ok65 ok64
private theorem ok39 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box258 (by decide) ok63 ok40
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box42 (by decide) ok39 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box32 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box604 : List (Fin 30) := [3,4,8,11,14,18,26]
private noncomputable def pos88 := box604 :: pos0
private noncomputable def neg88 := box604 :: seedNeg
private noncomputable def mask88 := fullMask 1 box604 ||| mask0
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box604 ||| a) eq0
private noncomputable def box605 : List (Fin 30) := [2,9,12,14,20,24,27]
private noncomputable def box606 : List (Fin 30) := [2,10,13,21,22,24,25]
private noncomputable def box607 : List (Fin 30) := [1,9,10,17,20,25,29]
private noncomputable def box608 : List (Fin 30) := [2,7,10,17,23,24,27]
private noncomputable def box609 : List (Fin 30) := [2,8,10,15,22,25,27]
private noncomputable def box610 : List (Fin 30) := [2,7,9,14,22,23,29]
private noncomputable def box611 : List (Fin 30) := [1,6,10,15,24,26,29]
private noncomputable def box612 : List (Fin 30) := [1,7,9,20,22,25,29]
private noncomputable def box613 : List (Fin 30) := [1,6,10,17,23,25,29]
private noncomputable def box614 : List (Fin 30) := [1,7,12,15,20,25,29]
private noncomputable def box615 : List (Fin 30) := [1,7,14,21,24,25,27]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(90,box605),(540,box604),(600,box14),(60,box606),(30,box607),(150,box608),(60,box609),(60,box610),(60,box611),(60,box612),(60,box613),(90,box614),(60,box615)] [(120,box4)] 420
private theorem checked89 : leaf89.checkCount tally 6 475020 mask0 pos0 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos0 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq0 checked89
private noncomputable def box616 : List (Fin 30) := [1,3,8,14,20,24,26]
private noncomputable def pos90 := box616 :: pos88
private noncomputable def neg90 := box616 :: seedNeg
private noncomputable def mask90 := fullMask 1 box616 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box616 ||| a) eq88
private noncomputable def box617 : List (Fin 30) := [4,7,9,13,16,23,29]
private noncomputable def box618 : List (Fin 30) := [4,6,10,13,17,22,29]
private noncomputable def box619 : List (Fin 30) := [2,7,10,15,18,23,29]
private noncomputable def box620 : List (Fin 30) := [6,7,11,13,17,22,27]
private noncomputable def box621 : List (Fin 30) := [6,9,11,16,17,22,25]
private noncomputable def box622 : List (Fin 30) := [6,10,11,15,17,22,25]
private noncomputable def box623 : List (Fin 30) := [4,6,10,11,18,25,29]
private noncomputable def box624 : List (Fin 30) := [4,9,11,13,17,22,27]
private noncomputable def box625 : List (Fin 30) := [2,8,10,13,18,24,29]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(210,box14),(300,box616),(30,box617),(30,box618),(90,box619),(90,box620),(30,box621),(30,box622),(30,box623),(30,box624),(30,box625)] [] 210
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box626 : List (Fin 30) := [3,6,9,10,14,18,23]
private noncomputable def pos92 := box626 :: pos90
private noncomputable def neg92 := box626 :: seedNeg
private noncomputable def mask92 := fullMask 1 box626 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box626 ||| a) eq90
private noncomputable def box627 : List (Fin 30) := [1,7,15,18,24,25,27]
private noncomputable def box628 : List (Fin 30) := [2,4,8,17,22,27,29]
private noncomputable def box629 : List (Fin 30) := [2,7,12,17,23,24,26]
private noncomputable def box630 : List (Fin 30) := [2,8,13,15,22,24,26]
private noncomputable def box631 : List (Fin 30) := [1,8,13,20,22,25,27]
private noncomputable def box632 : List (Fin 30) := [1,4,13,16,25,26,29]
private noncomputable def box633 : List (Fin 30) := [1,8,11,15,20,25,29]
private noncomputable def box634 : List (Fin 30) := [1,7,11,15,21,25,29]
private noncomputable def box635 : List (Fin 30) := [2,7,11,15,20,25,27]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(30,box627),(210,box14),(270,box626),(90,box628),(60,box629),(30,box630),(60,box631),(60,box632),(30,box633),(30,box634),(30,box635)] [] 210
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box636 : List (Fin 30) := [2,4,7,10,14,23,27]
private noncomputable def pos94 := box636 :: pos92
private noncomputable def neg94 := box636 :: seedNeg
private noncomputable def mask94 := fullMask 1 box636 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box636 ||| a) eq92
private noncomputable def box637 : List (Fin 30) := [1,7,9,17,22,25,29]
private noncomputable def box638 : List (Fin 30) := [3,8,13,15,18,22,26]
private noncomputable def box639 : List (Fin 30) := [3,8,11,17,18,23,26]
private noncomputable def box640 : List (Fin 30) := [3,9,10,14,20,25,26]
private noncomputable def box641 : List (Fin 30) := [1,9,16,20,23,25,26]
private noncomputable def box642 : List (Fin 30) := [1,9,12,15,18,25,29]
private noncomputable def box643 : List (Fin 30) := [6,9,10,13,20,24,25]
private noncomputable def box644 : List (Fin 30) := [5,9,11,15,18,21,25]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(30,box637),(300,box14),(270,box636),(60,box638),(60,box639),(30,box640),(60,box641),(30,box642),(30,box643),(30,box644)] [] 210
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box645 : List (Fin 30) := [1,7,10,13,17,20,24]
private noncomputable def pos96 := box645 :: pos94
private noncomputable def neg96 := box645 :: seedNeg
private noncomputable def mask96 := fullMask 1 box645 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box645 ||| a) eq94
private noncomputable def box646 : List (Fin 30) := [4,8,13,14,15,25,27]
private noncomputable def box647 : List (Fin 30) := [3,4,8,14,22,27,29]
private noncomputable def box648 : List (Fin 30) := [4,6,9,11,18,25,29]
private noncomputable def box649 : List (Fin 30) := [3,6,9,15,21,25,27]
private noncomputable def box650 : List (Fin 30) := [3,6,9,15,18,22,29]
private noncomputable def box651 : List (Fin 30) := [2,4,8,17,22,26,29]
private noncomputable def box652 : List (Fin 30) := [2,4,10,14,22,26,29]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(630,box645),(420,box14),(30,box646),(90,box647),(90,box648),(300,box649),(30,box650),(90,box651),(120,box652)] [] 420
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box653 : List (Fin 30) := [0,3,15,17,20,22,28]
private noncomputable def pos98 := box653 :: pos96
private noncomputable def neg98 := box653 :: seedNeg
private noncomputable def mask98 := fullMask 1 box653 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box653 ||| a) eq96
private noncomputable def box654 : List (Fin 30) := [1,5,8,11,14,17,29]
private noncomputable def pos99 := box654 :: pos96
private noncomputable def neg99 := box654 :: neg98
private noncomputable def mask99 := fullMask 1 box654 ||| mask96
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box654 ||| a) eq96
private noncomputable def box655 : List (Fin 30) := [2,6,12,15,22,24,27]
private noncomputable def box656 : List (Fin 30) := [2,6,12,18,22,25,26]
private noncomputable def box657 : List (Fin 30) := [2,7,9,19,21,25,27]
private noncomputable def box658 : List (Fin 30) := [3,6,10,16,21,25,26]
private noncomputable def box659 : List (Fin 30) := [4,7,10,18,20,23,25]
private noncomputable def box660 : List (Fin 30) := [4,7,10,16,18,23,26]
private noncomputable def box661 : List (Fin 30) := [4,8,10,13,19,24,26]
private noncomputable def box662 : List (Fin 30) := [4,7,9,13,21,23,27]
private noncomputable def box663 : List (Fin 30) := [2,7,10,16,22,24,27]
private noncomputable def box664 : List (Fin 30) := [2,7,13,16,20,25,26]
private noncomputable def box665 : List (Fin 30) := [4,10,12,13,19,23,25]
private noncomputable def box666 : List (Fin 30) := [4,8,12,13,21,24,25]
private noncomputable def box667 : List (Fin 30) := [3,7,12,16,22,23,25]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(300,box653),(420,box654),(30,box287),(120,box655),(60,box656),(90,box657),(90,box658),(30,box659),(30,box660),(120,box14),(180,box661),(120,box662),(60,box663),(60,box664),(30,box665),(30,box666),(30,box667)] [] 420
private theorem checked100 : leaf100.checkCount tally 6 475020 mask96 pos96 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos96 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq96 checked100
private noncomputable def box668 : List (Fin 30) := [2,6,9,11,14,24,26]
private noncomputable def pos101 := box668 :: pos99
private noncomputable def neg101 := box668 :: neg98
private noncomputable def mask101 : Nat := unionDigits% 30 1 1 seedMask [0,8,11,18,22,23,26] [3,4,8,11,14,18,26] [1,3,8,14,20,24,26] [3,6,9,10,14,18,23] [2,4,7,10,14,23,27] [1,7,10,13,17,20,24] [1,5,8,11,14,17,29] [2,6,9,11,14,24,26]
private theorem cached101 : fullMask 1 box668 ||| mask99 = mask101 := by decide +kernel
private theorem eq101 : fullUnion 1 pos101 = mask101 := (congrArg (fun a => fullMask 1 box668 ||| a) eq99).trans cached101
private noncomputable def box669 : List (Fin 30) := [4,7,8,13,16,25,29]
private noncomputable def box670 : List (Fin 30) := [1,7,8,19,24,25,29]
private noncomputable def box671 : List (Fin 30) := [4,7,8,15,22,23,27]
private noncomputable def box672 : List (Fin 30) := [4,8,10,17,18,24,25]
private noncomputable def box673 : List (Fin 30) := [4,7,10,13,18,23,27]
private noncomputable def box674 : List (Fin 30) := [1,8,12,18,23,25,27]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(180,box653),(240,box668),(30,box669),(30,box670),(210,box14),(30,box671),(30,box672),(150,box673),(30,box674)] [(30,box4)] 210
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box675 : List (Fin 30) := [1,4,8,9,20,25,27]
private noncomputable def pos103 := box675 :: pos101
private noncomputable def neg103 := box675 :: neg98
private noncomputable def mask103 := fullMask 1 box675 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box675 ||| a) eq101
private noncomputable def box676 : List (Fin 30) := [3,7,14,15,18,22,26]
private noncomputable def box677 : List (Fin 30) := [3,6,12,15,19,24,26]
private noncomputable def box678 : List (Fin 30) := [5,7,12,15,19,23,24]
private noncomputable def box679 : List (Fin 30) := [2,6,11,15,17,24,29]
private noncomputable def box680 : List (Fin 30) := [3,10,11,14,18,23,26]
private noncomputable def box681 : List (Fin 30) := [2,7,10,13,18,24,29]
private noncomputable def box682 : List (Fin 30) := [2,7,10,16,17,23,29]
private noncomputable def box683 : List (Fin 30) := [2,7,11,13,18,23,29]
private noncomputable def box684 : List (Fin 30) := [4,7,12,14,17,23,26]
private noncomputable def box685 : List (Fin 30) := [6,7,13,14,21,22,24]
private noncomputable def box686 : List (Fin 30) := [6,10,12,14,17,22,24]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(60,box653),(240,box675),(30,box676),(30,box677),(30,box678),(180,box14),(60,box679),(90,box680),(30,box681),(30,box682),(60,box683),(30,box684),(30,box685),(30,box686)] [(30,box0)] 210
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box687 : List (Fin 30) := [1,4,6,10,15,25,29]
private noncomputable def pos105 := box687 :: pos103
private noncomputable def neg105 := box687 :: neg98
private noncomputable def mask105 := fullMask 1 box687 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box687 ||| a) eq103
private noncomputable def box688 : List (Fin 30) := [2,7,11,16,21,23,27]
private noncomputable def box689 : List (Fin 30) := [2,7,11,14,23,24,27]
private noncomputable def box690 : List (Fin 30) := [2,7,12,16,19,23,27]
private noncomputable def box691 : List (Fin 30) := [5,8,9,13,17,23,27]
private noncomputable def box692 : List (Fin 30) := [5,8,9,14,18,21,27]
private noncomputable def box693 : List (Fin 30) := [5,8,11,13,18,21,26]
private noncomputable def box694 : List (Fin 30) := [3,9,12,13,19,23,26]
private noncomputable def box695 : List (Fin 30) := [2,8,15,17,19,22,26]
private noncomputable def box696 : List (Fin 30) := [2,8,9,18,22,24,27]
private noncomputable def box697 : List (Fin 30) := [2,8,14,18,19,22,26]
private noncomputable def box698 : List (Fin 30) := [2,9,13,17,19,22,26]
private noncomputable def box699 : List (Fin 30) := [2,9,13,16,18,24,26]
private noncomputable def box700 : List (Fin 30) := [6,9,12,14,17,22,24]
private noncomputable def box701 : List (Fin 30) := [7,8,11,14,18,23,24]
private noncomputable def box702 : List (Fin 30) := [3,7,9,14,20,24,27]
private noncomputable def box703 : List (Fin 30) := [3,8,11,13,18,23,27]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(30,box688),(690,box689),(330,box690),(2310,box687),(960,box653),(30,box691),(90,box692),(840,box693),(480,box694),(1350,box14),(60,box695),(270,box696),(270,box697),(570,box698),(90,box699),(180,box700),(480,box701),(600,box702),(270,box703)] [] 2310
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box704 : List (Fin 30) := [5,7,9,11,13,16,19]
private noncomputable def pos107 := box704 :: pos105
private noncomputable def neg107 := box704 :: neg98
private noncomputable def mask107 := fullMask 1 box704 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box704 ||| a) eq105
private noncomputable def box705 : List (Fin 30) := [1,6,12,20,24,25,27]
private noncomputable def box706 : List (Fin 30) := [2,4,12,18,23,25,27]
private noncomputable def box707 : List (Fin 30) := [2,4,10,13,22,26,29]
private noncomputable def box708 : List (Fin 30) := [2,9,13,14,20,24,26]
private noncomputable def box709 : List (Fin 30) := [1,4,8,19,24,27,29]
private noncomputable def box710 : List (Fin 30) := [1,6,8,17,22,26,29]
private noncomputable def box711 : List (Fin 30) := [2,8,10,17,22,25,26]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(90,box705),(210,box653),(270,box704),(60,box706),(90,box707),(30,box708),(60,box709),(60,box710),(30,box711)] [] 210
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box712 : List (Fin 30) := [1,2,6,8,23,27,29]
private noncomputable def pos109 := box712 :: pos107
private noncomputable def neg109 := box712 :: neg98
private noncomputable def mask109 := fullMask 1 box712 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box712 ||| a) eq107
private noncomputable def box713 : List (Fin 30) := [4,9,11,14,16,22,26]
private noncomputable def box714 : List (Fin 30) := [5,8,12,15,16,20,26]
private noncomputable def box715 : List (Fin 30) := [4,9,11,14,18,21,25]
private noncomputable def box716 : List (Fin 30) := [3,7,12,14,18,23,26]
private noncomputable def box717 : List (Fin 30) := [4,7,12,16,19,22,24]
private noncomputable def box718 : List (Fin 30) := [3,9,11,13,18,24,26]
private noncomputable def box719 : List (Fin 30) := [6,9,10,16,18,20,25]
private noncomputable def box720 : List (Fin 30) := [4,9,10,13,17,24,26]
private noncomputable def box721 : List (Fin 30) := [6,7,12,15,18,20,25]
private noncomputable def box722 : List (Fin 30) := [3,9,13,15,18,20,26]
private noncomputable def box723 : List (Fin 30) := [5,7,10,15,17,22,26]
private noncomputable def box724 : List (Fin 30) := [5,10,13,14,18,20,24]
private noncomputable def box725 : List (Fin 30) := [6,10,11,14,17,22,24]
private noncomputable def box726 : List (Fin 30) := [4,10,11,14,17,22,25]
private noncomputable def box727 : List (Fin 30) := [3,7,10,16,20,22,26]
private noncomputable def box728 : List (Fin 30) := [4,8,11,15,20,22,24]
private noncomputable def box729 : List (Fin 30) := [3,7,12,15,19,23,25]
private noncomputable def box730 : List (Fin 30) := [4,7,10,14,18,23,26]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(4200,box712),(60,box713),(270,box714),(930,box653),(930,box715),(600,box716),(60,box717),(3270,box14),(540,box718),(120,box719),(780,box720),(570,box721),(840,box722),(270,box723),(390,box724),(300,box725),(210,box148),(1710,box726),(420,box727),(450,box728),(870,box729),(210,box730)] [] 4200
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box731 : List (Fin 30) := [1,4,7,15,18,24,27]
private noncomputable def pos111 := box731 :: pos109
private noncomputable def neg111 := box731 :: neg98
private noncomputable def mask111 := fullMask 1 box731 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box731 ||| a) eq109
private noncomputable def box732 : List (Fin 30) := [3,8,9,10,19,26,29]
private noncomputable def box733 : List (Fin 30) := [2,10,11,14,20,25,26]
private noncomputable def box734 : List (Fin 30) := [3,8,11,13,19,23,26]
private noncomputable def box735 : List (Fin 30) := [3,9,10,14,19,22,26]
private noncomputable def box736 : List (Fin 30) := [6,9,10,13,17,22,25]
private noncomputable def box737 : List (Fin 30) := [2,8,9,12,22,25,28]
private noncomputable def box738 : List (Fin 30) := [2,5,8,14,21,25,29]
private noncomputable def box739 : List (Fin 30) := [2,6,8,13,22,24,29]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(90,box520),(30,box732),(30,box653),(180,box14),(210,box731),(30,box733),(90,box734),(60,box735),(90,box736),(30,box737),(30,box738),(30,box739)] [] 210
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box740 : List (Fin 30) := [2,8,10,13,14,17,24]
private noncomputable def pos113 := box740 :: pos111
private noncomputable def neg113 := box740 :: neg98
private noncomputable def mask113 := fullMask 1 box740 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box740 ||| a) eq111
private noncomputable def box741 : List (Fin 30) := [1,6,12,19,22,25,27]
private noncomputable def box742 : List (Fin 30) := [1,7,11,18,23,26,27]
private noncomputable def box743 : List (Fin 30) := [4,5,7,19,22,25,27]
private noncomputable def box744 : List (Fin 30) := [3,4,7,16,21,25,29]
private noncomputable def box745 : List (Fin 30) := [3,6,7,11,22,26,29]
private noncomputable def box746 : List (Fin 30) := [1,6,9,18,20,25,29]
private noncomputable def box747 : List (Fin 30) := [4,5,9,16,19,23,27]
private noncomputable def box748 : List (Fin 30) := [4,6,9,14,21,23,26]
private noncomputable def box749 : List (Fin 30) := [1,4,9,17,24,26,29]
private noncomputable def box750 : List (Fin 30) := [1,4,10,15,23,27,29]
private noncomputable def box751 : List (Fin 30) := [3,7,11,12,20,23,27]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(30,box741),(60,box653),(150,box14),(240,box740),(60,box742),(30,box743),(30,box744),(60,box745),(60,box746),(30,box747),(60,box748),(30,box749),(30,box750),(30,box751)] [] 210
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box752 : List (Fin 30) := [1,6,12,14,16,19,25]
private noncomputable def pos115 := box752 :: pos113
private noncomputable def neg115 := box752 :: neg98
private noncomputable def mask115 := fullMask 1 box752 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box752 ||| a) eq113
private noncomputable def box753 : List (Fin 30) := [4,5,11,14,21,23,26]
private noncomputable def box754 : List (Fin 30) := [1,5,13,16,21,23,29]
private noncomputable def box755 : List (Fin 30) := [4,7,8,10,20,24,29]
private noncomputable def box756 : List (Fin 30) := [4,8,10,11,19,24,27]
private noncomputable def box757 : List (Fin 30) := [2,5,8,13,21,25,29]
private noncomputable def box758 : List (Fin 30) := [2,5,9,11,23,26,29]
private noncomputable def box759 : List (Fin 30) := [2,5,8,11,24,27,29]
private noncomputable def box760 : List (Fin 30) := [2,5,10,17,22,24,27]
private noncomputable def box761 : List (Fin 30) := [4,7,9,13,18,22,27]
private noncomputable def box762 : List (Fin 30) := [4,8,10,13,17,23,26]
private noncomputable def box763 : List (Fin 30) := [2,7,10,13,21,26,27]
private noncomputable def box764 : List (Fin 30) := [3,7,10,13,20,24,26]
private noncomputable def box765 : List (Fin 30) := [3,7,10,15,18,21,27]
private noncomputable def box766 : List (Fin 30) := [3,8,11,13,18,21,27]
private noncomputable def box767 : List (Fin 30) := [2,8,11,15,18,23,27]
private noncomputable def box768 : List (Fin 30) := [6,8,9,11,18,24,27]
private noncomputable def box769 : List (Fin 30) := [2,6,9,18,21,24,27]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(30,box753),(30,box754),(2580,box653),(3330,box752),(1050,box755),(360,box756),(30,box757),(1890,box758),(360,box759),(240,box760),(1080,box761),(840,box762),(120,box763),(480,box764),(780,box14),(270,box765),(30,box766),(510,box767),(180,box768),(210,box769)] [] 3360
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box770 : List (Fin 30) := [3,6,8,11,17,20,24]
private noncomputable def pos117 := box770 :: pos115
private noncomputable def neg117 := box770 :: neg98
private noncomputable def mask117 : Nat := unionDigits% 30 1 1 mask101 [1,4,8,9,20,25,27] [1,4,6,10,15,25,29] [5,7,9,11,13,16,19] [1,2,6,8,23,27,29] [1,4,7,15,18,24,27] [2,8,10,13,14,17,24] [1,6,12,14,16,19,25] [3,6,8,11,17,20,24]
private theorem cached117 : fullMask 1 box770 ||| mask115 = mask117 := by decide +kernel
private theorem eq117 : fullUnion 1 pos117 = mask117 := (congrArg (fun a => fullMask 1 box770 ||| a) eq115).trans cached117
private noncomputable def box771 : List (Fin 30) := [2,7,9,14,22,25,27]
private noncomputable def box772 : List (Fin 30) := [2,9,12,14,18,22,27]
private noncomputable def box773 : List (Fin 30) := [2,4,8,15,20,26,29]
private noncomputable def box774 : List (Fin 30) := [1,4,9,17,23,26,29]
private noncomputable def box775 : List (Fin 30) := [1,4,10,14,24,27,29]
private noncomputable def box776 : List (Fin 30) := [1,6,10,13,21,26,29]
private noncomputable def box777 : List (Fin 30) := [2,7,14,15,18,25,26]
private noncomputable def box778 : List (Fin 30) := [1,10,14,15,22,23,27]
private noncomputable def box779 : List (Fin 30) := [2,4,10,12,22,26,29]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(270,box770),(210,box14),(30,box771),(60,box772),(30,box773),(30,box774),(60,box775),(60,box776),(60,box777),(60,box778),(30,box779)] [] 210
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box780 : List (Fin 30) := [0,1,8,18,22,26,29]
private noncomputable def pos119 := box780 :: pos117
private noncomputable def neg119 := box780 :: neg98
private noncomputable def mask119 := fullMask 1 box780 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box780 ||| a) eq117
private noncomputable def box781 : List (Fin 30) := [3,7,9,13,19,23,27]
private noncomputable def box782 : List (Fin 30) := [2,6,11,15,19,24,27]
private noncomputable def box783 : List (Fin 30) := [5,7,11,13,17,23,25]
private noncomputable def box784 : List (Fin 30) := [5,8,11,13,16,23,25]
private noncomputable def box785 : List (Fin 30) := [2,6,9,16,21,24,27]
private noncomputable def box786 : List (Fin 30) := [2,9,11,15,21,24,25]
private noncomputable def box787 : List (Fin 30) := [3,9,10,14,20,23,25]
private noncomputable def box788 : List (Fin 30) := [3,8,10,15,19,23,25]
private noncomputable def box789 : List (Fin 30) := [4,7,10,12,17,23,27]
private noncomputable def box790 : List (Fin 30) := [2,8,10,12,20,23,28]
private noncomputable def box791 : List (Fin 30) := [4,9,11,14,17,21,25]
private noncomputable def box792 : List (Fin 30) := [3,7,11,14,20,23,25]
private noncomputable def box793 : List (Fin 30) := [4,8,11,14,17,22,25]
private noncomputable def box794 : List (Fin 30) := [2,7,11,13,18,23,28]
private noncomputable def box795 : List (Fin 30) := [3,6,11,15,18,23,26]
private noncomputable def box796 : List (Fin 30) := [4,9,10,15,18,23,24]
private noncomputable def box797 : List (Fin 30) := [2,7,11,14,20,23,27]
private noncomputable def box798 : List (Fin 30) := [6,7,11,13,17,22,25]
private noncomputable def box799 : List (Fin 30) := [2,6,10,14,22,24,27]
private noncomputable def box800 : List (Fin 30) := [2,9,10,15,20,24,26]
private noncomputable def box801 : List (Fin 30) := [4,8,10,13,17,22,26]
private noncomputable def box802 : List (Fin 30) := [3,9,12,14,17,23,25]
private noncomputable def box803 : List (Fin 30) := [3,6,9,13,20,24,27]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(1470,box780),(90,box781),(180,box782),(1170,box14),(210,box783),(90,box784),(210,box785),(60,box786),(30,box787),(30,box788),(90,box789),(120,box790),(30,box791),(330,box792),(480,box793),(60,box498),(180,box794),(510,box795),(420,box796),(450,box797),(120,box798),(60,box799),(210,box800),(450,box801),(90,box802),(330,box803)] [(1170,box15)] 1470
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box804 : List (Fin 30) := [1,7,9,13,19,24,27]
private noncomputable def pos121 := box804 :: pos119
private noncomputable def neg121 := box804 :: neg98
private noncomputable def mask121 := fullMask 1 box804 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box804 ||| a) eq119
private noncomputable def box805 : List (Fin 30) := [2,5,8,12,20,25,29]
private noncomputable def box806 : List (Fin 30) := [2,4,10,14,18,25,29]
private noncomputable def box807 : List (Fin 30) := [4,8,10,12,17,23,26]
private noncomputable def box808 : List (Fin 30) := [4,6,11,15,17,21,26]
private noncomputable def box809 : List (Fin 30) := [2,6,10,14,16,23,29]
private noncomputable def box810 : List (Fin 30) := [2,6,11,13,16,23,29]
private noncomputable def box811 : List (Fin 30) := [3,6,11,14,18,23,26]
private noncomputable def box812 : List (Fin 30) := [4,8,10,14,17,22,25]
private noncomputable def box813 : List (Fin 30) := [2,8,11,15,20,22,26]
private noncomputable def box814 : List (Fin 30) := [1,5,8,15,22,26,29]
private noncomputable def box815 : List (Fin 30) := [2,5,11,16,23,24,26]
private noncomputable def box816 : List (Fin 30) := [4,7,8,11,17,22,29]
private noncomputable def box817 : List (Fin 30) := [2,6,9,11,18,26,29]
private noncomputable def box818 : List (Fin 30) := [2,4,11,16,21,25,27]
private noncomputable def box819 : List (Fin 30) := [4,6,10,15,18,21,26]
private noncomputable def leaf122 : SignCertificate.Tree 30 := .leaf [(180,box805),(390,box14),(240,box653),(180,box806),(600,box804),(60,box807),(30,box808),(120,box809),(30,box810),(390,box811),(240,box812),(30,box813),(30,box814),(30,box815),(60,box816),(30,box817),(30,box818),(30,box819)] [] 630
private theorem checked122 : leaf122.checkCount tally 6 475020 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 29 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box820 : List (Fin 30) := [2,5,8,14,19,23,27]
private noncomputable def pos123 := box820 :: pos121
private noncomputable def neg123 := box820 :: neg98
private noncomputable def mask123 := fullMask 1 box820 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box820 ||| a) eq121
private noncomputable def box821 : List (Fin 30) := [1,4,10,15,21,25,29]
private noncomputable def box822 : List (Fin 30) := [1,9,11,12,18,25,29]
private noncomputable def box823 : List (Fin 30) := [2,6,10,11,18,24,29]
private noncomputable def box824 : List (Fin 30) := [4,9,10,12,16,21,26]
private noncomputable def box825 : List (Fin 30) := [4,7,10,13,17,22,25]
private noncomputable def box826 : List (Fin 30) := [1,9,10,12,18,26,29]
private noncomputable def box827 : List (Fin 30) := [1,3,9,16,23,26,29]
private noncomputable def box828 : List (Fin 30) := [1,7,9,18,24,26,27]
private noncomputable def box829 : List (Fin 30) := [1,4,9,17,20,26,29]
private noncomputable def box830 : List (Fin 30) := [1,6,11,13,18,26,29]
private noncomputable def box831 : List (Fin 30) := [1,6,11,15,18,24,29]
private noncomputable def box832 : List (Fin 30) := [4,7,11,13,15,22,26]
private noncomputable def box833 : List (Fin 30) := [3,7,11,13,18,24,25]
private noncomputable def box834 : List (Fin 30) := [1,8,9,13,20,25,29]
private noncomputable def box835 : List (Fin 30) := [3,7,9,13,17,24,27]
private noncomputable def box836 : List (Fin 30) := [4,9,10,13,18,21,24]
private noncomputable def box837 : List (Fin 30) := [3,9,10,13,18,21,26]
private noncomputable def box838 : List (Fin 30) := [6,7,9,13,15,23,26]
private noncomputable def box839 : List (Fin 30) := [2,7,10,14,21,24,26]
private noncomputable def box840 : List (Fin 30) := [6,8,9,11,17,23,26]
private noncomputable def box841 : List (Fin 30) := [4,7,9,14,18,22,25]
private noncomputable def leaf124 : SignCertificate.Tree 30 := .leaf [(1050,box653),(390,box821),(2370,box820),(1470,box14),(180,box822),(90,box823),(510,box824),(1020,box825),(360,box826),(540,box827),(90,box828),(120,box829),(120,box830),(690,box831),(360,box832),(810,box833),(30,box834),(60,box835),(30,box836),(60,box837),(30,box838),(60,box839),(270,box840),(90,box841)] [] 2520
private theorem checked124 : leaf124.checkCount tally 6 475020 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 29 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box842 : List (Fin 30) := [1,8,13,18,20,23,24]
private noncomputable def box843 : List (Fin 30) := [1,8,13,15,19,23,26]
private noncomputable def box844 : List (Fin 30) := [2,7,12,17,20,22,23]
private noncomputable def box845 : List (Fin 30) := [3,4,8,9,22,25,29]
private noncomputable def box846 : List (Fin 30) := [3,5,9,11,18,23,28]
private noncomputable def box847 : List (Fin 30) := [1,4,8,11,22,27,29]
private noncomputable def box848 : List (Fin 30) := [1,4,11,15,20,22,29]
private noncomputable def box849 : List (Fin 30) := [1,4,11,18,21,25,27]
private noncomputable def box850 : List (Fin 30) := [1,2,10,15,22,27,29]
private noncomputable def box851 : List (Fin 30) := [4,7,10,13,15,19,26]
private noncomputable def box852 : List (Fin 30) := [3,7,11,13,19,20,25]
private noncomputable def box853 : List (Fin 30) := [4,7,10,12,14,21,27]
private noncomputable def box854 : List (Fin 30) := [3,7,9,13,17,21,27]
private noncomputable def box855 : List (Fin 30) := [5,6,9,12,18,21,25]
private noncomputable def box856 : List (Fin 30) := [0,6,9,14,24,25,29]
private noncomputable def box857 : List (Fin 30) := [1,6,9,12,18,25,29]
private noncomputable def box858 : List (Fin 30) := [1,4,9,16,21,25,28]
private noncomputable def box859 : List (Fin 30) := [2,6,10,16,21,24,25]
private noncomputable def box860 : List (Fin 30) := [2,6,11,15,18,24,26]
private noncomputable def box861 : List (Fin 30) := [2,4,8,14,17,25,29]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(2490,box842),(1200,box843),(1260,box844),(810,box845),(1530,box846),(1920,box847),(1050,box848),(780,box849),(1410,box850),(3630,box851),(2010,box852),(240,box853),(6990,box854),(780,box855),(2310,box856),(1710,box857),(780,box858),(2490,box859),(9030,box14),(4050,box860),(2130,box861)] [] 11340
private theorem checked125 : leaf125.checkCount tally 6 475020 mask123 pos123 neg98 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos123 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq123 checked125
private theorem ok123 : SignCertificate.Excludes 29 6 pos121 neg98 := SignCertificate.splitExcludes box820 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg98 := SignCertificate.splitExcludes box804 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg98 := SignCertificate.splitExcludes box780 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg98 := SignCertificate.splitExcludes box770 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg98 := SignCertificate.splitExcludes box752 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg98 := SignCertificate.splitExcludes box740 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg98 := SignCertificate.splitExcludes box731 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg98 := SignCertificate.splitExcludes box712 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg98 := SignCertificate.splitExcludes box704 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg98 := SignCertificate.splitExcludes box687 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg98 := SignCertificate.splitExcludes box675 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg98 := SignCertificate.splitExcludes box668 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.splitExcludes box654 (by decide) ok101 ok100
private noncomputable def box862 : List (Fin 30) := [2,6,8,10,15,23,26]
private noncomputable def pos126 := box862 :: pos98
private noncomputable def neg126 := box862 :: seedNeg
private noncomputable def mask126 : Nat := unionDigits% 30 1 1 seedMask [0,8,11,18,22,23,26] [3,4,8,11,14,18,26] [1,3,8,14,20,24,26] [3,6,9,10,14,18,23] [2,4,7,10,14,23,27] [1,7,10,13,17,20,24] [0,3,15,17,20,22,28] [2,6,8,10,15,23,26]
private theorem cached126 : fullMask 1 box862 ||| mask98 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box862 ||| a) eq98).trans cached126
private noncomputable def box863 : List (Fin 30) := [3,7,13,14,19,21,27]
private noncomputable def box864 : List (Fin 30) := [1,4,12,17,23,25,29]
private noncomputable def box865 : List (Fin 30) := [1,4,11,19,23,25,29]
private noncomputable def box866 : List (Fin 30) := [4,9,12,17,18,20,25]
private noncomputable def box867 : List (Fin 30) := [1,4,14,18,21,25,29]
private noncomputable def box868 : List (Fin 30) := [1,10,13,14,20,23,29]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(210,box863),(720,box14),(1050,box862),(60,box864),(60,box865),(180,box866),(330,box867),(90,box868)] [] 630
private theorem checked127 : leaf127.checkCount tally 6 475020 mask98 pos98 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos98 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq98 checked127
private noncomputable def box869 : List (Fin 30) := [3,4,7,11,17,20,26]
private noncomputable def pos128 := box869 :: pos126
private noncomputable def neg128 := box869 :: seedNeg
private noncomputable def mask128 := fullMask 1 box869 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box869 ||| a) eq126
private noncomputable def box870 : List (Fin 30) := [1,7,10,15,22,24,29]
private noncomputable def box871 : List (Fin 30) := [2,9,10,14,22,24,27]
private noncomputable def box872 : List (Fin 30) := [2,8,12,15,18,24,27]
private noncomputable def box873 : List (Fin 30) := [1,8,13,14,22,23,29]
private noncomputable def box874 : List (Fin 30) := [2,9,14,16,22,23,25]
private noncomputable def box875 : List (Fin 30) := [6,8,10,14,18,22,25]
private noncomputable def box876 : List (Fin 30) := [1,6,9,15,23,25,29]
private noncomputable def box877 : List (Fin 30) := [1,9,12,14,18,25,29]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(240,box14),(240,box869),(30,box870),(90,box871),(90,box872),(30,box873),(30,box874),(30,box875),(120,box876),(30,box877)] [(30,box653)] 210
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box878 : List (Fin 30) := [1,2,7,11,23,26,27]
private noncomputable def pos130 := box878 :: pos128
private noncomputable def neg130 := box878 :: seedNeg
private noncomputable def mask130 := fullMask 1 box878 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box878 ||| a) eq128
private noncomputable def box879 : List (Fin 30) := [4,10,11,13,18,24,25]
private noncomputable def box880 : List (Fin 30) := [6,8,13,15,19,20,24]
private noncomputable def box881 : List (Fin 30) := [5,8,13,14,19,20,25]
private noncomputable def box882 : List (Fin 30) := [6,9,10,14,18,20,26]
private noncomputable def box883 : List (Fin 30) := [4,8,13,14,19,20,26]
private noncomputable def box884 : List (Fin 30) := [3,9,13,15,18,22,25]
private noncomputable def box885 : List (Fin 30) := [8,9,12,14,17,21,24]
private noncomputable def box886 : List (Fin 30) := [4,10,12,16,17,23,24]
private noncomputable def box887 : List (Fin 30) := [4,9,14,16,17,22,24]
private noncomputable def box888 : List (Fin 30) := [3,6,10,14,15,25,29]
private noncomputable def box889 : List (Fin 30) := [4,8,10,13,15,21,29]
private noncomputable def box890 : List (Fin 30) := [4,8,10,15,18,24,25]
private noncomputable def box891 : List (Fin 30) := [6,9,11,14,18,20,25]
private noncomputable def box892 : List (Fin 30) := [3,6,9,13,18,23,29]
private noncomputable def box893 : List (Fin 30) := [3,8,11,13,17,20,29]
private noncomputable def box894 : List (Fin 30) := [3,6,8,14,20,22,29]
private noncomputable def box895 : List (Fin 30) := [3,7,10,14,18,20,29]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(10260,box14),(480,box879),(8610,box878),(90,box880),(180,box881),(1620,box882),(30,box883),(2250,box884),(540,box885),(60,box886),(2580,box887),(810,box888),(600,box889),(4860,box890),(30,box891),(1590,box892),(1140,box893),(2640,box894),(180,box895)] [(1650,box15)] 8610
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box896 : List (Fin 30) := [1,4,7,10,15,25,29]
private noncomputable def pos132 := box896 :: pos130
private noncomputable def neg132 := box896 :: seedNeg
private noncomputable def mask132 := fullMask 1 box896 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box896 ||| a) eq130
private noncomputable def box897 : List (Fin 30) := [2,8,13,17,18,24,26]
private noncomputable def box898 : List (Fin 30) := [2,6,13,18,22,23,26]
private noncomputable def box899 : List (Fin 30) := [3,7,9,14,19,24,27]
private noncomputable def box900 : List (Fin 30) := [2,6,11,17,21,23,27]
private noncomputable def box901 : List (Fin 30) := [3,9,11,13,17,23,27]
private noncomputable def box902 : List (Fin 30) := [3,8,11,14,19,23,26]
private noncomputable def box903 : List (Fin 30) := [2,8,11,14,22,23,27]
private noncomputable def box904 : List (Fin 30) := [6,9,13,14,18,20,24]
private noncomputable def box905 : List (Fin 30) := [3,6,11,16,18,22,27]
private noncomputable def box906 : List (Fin 30) := [3,8,9,16,20,24,26]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(210,box896),(210,box14),(30,box897),(60,box898),(30,box708),(30,box899),(30,box900),(30,box901),(30,box902),(60,box903),(60,box904),(60,box905),(60,box906)] [] 210
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box907 : List (Fin 30) := [1,2,6,11,23,26,29]
private noncomputable def pos134 := box907 :: pos132
private noncomputable def neg134 := box907 :: seedNeg
private noncomputable def mask134 := fullMask 1 box907 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box907 ||| a) eq132
private noncomputable def box908 : List (Fin 30) := [3,9,10,15,18,22,26]
private noncomputable def box909 : List (Fin 30) := [4,8,13,16,17,20,25]
private noncomputable def box910 : List (Fin 30) := [4,7,10,13,17,22,27]
private noncomputable def box911 : List (Fin 30) := [4,8,10,15,17,20,27]
private noncomputable def box912 : List (Fin 30) := [4,8,13,14,18,22,24]
private noncomputable def box913 : List (Fin 30) := [3,9,11,14,20,22,25]
private noncomputable def box914 : List (Fin 30) := [3,7,12,14,20,24,25]
private noncomputable def box915 : List (Fin 30) := [7,9,10,14,18,20,25]
private noncomputable def box916 : List (Fin 30) := [6,7,10,15,18,21,25]
private noncomputable def box917 : List (Fin 30) := [4,9,10,14,18,22,25]
private noncomputable def box918 : List (Fin 30) := [3,8,9,15,17,24,27]
private noncomputable def box919 : List (Fin 30) := [3,7,9,15,18,23,27]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box908),(210,box907),(30,box909),(30,box910),(60,box911),(60,box912),(30,box913),(60,box914),(30,box915),(30,box916),(30,box917),(60,box918),(30,box919)] [] 210
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box920 : List (Fin 30) := [1,3,9,13,18,23,29]
private noncomputable def pos136 := box920 :: pos134
private noncomputable def neg136 := box920 :: seedNeg
private noncomputable def mask136 := fullMask 1 box920 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box920 ||| a) eq134
private noncomputable def box921 : List (Fin 30) := [2,6,10,15,21,24,27]
private noncomputable def box922 : List (Fin 30) := [2,6,11,15,18,26,27]
private noncomputable def box923 : List (Fin 30) := [5,6,8,15,20,24,26]
private noncomputable def box924 : List (Fin 30) := [2,7,11,14,22,25,26]
private noncomputable def box925 : List (Fin 30) := [4,7,10,14,17,22,26]
private noncomputable def box926 : List (Fin 30) := [4,7,8,15,19,25,26]
private noncomputable def box927 : List (Fin 30) := [4,8,9,11,19,25,27]
private noncomputable def box928 : List (Fin 30) := [2,8,11,14,20,22,27]
private noncomputable def box929 : List (Fin 30) := [4,7,11,14,17,23,25]
private noncomputable def box930 : List (Fin 30) := [2,6,11,14,20,25,27]
private noncomputable def box931 : List (Fin 30) := [2,7,11,16,17,25,27]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(120,box921),(30,box922),(420,box920),(420,box14),(120,box923),(60,box924),(60,box793),(150,box925),(60,box926),(60,box927),(30,box928),(90,box164),(90,box929),(30,box930),(60,box931)] [] 420
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box932 : List (Fin 30) := [2,4,8,13,18,23,27]
private noncomputable def pos138 := box932 :: pos136
private noncomputable def neg138 := box932 :: seedNeg
private noncomputable def mask138 := fullMask 1 box932 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box932 ||| a) eq136
private noncomputable def box933 : List (Fin 30) := [1,6,10,15,19,26,29]
private noncomputable def box934 : List (Fin 30) := [6,9,10,15,17,20,24]
private noncomputable def box935 : List (Fin 30) := [3,7,10,14,17,25,26]
private noncomputable def box936 : List (Fin 30) := [3,9,11,13,17,22,26]
private noncomputable def box937 : List (Fin 30) := [1,6,9,15,21,25,29]
private noncomputable def box938 : List (Fin 30) := [1,7,11,14,20,24,29]
private noncomputable def box939 : List (Fin 30) := [1,6,11,14,22,24,29]
private noncomputable def box940 : List (Fin 30) := [6,9,10,11,18,22,26]
private noncomputable def box941 : List (Fin 30) := [3,8,9,18,20,22,25]
private noncomputable def box942 : List (Fin 30) := [1,7,9,17,20,24,29]
private noncomputable def box943 : List (Fin 30) := [3,7,10,15,19,23,25]
private noncomputable def box944 : List (Fin 30) := [3,6,11,15,17,24,26]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(30,box933),(420,box14),(420,box932),(60,box934),(210,box935),(90,box936),(120,box937),(120,box938),(120,box939),(60,box940),(30,box941),(30,box942),(60,box943),(30,box944)] [] 420
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box945 : List (Fin 30) := [0,1,9,17,23,27,29]
private noncomputable def pos140 := box945 :: pos138
private noncomputable def neg140 := box945 :: seedNeg
private noncomputable def mask140 := fullMask 1 box945 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box945 ||| a) eq138
private noncomputable def box946 : List (Fin 30) := [4,7,10,13,18,22,25]
private noncomputable def box947 : List (Fin 30) := [4,7,10,14,17,22,25]
private noncomputable def box948 : List (Fin 30) := [2,6,8,12,20,25,29]
private noncomputable def box949 : List (Fin 30) := [4,6,8,14,18,24,27]
private noncomputable def box950 : List (Fin 30) := [3,6,10,14,16,22,28]
private noncomputable def box951 : List (Fin 30) := [3,7,11,13,18,22,26]
private noncomputable def box952 : List (Fin 30) := [2,8,11,14,19,24,26]
private noncomputable def box953 : List (Fin 30) := [3,8,11,15,16,21,26]
private noncomputable def box954 : List (Fin 30) := [2,6,10,17,20,24,26]
private noncomputable def box955 : List (Fin 30) := [2,6,10,15,19,24,27]
private noncomputable def box956 : List (Fin 30) := [2,5,8,15,21,25,28]
private noncomputable def box957 : List (Fin 30) := [5,6,9,15,18,22,25]
private noncomputable def box958 : List (Fin 30) := [6,8,10,13,15,22,25]
private noncomputable def box959 : List (Fin 30) := [2,6,8,14,23,24,28]
private noncomputable def box960 : List (Fin 30) := [4,6,9,14,20,23,25]
private noncomputable def box961 : List (Fin 30) := [4,8,10,13,18,23,24]
private noncomputable def box962 : List (Fin 30) := [4,8,11,14,18,22,23]
private noncomputable def box963 : List (Fin 30) := [2,8,12,15,19,21,26]
private noncomputable def box964 : List (Fin 30) := [2,7,12,16,20,22,25]
private noncomputable def box965 : List (Fin 30) := [4,7,11,15,18,20,24]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(4200,box945),(60,box533),(1410,box946),(360,box947),(630,box948),(300,box949),(30,box950),(3660,box14),(2040,box951),(2040,box952),(780,box953),(210,box954),(330,box955),(930,box956),(240,box957),(510,box958),(210,box959),(390,box960),(1050,box216),(930,box811),(870,box961),(570,box962),(120,box963),(360,box964),(870,box965)] [(2400,box15)] 4830
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box966 : List (Fin 30) := [1,2,8,17,22,27,29]
private noncomputable def pos142 := box966 :: pos140
private noncomputable def neg142 := box966 :: seedNeg
private noncomputable def mask142 : Nat := unionDigits% 30 1 1 mask126 [3,4,7,11,17,20,26] [1,2,7,11,23,26,27] [1,4,7,10,15,25,29] [1,2,6,11,23,26,29] [1,3,9,13,18,23,29] [2,4,8,13,18,23,27] [0,1,9,17,23,27,29] [1,2,8,17,22,27,29]
private theorem cached142 : fullMask 1 box966 ||| mask140 = mask142 := by decide +kernel
private theorem eq142 : fullUnion 1 pos142 = mask142 := (congrArg (fun a => fullMask 1 box966 ||| a) eq140).trans cached142
private noncomputable def box967 : List (Fin 30) := [3,9,10,11,20,24,26]
private noncomputable def box968 : List (Fin 30) := [3,7,9,14,18,23,26]
private noncomputable def box969 : List (Fin 30) := [4,6,10,13,18,23,25]
private noncomputable def box970 : List (Fin 30) := [4,8,10,14,15,20,26]
private noncomputable def box971 : List (Fin 30) := [4,6,11,14,15,23,26]
private noncomputable def box972 : List (Fin 30) := [4,8,11,13,15,21,25]
private noncomputable def box973 : List (Fin 30) := [3,7,11,14,17,22,25]
private noncomputable def box974 : List (Fin 30) := [4,7,10,14,17,20,25]
private noncomputable def box975 : List (Fin 30) := [1,7,10,15,18,24,29]
private noncomputable def box976 : List (Fin 30) := [3,6,9,13,20,24,26]
private noncomputable def box977 : List (Fin 30) := [2,6,11,13,20,24,27]
private noncomputable def box978 : List (Fin 30) := [3,6,9,15,20,24,25]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(30,box967),(210,box14),(90,box968),(60,box969),(150,box966),(30,box970),(30,box971),(60,box972),(30,box973),(30,box974),(60,box975),(30,box976),(60,box977),(30,box978)] [] 210
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box979 : List (Fin 30) := [2,3,8,15,22,27,29]
private noncomputable def box980 : List (Fin 30) := [1,5,11,15,20,22,29]
private noncomputable def box981 : List (Fin 30) := [1,5,10,18,23,24,27]
private noncomputable def box982 : List (Fin 30) := [3,9,11,13,15,19,26]
private noncomputable def box983 : List (Fin 30) := [4,7,8,10,14,22,29]
private noncomputable def box984 : List (Fin 30) := [2,8,10,14,18,21,26]
private noncomputable def box985 : List (Fin 30) := [4,6,8,14,18,22,25]
private noncomputable def box986 : List (Fin 30) := [4,6,9,13,17,21,25]
private noncomputable def box987 : List (Fin 30) := [3,6,9,14,17,22,26]
private noncomputable def box988 : List (Fin 30) := [3,6,8,9,18,25,29]
private noncomputable def box989 : List (Fin 30) := [3,7,9,14,17,22,25]
private noncomputable def box990 : List (Fin 30) := [1,6,9,14,18,25,29]
private noncomputable def box991 : List (Fin 30) := [2,6,7,14,20,24,28]
private noncomputable def box992 : List (Fin 30) := [2,7,11,13,17,24,26]
private noncomputable def box993 : List (Fin 30) := [1,4,13,18,22,24,27]
private noncomputable def box994 : List (Fin 30) := [1,4,10,20,23,26,27]
private noncomputable def box995 : List (Fin 30) := [1,4,11,15,20,25,29]
private noncomputable def leaf144 : SignCertificate.Tree 30 := .leaf [(30,box979),(30,box980),(90,box981),(90,box982),(420,box14),(90,box983),(180,box984),(30,box985),(30,box986),(90,box987),(90,box988),(120,box989),(30,box990),(30,box991),(180,box992),(120,box993),(30,box994),(120,box995)] [] 420
private theorem checked144 : leaf144.checkCount tally 6 475020 mask142 pos142 seedNeg := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf144 thresholdOK eq142 checked144
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 seedNeg := SignCertificate.splitExcludes box966 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 seedNeg := SignCertificate.splitExcludes box945 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 seedNeg := SignCertificate.splitExcludes box932 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 seedNeg := SignCertificate.splitExcludes box920 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 seedNeg := SignCertificate.splitExcludes box907 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 seedNeg := SignCertificate.splitExcludes box896 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.splitExcludes box878 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box869 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos98 seedNeg := SignCertificate.splitExcludes box862 (by decide) ok128 ok127
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 seedNeg := SignCertificate.splitExcludes box653 (by decide) ok126 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 seedNeg := SignCertificate.splitExcludes box645 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 seedNeg := SignCertificate.splitExcludes box636 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 seedNeg := SignCertificate.splitExcludes box626 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 seedNeg := SignCertificate.splitExcludes box616 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box604 (by decide) ok90 ok89
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok88 ok1

theorem region11 : SignCertificate.Excludes 29 6 [[0,7,9,19,20,23,27],[1,4,10,14,17,22,25],[1,3,6,9,20,24,27],[1,3,7,9,13,22,29],[0,4,11,14,18,26,28],[0,8,10,16,17,24,27],[0,3,6,13,19,23,29],[1,6,8,11,17,23,25],[2,4,8,11,15,23,25],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,5,12,16,19,21,28]] := ok0

end MMSConjecture.N30K7
