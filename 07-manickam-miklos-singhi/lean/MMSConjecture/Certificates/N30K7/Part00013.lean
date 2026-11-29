import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,3,10,16,21,26,27]
private noncomputable def box1 : List (Fin 30) := [3,4,8,14,17,20,23]
private noncomputable def box2 : List (Fin 30) := [1,5,9,11,15,20,25]
private noncomputable def box3 : List (Fin 30) := [1,2,5,7,17,21,29]
private noncomputable def box4 : List (Fin 30) := [3,5,7,10,14,17,21]
private noncomputable def box5 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box6 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box7 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box8 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box9 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box10 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box11 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11]
private noncomputable def box12 : List (Fin 30) := [0,6,9,13,16,25,28]
private noncomputable def box13 : List (Fin 30) := [0,7,12,15,19,25,26]
private noncomputable def box14 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box12,box13,box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [3,4,8,14,17,20,23] [0,3,10,16,21,26,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box15 : List (Fin 30) := [0,6,10,15,19,21,29]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 30) := [2,4,6,10,17,21,28]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 30) := [2,11,12,14,21,24,27]
private noncomputable def box18 : List (Fin 30) := [5,11,13,19,21,22,24]
private noncomputable def box19 : List (Fin 30) := [9,12,14,15,20,22,24]
private noncomputable def box20 : List (Fin 30) := [1,11,12,14,22,24,29]
private noncomputable def box21 : List (Fin 30) := [3,9,11,16,21,23,26]
private noncomputable def box22 : List (Fin 30) := [3,9,13,14,20,24,26]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(60,box17),(60,box12),(1140,box16),(120,box18),(570,box13),(570,box14),(60,box19),(60,box20),(30,box21),(30,box22)] [] 630
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box23 : List (Fin 30) := [2,4,8,12,20,22,25]
private noncomputable def pos3 := box23 :: pos1
private noncomputable def neg3 := box23 :: neg0
private noncomputable def mask3 := fullMask 1 box23 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box23 ||| a) eq1
private noncomputable def box24 : List (Fin 30) := [3,6,11,16,18,24,28]
private noncomputable def box25 : List (Fin 30) := [3,5,13,17,18,23,29]
private noncomputable def box26 : List (Fin 30) := [4,7,11,15,17,24,27]
private noncomputable def box27 : List (Fin 30) := [4,7,10,15,18,24,27]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(150,box12),(300,box23),(150,box15),(60,box24),(60,box25),(120,box14),(30,box26),(30,box27)] [] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box28 : List (Fin 30) := [0,4,5,15,19,25,29]
private noncomputable def pos5 := box28 :: pos3
private noncomputable def neg5 := box28 :: neg0
private noncomputable def mask5 := fullMask 1 box28 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box28 ||| a) eq3
private noncomputable def box29 : List (Fin 30) := [3,7,10,13,17,21,24]
private noncomputable def pos6 := box29 :: pos3
private noncomputable def neg6 := box29 :: neg5
private noncomputable def mask6 := fullMask 1 box29 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box29 ||| a) eq3
private noncomputable def box30 : List (Fin 30) := [2,8,11,19,20,22,28]
private noncomputable def box31 : List (Fin 30) := [2,10,12,19,20,22,27]
private noncomputable def box32 : List (Fin 30) := [2,11,12,18,21,23,26]
private noncomputable def box33 : List (Fin 30) := [6,9,10,12,21,23,27]
private noncomputable def box34 : List (Fin 30) := [2,8,11,17,22,23,27]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(210,box28),(90,box14),(180,box12),(240,box29),(30,box30),(60,box31),(30,box32),(30,box33),(60,box34)] [(30,box0)] 210
private theorem checked7 : leaf7.checkCount tally 6 475020 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box35 : List (Fin 30) := [1,4,7,13,16,24,27]
private noncomputable def pos8 := box35 :: pos6
private noncomputable def neg8 := box35 :: neg5
private noncomputable def mask8 := fullMask 1 box35 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box35 ||| a) eq6
private noncomputable def box36 : List (Fin 30) := [2,8,9,17,21,23,28]
private noncomputable def box37 : List (Fin 30) := [3,8,11,14,20,23,27]
private noncomputable def box38 : List (Fin 30) := [3,11,13,17,19,23,25]
private noncomputable def box39 : List (Fin 30) := [5,8,10,14,20,23,26]
private noncomputable def box40 : List (Fin 30) := [3,10,11,12,21,23,28]
private noncomputable def box41 : List (Fin 30) := [3,8,11,17,20,23,26]
private noncomputable def box42 : List (Fin 30) := [3,9,12,17,19,22,26]
private noncomputable def box43 : List (Fin 30) := [2,10,11,18,22,23,26]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(30,box36),(30,box37),(60,box28),(30,box38),(60,box12),(690,box35),(30,box39),(360,box15),(90,box40),(60,box41),(300,box42),(120,box43),(30,box14)] [(90,box0)] 420
private theorem checked9 : leaf9.checkCount tally 6 475020 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box44 : List (Fin 30) := [1,3,10,16,20,22,27]
private noncomputable def pos10 := box44 :: pos8
private noncomputable def neg10 := box44 :: neg5
private noncomputable def mask10 := fullMask 1 box44 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box44 ||| a) eq8
private noncomputable def box45 : List (Fin 30) := [6,8,10,14,18,24,26]
private noncomputable def box46 : List (Fin 30) := [2,7,10,12,21,24,29]
private noncomputable def box47 : List (Fin 30) := [4,9,12,15,19,21,26]
private noncomputable def box48 : List (Fin 30) := [5,8,12,13,18,24,26]
private noncomputable def box49 : List (Fin 30) := [4,8,12,16,19,21,26]
private noncomputable def box50 : List (Fin 30) := [4,7,12,14,20,23,26]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(120,box28),(210,box12),(390,box44),(90,box45),(30,box46),(60,box15),(30,box47),(90,box48),(30,box49),(30,box50)] [(180,box0)] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box51 : List (Fin 30) := [2,7,11,17,18,21,23]
private noncomputable def pos12 := box51 :: pos10
private noncomputable def neg12 := box51 :: neg5
private noncomputable def mask12 := fullMask 1 box51 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box51 ||| a) eq10
private noncomputable def box52 : List (Fin 30) := [4,7,9,10,22,24,29]
private noncomputable def box53 : List (Fin 30) := [7,9,12,14,22,23,24]
private noncomputable def box54 : List (Fin 30) := [3,9,10,15,18,22,28]
private noncomputable def box55 : List (Fin 30) := [3,9,11,14,20,24,26]
private noncomputable def box56 : List (Fin 30) := [3,10,12,13,19,23,27]
private noncomputable def box57 : List (Fin 30) := [3,8,12,14,20,22,27]
private noncomputable def box58 : List (Fin 30) := [5,8,10,12,19,24,27]
private noncomputable def box59 : List (Fin 30) := [3,8,10,14,20,24,27]
private noncomputable def box60 : List (Fin 30) := [3,9,10,14,19,24,27]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(600,box28),(30,box52),(90,box53),(30,box54),(660,box51),(60,box14),(600,box12),(60,box55),(30,box56),(300,box57),(60,box58),(60,box59),(120,box60)] [] 630
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box61 : List (Fin 30) := [1,4,7,10,17,19,29]
private noncomputable def pos14 := box61 :: pos12
private noncomputable def neg14 := box61 :: neg5
private noncomputable def mask14 := fullMask 1 box61 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box61 ||| a) eq12
private noncomputable def box62 : List (Fin 30) := [2,6,14,17,20,23,27]
private noncomputable def box63 : List (Fin 30) := [3,7,13,14,21,24,26]
private noncomputable def box64 : List (Fin 30) := [2,5,12,19,22,24,27]
private noncomputable def box65 : List (Fin 30) := [5,8,11,15,17,22,26]
private noncomputable def box66 : List (Fin 30) := [3,11,14,15,20,21,26]
private noncomputable def box67 : List (Fin 30) := [3,8,11,15,21,23,26]
private noncomputable def box68 : List (Fin 30) := [3,11,14,18,21,23,24]
private noncomputable def box69 : List (Fin 30) := [3,9,12,15,18,23,26]
private noncomputable def box70 : List (Fin 30) := [5,10,12,14,18,22,25]
private noncomputable def box71 : List (Fin 30) := [2,8,13,15,18,22,28]
private noncomputable def box72 : List (Fin 30) := [2,5,13,19,21,24,27]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(30,box62),(30,box14),(210,box61),(180,box12),(30,box63),(120,box64),(30,box65),(30,box66),(90,box67),(30,box68),(30,box69),(30,box70),(30,box71),(30,box72)] [] 210
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box73 : List (Fin 30) := [2,7,9,11,16,17,27]
private noncomputable def pos16 := box73 :: pos14
private noncomputable def neg16 := box73 :: neg5
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [2,4,6,10,17,21,28] [2,4,8,12,20,22,25] [3,7,10,13,17,21,24] [1,4,7,13,16,24,27] [1,3,10,16,20,22,27] [2,7,11,17,18,21,23] [1,4,7,10,17,19,29] [2,7,9,11,16,17,27]
private theorem cached16 : fullMask 1 box73 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box73 ||| a) eq14).trans cached16
private noncomputable def box74 : List (Fin 30) := [1,9,13,19,21,24,26]
private noncomputable def box75 : List (Fin 30) := [1,11,13,18,22,23,26]
private noncomputable def box76 : List (Fin 30) := [6,8,13,14,22,23,24]
private noncomputable def box77 : List (Fin 30) := [3,6,8,14,21,24,28]
private noncomputable def box78 : List (Fin 30) := [3,10,12,14,20,22,26]
private noncomputable def box79 : List (Fin 30) := [3,6,12,17,21,23,26]
private noncomputable def box80 : List (Fin 30) := [1,6,13,18,22,23,28]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(210,box28),(300,box73),(90,box74),(60,box75),(60,box76),(60,box77),(30,box78),(30,box79),(60,box80)] [] 210
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box81 : List (Fin 30) := [1,3,5,10,19,26,28]
private noncomputable def pos18 := box81 :: pos16
private noncomputable def neg18 := box81 :: neg5
private noncomputable def mask18 := fullMask 1 box81 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box81 ||| a) eq16
private noncomputable def box82 : List (Fin 30) := [4,9,12,16,17,23,25]
private noncomputable def box83 : List (Fin 30) := [4,10,13,14,18,22,25]
private noncomputable def box84 : List (Fin 30) := [4,8,13,14,21,22,25]
private noncomputable def box85 : List (Fin 30) := [6,10,13,15,17,22,24]
private noncomputable def box86 : List (Fin 30) := [7,10,12,16,17,22,24]
private noncomputable def box87 : List (Fin 30) := [2,7,14,16,18,24,27]
private noncomputable def box88 : List (Fin 30) := [2,7,12,14,21,24,27]
private noncomputable def box89 : List (Fin 30) := [4,7,14,16,17,21,27]
private noncomputable def box90 : List (Fin 30) := [2,7,13,17,21,22,27]
private noncomputable def box91 : List (Fin 30) := [4,9,14,16,19,22,24]
private noncomputable def box92 : List (Fin 30) := [6,9,12,15,17,21,25]
private noncomputable def box93 : List (Fin 30) := [2,9,14,17,21,23,25]
private noncomputable def box94 : List (Fin 30) := [5,9,13,15,17,21,25]
private noncomputable def box95 : List (Fin 30) := [4,11,13,17,20,21,24]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(600,box81),(360,box14),(240,box15),(60,box28),(120,box12),(30,box82),(30,box83),(60,box84),(30,box85),(60,box86),(30,box87),(90,box88),(30,box89),(90,box90),(150,box91),(60,box92),(30,box93),(30,box94),(60,box95)] [(180,box0),(180,box6)] 420
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box96 : List (Fin 30) := [1,2,5,11,19,25,29]
private noncomputable def pos20 := box96 :: pos18
private noncomputable def neg20 := box96 :: neg5
private noncomputable def mask20 := fullMask 1 box96 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box96 ||| a) eq18
private noncomputable def box97 : List (Fin 30) := [8,10,12,16,17,21,24]
private noncomputable def box98 : List (Fin 30) := [3,10,14,18,20,22,24]
private noncomputable def box99 : List (Fin 30) := [3,7,10,13,21,22,28]
private noncomputable def box100 : List (Fin 30) := [4,7,9,15,17,24,27]
private noncomputable def box101 : List (Fin 30) := [4,8,10,14,17,24,26]
private noncomputable def box102 : List (Fin 30) := [4,6,10,15,21,23,26]
private noncomputable def box103 : List (Fin 30) := [4,6,9,14,17,23,28]
private noncomputable def box104 : List (Fin 30) := [4,7,10,16,20,22,26]
private noncomputable def box105 : List (Fin 30) := [3,7,10,16,20,24,26]
private noncomputable def box106 : List (Fin 30) := [3,6,8,14,20,24,28]
private noncomputable def box107 : List (Fin 30) := [3,8,12,15,17,24,26]
private noncomputable def box108 : List (Fin 30) := [4,7,12,15,20,21,26]
private noncomputable def box109 : List (Fin 30) := [6,9,13,15,17,22,24]
private noncomputable def box110 : List (Fin 30) := [4,7,13,15,17,21,27]
private noncomputable def box111 : List (Fin 30) := [3,7,10,15,19,23,27]
private noncomputable def box112 : List (Fin 30) := [3,8,10,14,21,22,27]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(2100,box96),(150,box97),(780,box12),(1320,box14),(780,box98),(540,box99),(270,box100),(30,box101),(90,box102),(600,box103),(60,box104),(90,box105),(180,box106),(150,box107),(900,box108),(450,box109),(150,box110),(90,box111),(270,box112)] [] 2100
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box113 : List (Fin 30) := [3,7,8,12,20,23,24]
private noncomputable def pos22 := box113 :: pos20
private noncomputable def neg22 := box113 :: neg5
private noncomputable def mask22 := fullMask 1 box113 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box113 ||| a) eq20
private noncomputable def box114 : List (Fin 30) := [2,10,14,16,18,21,27]
private noncomputable def box115 : List (Fin 30) := [2,10,11,14,18,22,28]
private noncomputable def box116 : List (Fin 30) := [2,8,10,19,21,22,27]
private noncomputable def box117 : List (Fin 30) := [5,8,10,14,17,22,26]
private noncomputable def box118 : List (Fin 30) := [4,9,10,16,17,22,26]
private noncomputable def box119 : List (Fin 30) := [1,11,12,18,21,22,27]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(210,box113),(180,box28),(180,box12),(150,box114),(30,box15),(30,box115),(30,box116),(30,box117),(30,box118),(30,box119)] [] 210
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box120 : List (Fin 30) := [2,3,11,16,20,22,27]
private noncomputable def pos24 := box120 :: pos22
private noncomputable def neg24 := box120 :: neg5
private noncomputable def mask24 := fullMask 1 box120 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box120 ||| a) eq22
private noncomputable def box121 : List (Fin 30) := [4,8,11,14,18,21,26]
private noncomputable def box122 : List (Fin 30) := [5,9,12,14,18,23,24]
private noncomputable def box123 : List (Fin 30) := [6,8,12,14,18,23,24]
private noncomputable def box124 : List (Fin 30) := [5,7,10,12,19,24,26]
private noncomputable def box125 : List (Fin 30) := [4,8,10,13,18,23,26]
private noncomputable def box126 : List (Fin 30) := [1,7,10,16,21,24,28]
private noncomputable def box127 : List (Fin 30) := [1,7,12,14,21,24,28]
private noncomputable def box128 : List (Fin 30) := [5,8,9,14,17,23,26]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(30,box121),(210,box120),(150,box12),(90,box15),(120,box28),(30,box122),(90,box123),(30,box124),(60,box125),(30,box126),(30,box127),(30,box128)] [] 210
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box129 : List (Fin 30) := [2,7,11,17,21,22,24]
private noncomputable def pos26 := box129 :: pos24
private noncomputable def neg26 := box129 :: neg5
private noncomputable def mask26 := fullMask 1 box129 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box129 ||| a) eq24
private noncomputable def box130 : List (Fin 30) := [6,8,10,12,18,20,27]
private noncomputable def box131 : List (Fin 30) := [3,6,8,13,17,23,29]
private noncomputable def box132 : List (Fin 30) := [3,8,13,14,20,23,25]
private noncomputable def box133 : List (Fin 30) := [3,8,12,14,15,20,29]
private noncomputable def box134 : List (Fin 30) := [3,8,10,13,16,23,28]
private noncomputable def box135 : List (Fin 30) := [3,9,10,15,18,23,26]
private noncomputable def box136 : List (Fin 30) := [2,9,12,14,20,23,26]
private noncomputable def box137 : List (Fin 30) := [3,10,12,14,18,20,27]
private noncomputable def box138 : List (Fin 30) := [3,6,11,14,19,23,27]
private noncomputable def box139 : List (Fin 30) := [4,8,9,14,18,23,26]
private noncomputable def box140 : List (Fin 30) := [3,8,10,14,19,22,27]
private noncomputable def box141 : List (Fin 30) := [3,9,12,14,19,21,26]
private noncomputable def box142 : List (Fin 30) := [1,8,12,14,18,24,28]
private noncomputable def box143 : List (Fin 30) := [5,7,10,12,19,23,26]
private noncomputable def box144 : List (Fin 30) := [6,9,12,14,18,20,24]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(180,box130),(1410,box12),(1740,box28),(1740,box129),(30,box131),(60,box132),(60,box133),(480,box14),(390,box134),(30,box135),(150,box136),(630,box137),(150,box138),(150,box139),(60,box15),(450,box140),(90,box141),(90,box142),(150,box143),(60,box144)] [] 1890
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box145 : List (Fin 30) := [1,8,12,16,20,22,26]
private noncomputable def pos28 := box145 :: pos26
private noncomputable def neg28 := box145 :: neg5
private noncomputable def mask28 := fullMask 1 box145 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box145 ||| a) eq26
private noncomputable def box146 : List (Fin 30) := [1,7,11,16,19,23,28]
private noncomputable def box147 : List (Fin 30) := [5,9,11,14,17,21,24]
private noncomputable def box148 : List (Fin 30) := [3,7,10,15,18,22,27]
private noncomputable def box149 : List (Fin 30) := [2,6,11,13,17,24,28]
private noncomputable def box150 : List (Fin 30) := [3,7,10,13,18,23,27]
private noncomputable def box151 : List (Fin 30) := [2,6,10,14,21,24,27]
private noncomputable def box152 : List (Fin 30) := [3,6,9,14,20,23,27]
private noncomputable def box153 : List (Fin 30) := [3,10,11,14,18,21,26]
private noncomputable def box154 : List (Fin 30) := [2,4,8,18,22,24,28]
private noncomputable def box155 : List (Fin 30) := [1,4,9,18,20,24,29]
private noncomputable def box156 : List (Fin 30) := [2,6,8,14,17,23,29]
private noncomputable def box157 : List (Fin 30) := [2,7,9,14,21,24,27]
private noncomputable def box158 : List (Fin 30) := [3,8,9,14,17,21,28]
private noncomputable def box159 : List (Fin 30) := [3,9,11,13,17,21,27]
private noncomputable def box160 : List (Fin 30) := [1,7,9,17,21,23,28]
private noncomputable def box161 : List (Fin 30) := [3,7,10,14,17,21,28]
private noncomputable def box162 : List (Fin 30) := [2,7,12,14,18,22,28]
private noncomputable def box163 : List (Fin 30) := [2,7,10,14,20,22,28]
private noncomputable def box164 : List (Fin 30) := [2,8,10,12,18,23,28]
private noncomputable def box165 : List (Fin 30) := [6,9,11,15,17,21,23]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(210,box146),(180,box15),(5070,box28),(390,box12),(4380,box145),(1110,box147),(450,box148),(2460,box149),(2460,box150),(270,box151),(900,box152),(1080,box153),(270,box154),(120,box155),(90,box156),(1230,box157),(240,box158),(150,box159),(570,box160),(180,box161),(300,box162),(60,box163),(780,box164),(450,box165)] [] 5460
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box166 : List (Fin 30) := [1,6,7,11,21,23,29]
private noncomputable def box167 : List (Fin 30) := [1,5,16,18,19,23,26]
private noncomputable def box168 : List (Fin 30) := [1,5,15,16,22,23,26]
private noncomputable def box169 : List (Fin 30) := [2,5,12,13,19,21,28]
private noncomputable def box170 : List (Fin 30) := [7,8,13,14,15,17,22]
private noncomputable def box171 : List (Fin 30) := [7,8,13,14,15,18,21]
private noncomputable def box172 : List (Fin 30) := [5,9,11,13,15,17,24]
private noncomputable def box173 : List (Fin 30) := [7,8,12,13,14,17,24]
private noncomputable def box174 : List (Fin 30) := [7,9,10,11,15,18,24]
private noncomputable def box175 : List (Fin 30) := [0,6,8,15,18,24,29]
private noncomputable def box176 : List (Fin 30) := [2,3,12,15,21,26,27]
private noncomputable def box177 : List (Fin 30) := [3,4,12,16,18,22,27]
private noncomputable def box178 : List (Fin 30) := [3,4,10,11,19,25,27]
private noncomputable def box179 : List (Fin 30) := [3,4,10,12,22,23,27]
private noncomputable def box180 : List (Fin 30) := [2,4,10,12,16,22,29]
private noncomputable def box181 : List (Fin 30) := [2,3,4,20,24,27,28]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(1500,box166),(1740,box167),(1050,box168),(330,box169),(960,box170),(960,box171),(1290,box172),(60,box173),(450,box174),(3240,box12),(1290,box175),(1620,box176),(180,box177),(1170,box178),(600,box179),(1620,box180),(840,box181)] [] 4410
private theorem checked30 : leaf30.checkCount tally 6 475020 mask28 pos28 neg5 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq28 checked30
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg5 := SignCertificate.splitExcludes box145 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg5 := SignCertificate.splitExcludes box129 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg5 := SignCertificate.splitExcludes box120 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg5 := SignCertificate.splitExcludes box113 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg5 := SignCertificate.splitExcludes box96 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg5 := SignCertificate.splitExcludes box81 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg5 := SignCertificate.splitExcludes box73 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg5 := SignCertificate.splitExcludes box61 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg5 := SignCertificate.splitExcludes box51 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg5 := SignCertificate.splitExcludes box44 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 neg5 := SignCertificate.splitExcludes box35 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.splitExcludes box29 (by decide) ok8 ok7
private noncomputable def box182 : List (Fin 30) := [3,5,9,11,14,18,24]
private noncomputable def pos31 := box182 :: pos5
private noncomputable def neg31 := box182 :: neg0
private noncomputable def mask31 := fullMask 1 box182 ||| mask5
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box182 ||| a) eq5
private noncomputable def box183 : List (Fin 30) := [2,7,12,17,20,22,28]
private noncomputable def box184 : List (Fin 30) := [2,7,8,16,23,27,28]
private noncomputable def box185 : List (Fin 30) := [2,4,12,19,22,27,28]
private noncomputable def box186 : List (Fin 30) := [2,4,8,21,23,28,29]
private noncomputable def box187 : List (Fin 30) := [2,4,14,17,22,24,29]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(120,box15),(270,box182),(30,box183),(30,box184),(150,box13),(120,box14),(60,box185),(60,box186),(30,box12),(30,box187)] [] 210
private theorem checked32 : leaf32.checkCount tally 6 475020 mask5 pos5 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos5 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq5 checked32
private noncomputable def box188 : List (Fin 30) := [2,4,8,12,17,22,27]
private noncomputable def pos33 := box188 :: pos31
private noncomputable def neg33 := box188 :: neg0
private noncomputable def mask33 := fullMask 1 box188 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box188 ||| a) eq31
private noncomputable def box189 : List (Fin 30) := [5,6,7,18,20,24,29]
private noncomputable def box190 : List (Fin 30) := [7,9,13,14,22,23,24]
private noncomputable def box191 : List (Fin 30) := [7,10,11,15,21,23,24]
private noncomputable def box192 : List (Fin 30) := [8,10,11,16,20,22,24]
private noncomputable def box193 : List (Fin 30) := [5,10,11,17,21,23,24]
private noncomputable def box194 : List (Fin 30) := [1,8,11,14,22,24,29]
private noncomputable def box195 : List (Fin 30) := [3,7,11,17,19,24,26]
private noncomputable def box196 : List (Fin 30) := [1,10,11,16,22,24,28]
private noncomputable def box197 : List (Fin 30) := [3,10,11,16,22,24,25]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(60,box189),(3870,box13),(690,box12),(8430,box188),(3870,box15),(90,box190),(60,box191),(360,box192),(750,box193),(690,box194),(540,box195),(120,box196),(270,box197)] [] 4620
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box198 : List (Fin 30) := [1,3,7,11,17,25,27]
private noncomputable def pos35 := box198 :: pos33
private noncomputable def neg35 := box198 :: neg0
private noncomputable def mask35 := fullMask 1 box198 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box198 ||| a) eq33
private noncomputable def box199 : List (Fin 30) := [4,10,15,16,19,22,24]
private noncomputable def box200 : List (Fin 30) := [4,9,14,16,21,22,24]
private noncomputable def box201 : List (Fin 30) := [4,10,12,18,20,22,24]
private noncomputable def box202 : List (Fin 30) := [5,13,14,19,20,22,23]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(60,box12),(30,box199),(150,box200),(30,box201),(210,box15),(420,box198),(60,box202)] [(60,box0)] 210
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box203 : List (Fin 30) := [2,5,8,14,18,21,24]
private noncomputable def pos37 := box203 :: pos35
private noncomputable def neg37 := box203 :: neg0
private noncomputable def mask37 := fullMask 1 box203 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box203 ||| a) eq35
private noncomputable def box204 : List (Fin 30) := [3,4,11,14,21,27,29]
private noncomputable def box205 : List (Fin 30) := [3,4,11,16,19,27,29]
private noncomputable def box206 : List (Fin 30) := [1,4,12,19,23,26,29]
private noncomputable def box207 : List (Fin 30) := [4,7,10,12,17,23,29]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(210,box12),(360,box203),(30,box204),(60,box205),(60,box206),(30,box15),(120,box14),(30,box207)] [] 210
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box208 : List (Fin 30) := [2,4,11,14,19,22,24]
private noncomputable def pos39 := box208 :: pos37
private noncomputable def neg39 := box208 :: neg0
private noncomputable def mask39 : Nat := unionDigits% 30 1 1 seedMask [2,4,6,10,17,21,28] [2,4,8,12,20,22,25] [0,4,5,15,19,25,29] [3,5,9,11,14,18,24] [2,4,8,12,17,22,27] [1,3,7,11,17,25,27] [2,5,8,14,18,21,24] [2,4,11,14,19,22,24]
private theorem cached39 : fullMask 1 box208 ||| mask37 = mask39 := by decide +kernel
private theorem eq39 : fullUnion 1 pos39 = mask39 := (congrArg (fun a => fullMask 1 box208 ||| a) eq37).trans cached39
private noncomputable def box209 : List (Fin 30) := [3,5,10,12,20,27,29]
private noncomputable def box210 : List (Fin 30) := [3,7,10,18,20,22,27]
private noncomputable def box211 : List (Fin 30) := [3,5,8,17,20,25,29]
private noncomputable def box212 : List (Fin 30) := [5,7,8,16,21,24,27]
private noncomputable def box213 : List (Fin 30) := [3,7,10,15,18,21,29]
private noncomputable def box214 : List (Fin 30) := [5,7,10,15,18,24,26]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(270,box208),(210,box12),(30,box209),(120,box14),(30,box210),(90,box15),(60,box211),(30,box212),(30,box213),(30,box214)] [] 210
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box215 : List (Fin 30) := [1,7,10,12,15,19,24]
private noncomputable def pos41 := box215 :: pos39
private noncomputable def neg41 := box215 :: neg0
private noncomputable def mask41 := fullMask 1 box215 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box215 ||| a) eq39
private noncomputable def box216 : List (Fin 30) := [2,4,12,15,23,25,29]
private noncomputable def box217 : List (Fin 30) := [3,5,15,17,22,23,27]
private noncomputable def box218 : List (Fin 30) := [4,5,13,18,20,23,27]
private noncomputable def box219 : List (Fin 30) := [2,5,13,20,22,23,28]
private noncomputable def box220 : List (Fin 30) := [2,4,9,17,22,26,29]
private noncomputable def box221 : List (Fin 30) := [3,5,8,13,21,27,29]
private noncomputable def box222 : List (Fin 30) := [3,4,8,15,23,27,29]
private noncomputable def box223 : List (Fin 30) := [2,4,14,18,21,26,28]
private noncomputable def box224 : List (Fin 30) := [4,5,8,17,21,23,29]
private noncomputable def box225 : List (Fin 30) := [3,5,11,17,22,25,27]
private noncomputable def box226 : List (Fin 30) := [3,4,10,14,22,26,29]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(1650,box215),(30,box216),(510,box217),(150,box218),(30,box219),(840,box12),(210,box15),(210,box220),(120,box221),(180,box222),(180,box223),(150,box224),(90,box225),(150,box226)] [] 1050
private theorem checked42 : leaf42.checkCount tally 6 475020 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box227 : List (Fin 30) := [2,4,8,15,18,20,26]
private noncomputable def pos43 := box227 :: pos41
private noncomputable def neg43 := box227 :: neg0
private noncomputable def mask43 := fullMask 1 box227 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box227 ||| a) eq41
private noncomputable def box228 : List (Fin 30) := [5,11,12,14,22,23,24]
private noncomputable def box229 : List (Fin 30) := [7,10,11,14,22,23,24]
private noncomputable def box230 : List (Fin 30) := [1,7,12,14,21,24,29]
private noncomputable def box231 : List (Fin 30) := [1,8,10,14,23,24,29]
private noncomputable def box232 : List (Fin 30) := [3,6,11,12,20,23,29]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(390,box227),(30,box14),(210,box12),(30,box15),(30,box228),(30,box229),(120,box230),(30,box231),(30,box232)] [] 210
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box233 : List (Fin 30) := [1,3,6,13,20,22,28]
private noncomputable def pos45 := box233 :: pos43
private noncomputable def neg45 := box233 :: neg0
private noncomputable def mask45 := fullMask 1 box233 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box233 ||| a) eq43
private noncomputable def box234 : List (Fin 30) := [6,9,11,12,18,24,26]
private noncomputable def box235 : List (Fin 30) := [4,9,10,15,17,24,26]
private noncomputable def box236 : List (Fin 30) := [5,9,11,13,17,19,29]
private noncomputable def box237 : List (Fin 30) := [2,8,11,16,19,24,27]
private noncomputable def box238 : List (Fin 30) := [2,10,11,17,18,24,27]
private noncomputable def box239 : List (Fin 30) := [5,9,11,14,18,23,25]
private noncomputable def box240 : List (Fin 30) := [5,9,12,14,17,21,26]
private noncomputable def box241 : List (Fin 30) := [5,9,11,15,17,21,26]
private noncomputable def box242 : List (Fin 30) := [4,8,10,16,17,25,26]
private noncomputable def box243 : List (Fin 30) := [4,8,10,13,17,24,27]
private noncomputable def box244 : List (Fin 30) := [4,8,10,12,18,25,27]
private noncomputable def box245 : List (Fin 30) := [2,5,10,16,19,25,29]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(1230,box233),(150,box15),(450,box14),(240,box13),(60,box234),(210,box235),(30,box236),(150,box237),(30,box238),(240,box239),(30,box240),(270,box241),(30,box242),(150,box243),(60,box244),(270,box245)] [] 840
private theorem checked46 : leaf46.checkCount tally 6 475020 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box246 : List (Fin 30) := [0,8,12,18,20,21,24]
private noncomputable def pos47 := box246 :: pos45
private noncomputable def neg47 := box246 :: neg0
private noncomputable def mask47 := fullMask 1 box246 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box246 ||| a) eq45
private noncomputable def box247 : List (Fin 30) := [3,4,7,11,19,23,26]
private noncomputable def pos48 := box247 :: pos45
private noncomputable def neg48 := box247 :: neg47
private noncomputable def mask48 := fullMask 1 box247 ||| mask45
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box247 ||| a) eq45
private noncomputable def box248 : List (Fin 30) := [2,5,13,14,18,26,29]
private noncomputable def box249 : List (Fin 30) := [5,9,12,15,16,20,27]
private noncomputable def box250 : List (Fin 30) := [2,9,13,15,17,21,29]
private noncomputable def box251 : List (Fin 30) := [2,5,15,17,21,26,27]
private noncomputable def box252 : List (Fin 30) := [3,5,10,17,21,22,29]
private noncomputable def box253 : List (Fin 30) := [1,5,9,17,22,27,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(750,box247),(510,box246),(660,box12),(120,box248),(30,box249),(360,box250),(150,box251),(60,box15),(30,box252),(30,box253)] [] 630
private theorem checked49 : leaf49.checkCount tally 6 475020 mask45 pos45 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos45 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq45 checked49
private noncomputable def box254 : List (Fin 30) := [3,4,7,9,14,23,28]
private noncomputable def pos50 := box254 :: pos48
private noncomputable def neg50 := box254 :: neg47
private noncomputable def mask50 := fullMask 1 box254 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box254 ||| a) eq48
private noncomputable def box255 : List (Fin 30) := [2,5,14,19,20,26,27]
private noncomputable def box256 : List (Fin 30) := [5,8,11,15,17,21,26]
private noncomputable def box257 : List (Fin 30) := [2,10,14,17,19,22,26]
private noncomputable def box258 : List (Fin 30) := [2,11,13,17,19,22,26]
private noncomputable def box259 : List (Fin 30) := [2,5,13,17,22,25,27]
private noncomputable def box260 : List (Fin 30) := [2,5,14,17,21,26,27]
private noncomputable def box261 : List (Fin 30) := [5,6,11,16,18,22,27]
private noncomputable def box262 : List (Fin 30) := [1,5,11,17,20,26,29]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(30,box255),(30,box256),(120,box12),(150,box246),(210,box254),(60,box15),(30,box257),(30,box258),(30,box237),(30,box14),(30,box13),(60,box259),(30,box260),(30,box261),(30,box262)] [] 210
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box263 : List (Fin 30) := [4,5,7,11,15,19,27]
private noncomputable def pos52 := box263 :: pos50
private noncomputable def neg52 := box263 :: neg47
private noncomputable def mask52 := fullMask 1 box263 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box263 ||| a) eq50
private noncomputable def box264 : List (Fin 30) := [2,3,13,17,22,26,29]
private noncomputable def box265 : List (Fin 30) := [2,9,10,16,21,23,27]
private noncomputable def box266 : List (Fin 30) := [2,8,10,20,21,24,26]
private noncomputable def box267 : List (Fin 30) := [3,9,12,14,18,23,26]
private noncomputable def box268 : List (Fin 30) := [3,9,10,18,22,23,25]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(420,box263),(390,box12),(60,box15),(390,box246),(300,box264),(90,box265),(30,box266),(90,box267),(30,box268)] [] 420
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box269 : List (Fin 30) := [1,5,11,15,19,21,24]
private noncomputable def pos54 := box269 :: pos52
private noncomputable def neg54 := box269 :: neg47
private noncomputable def mask54 := fullMask 1 box269 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box269 ||| a) eq52
private noncomputable def box270 : List (Fin 30) := [3,6,9,12,17,26,29]
private noncomputable def box271 : List (Fin 30) := [2,4,9,17,20,27,29]
private noncomputable def box272 : List (Fin 30) := [3,8,12,14,17,23,27]
private noncomputable def box273 : List (Fin 30) := [3,7,11,12,18,22,29]
private noncomputable def box274 : List (Fin 30) := [3,4,12,18,20,23,29]
private noncomputable def box275 : List (Fin 30) := [2,7,10,14,18,23,29]
private noncomputable def box276 : List (Fin 30) := [2,4,8,17,22,26,29]
private noncomputable def box277 : List (Fin 30) := [3,7,10,17,20,23,26]
private noncomputable def box278 : List (Fin 30) := [4,7,10,14,19,22,27]
private noncomputable def box279 : List (Fin 30) := [3,7,10,14,18,23,28]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(30,box246),(510,box269),(30,box270),(90,box271),(420,box12),(210,box272),(30,box273),(30,box274),(60,box275),(180,box276),(90,box277),(120,box278),(30,box279)] [(30,box6)] 420
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box280 : List (Fin 30) := [2,3,5,11,19,26,29]
private noncomputable def pos56 := box280 :: pos54
private noncomputable def neg56 := box280 :: neg47
private noncomputable def mask56 : Nat := unionDigits% 30 1 1 mask39 [1,7,10,12,15,19,24] [2,4,8,15,18,20,26] [1,3,6,13,20,22,28] [3,4,7,11,19,23,26] [3,4,7,9,14,23,28] [4,5,7,11,15,19,27] [1,5,11,15,19,21,24] [2,3,5,11,19,26,29]
private theorem cached56 : fullMask 1 box280 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box280 ||| a) eq54).trans cached56
private noncomputable def box281 : List (Fin 30) := [2,7,10,15,20,23,28]
private noncomputable def box282 : List (Fin 30) := [3,7,12,13,20,23,27]
private noncomputable def box283 : List (Fin 30) := [5,9,10,14,17,22,26]
private noncomputable def box284 : List (Fin 30) := [4,10,13,14,20,23,24]
private noncomputable def box285 : List (Fin 30) := [4,7,11,15,17,22,27]
private noncomputable def box286 : List (Fin 30) := [4,8,10,15,16,23,27]
private noncomputable def box287 : List (Fin 30) := [4,7,10,16,21,23,25]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(30,box281),(30,box282),(180,box280),(30,box283),(30,box14),(30,box15),(180,box246),(180,box12),(30,box284),(120,box285),(30,box286),(30,box287)] [] 210
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box288 : List (Fin 30) := [2,4,10,11,15,19,29]
private noncomputable def pos58 := box288 :: pos56
private noncomputable def neg58 := box288 :: neg47
private noncomputable def mask58 := fullMask 1 box288 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box288 ||| a) eq56
private noncomputable def box289 : List (Fin 30) := [1,6,11,17,24,26,27]
private noncomputable def box290 : List (Fin 30) := [4,6,11,14,20,23,26]
private noncomputable def box291 : List (Fin 30) := [3,7,12,14,19,23,26]
private noncomputable def box292 : List (Fin 30) := [5,7,10,14,18,22,26]
private noncomputable def box293 : List (Fin 30) := [3,4,7,17,23,26,29]
private noncomputable def box294 : List (Fin 30) := [3,5,7,17,22,24,29]
private noncomputable def box295 : List (Fin 30) := [3,5,12,17,21,23,27]
private noncomputable def box296 : List (Fin 30) := [3,5,11,19,21,23,27]
private noncomputable def box297 : List (Fin 30) := [4,5,8,18,23,25,27]
private noncomputable def box298 : List (Fin 30) := [2,7,10,16,21,23,27]
private noncomputable def box299 : List (Fin 30) := [2,7,8,18,22,26,27]
private noncomputable def box300 : List (Fin 30) := [3,7,8,16,22,24,27]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(30,box289),(690,box288),(180,box13),(630,box246),(840,box12),(90,box290),(60,box291),(120,box292),(30,box293),(120,box294),(540,box295),(30,box296),(30,box297),(30,box298),(120,box299),(60,box300)] [] 840
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box301 : List (Fin 30) := [3,5,10,14,17,22,24]
private noncomputable def pos60 := box301 :: pos58
private noncomputable def neg60 := box301 :: neg47
private noncomputable def mask60 := fullMask 1 box301 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box301 ||| a) eq58
private noncomputable def box302 : List (Fin 30) := [2,4,12,18,21,23,29]
private noncomputable def box303 : List (Fin 30) := [2,4,7,17,23,27,29]
private noncomputable def box304 : List (Fin 30) := [4,7,10,12,19,23,27]
private noncomputable def box305 : List (Fin 30) := [4,7,11,14,19,20,27]
private noncomputable def box306 : List (Fin 30) := [2,4,11,15,19,27,29]
private noncomputable def box307 : List (Fin 30) := [2,8,10,15,20,23,27]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(210,box301),(60,box15),(210,box12),(120,box246),(30,box302),(60,box303),(30,box276),(30,box304),(30,box305),(30,box306),(60,box307),(30,box13)] [] 210
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box308 : List (Fin 30) := [1,3,5,19,21,23,29]
private noncomputable def pos62 := box308 :: pos60
private noncomputable def neg62 := box308 :: neg47
private noncomputable def mask62 := fullMask 1 box308 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box308 ||| a) eq60
private noncomputable def box309 : List (Fin 30) := [4,8,10,17,18,20,26]
private noncomputable def box310 : List (Fin 30) := [4,7,9,14,18,22,27]
private noncomputable def box311 : List (Fin 30) := [5,7,11,14,17,20,27]
private noncomputable def box312 : List (Fin 30) := [5,7,12,14,18,19,27]
private noncomputable def box313 : List (Fin 30) := [3,8,11,14,17,22,27]
private noncomputable def box314 : List (Fin 30) := [2,10,11,15,18,23,26]
private noncomputable def box315 : List (Fin 30) := [2,8,12,15,17,23,27]
private noncomputable def box316 : List (Fin 30) := [4,9,11,15,17,19,27]
private noncomputable def box317 : List (Fin 30) := [5,8,11,15,16,20,26]
private noncomputable def box318 : List (Fin 30) := [4,8,10,14,16,24,26]
private noncomputable def box319 : List (Fin 30) := [4,7,11,14,16,24,26]
private noncomputable def box320 : List (Fin 30) := [4,8,10,12,17,20,29]
private noncomputable def box321 : List (Fin 30) := [4,11,12,13,17,20,26]
private noncomputable def box322 : List (Fin 30) := [2,7,12,15,20,22,27]
private noncomputable def box323 : List (Fin 30) := [4,7,12,15,17,21,26]
private noncomputable def box324 : List (Fin 30) := [4,8,11,12,17,22,27]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(8730,box308),(390,box15),(9060,box12),(390,box13),(2700,box246),(630,box309),(1470,box310),(1290,box311),(60,box312),(720,box313),(2940,box314),(480,box315),(1140,box316),(630,box317),(2940,box318),(1110,box319),(330,box320),(600,box321),(1650,box162),(3270,box322),(210,box323),(1020,box324)] [(1260,box6)] 9450
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box325 : List (Fin 30) := [2,3,8,11,15,25,29]
private noncomputable def pos64 := box325 :: pos62
private noncomputable def neg64 := box325 :: neg47
private noncomputable def mask64 := fullMask 1 box325 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box325 ||| a) eq62
private noncomputable def box326 : List (Fin 30) := [4,6,10,14,17,23,27]
private noncomputable def box327 : List (Fin 30) := [1,7,14,15,19,24,27]
private noncomputable def box328 : List (Fin 30) := [1,7,13,17,21,22,27]
private noncomputable def box329 : List (Fin 30) := [4,5,11,18,20,22,27]
private noncomputable def box330 : List (Fin 30) := [3,5,14,17,20,23,26]
private noncomputable def box331 : List (Fin 30) := [4,5,13,17,19,23,26]
private noncomputable def box332 : List (Fin 30) := [1,5,14,19,21,23,28]
private noncomputable def box333 : List (Fin 30) := [2,5,14,17,20,23,27]
private noncomputable def box334 : List (Fin 30) := [4,7,10,12,18,22,27]
private noncomputable def box335 : List (Fin 30) := [5,7,10,17,19,22,24]
private noncomputable def box336 : List (Fin 30) := [4,7,12,16,19,22,24]
private noncomputable def box337 : List (Fin 30) := [4,7,10,14,17,23,26]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(180,box325),(30,box15),(120,box246),(30,box326),(30,box327),(30,box328),(150,box12),(30,box329),(30,box330),(30,box331),(60,box332),(30,box333),(60,box334),(30,box335),(30,box336),(30,box337)] [] 210
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box338 : List (Fin 30) := [2,6,8,13,17,22,25]
private noncomputable def pos66 := box338 :: pos64
private noncomputable def neg66 := box338 :: neg47
private noncomputable def mask66 := fullMask 1 box338 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box338 ||| a) eq64
private noncomputable def box339 : List (Fin 30) := [3,4,10,13,19,27,29]
private noncomputable def box340 : List (Fin 30) := [4,9,11,12,17,20,27]
private noncomputable def box341 : List (Fin 30) := [1,5,11,18,19,24,29]
private noncomputable def box342 : List (Fin 30) := [1,5,12,19,20,24,28]
private noncomputable def box343 : List (Fin 30) := [4,5,11,12,20,24,28]
private noncomputable def box344 : List (Fin 30) := [4,7,11,15,16,20,27]
private noncomputable def box345 : List (Fin 30) := [3,5,11,15,19,23,28]
private noncomputable def box346 : List (Fin 30) := [4,5,11,16,19,23,27]
private noncomputable def box347 : List (Fin 30) := [3,5,11,12,19,24,29]
private noncomputable def box348 : List (Fin 30) := [1,3,11,16,23,27,29]
private noncomputable def box349 : List (Fin 30) := [1,5,12,15,20,24,29]
private noncomputable def box350 : List (Fin 30) := [1,4,10,15,21,27,29]
private noncomputable def box351 : List (Fin 30) := [3,4,11,14,19,25,29]
private noncomputable def box352 : List (Fin 30) := [3,4,9,14,20,26,29]
private noncomputable def box353 : List (Fin 30) := [3,4,10,16,19,24,29]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(1380,box12),(180,box339),(3720,box338),(120,box340),(180,box341),(420,box342),(60,box343),(1440,box246),(270,box344),(870,box345),(600,box346),(210,box347),(270,box348),(90,box13),(390,box349),(1290,box350),(150,box351),(30,box352),(30,box353)] [] 2730
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box354 : List (Fin 30) := [1,3,7,15,20,25,29]
private noncomputable def pos68 := box354 :: pos66
private noncomputable def neg68 := box354 :: neg47
private noncomputable def mask68 := fullMask 1 box354 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box354 ||| a) eq66
private noncomputable def box355 : List (Fin 30) := [2,4,12,17,19,23,29]
private noncomputable def box356 : List (Fin 30) := [4,10,12,15,18,19,24]
private noncomputable def box357 : List (Fin 30) := [1,6,10,14,22,24,28]
private noncomputable def box358 : List (Fin 30) := [2,5,11,17,22,23,27]
private noncomputable def box359 : List (Fin 30) := [3,5,10,14,19,22,29]
private noncomputable def box360 : List (Fin 30) := [2,7,10,14,19,22,28]
private noncomputable def box361 : List (Fin 30) := [4,8,10,13,17,21,26]
private noncomputable def box362 : List (Fin 30) := [5,8,10,14,17,19,26]
private noncomputable def box363 : List (Fin 30) := [2,8,11,14,17,23,27]
private noncomputable def box364 : List (Fin 30) := [3,8,10,12,19,24,26]
private noncomputable def box365 : List (Fin 30) := [4,8,11,14,19,21,24]
private noncomputable def box366 : List (Fin 30) := [4,8,11,12,18,21,26]
private noncomputable def box367 : List (Fin 30) := [2,5,12,14,18,23,29]
private noncomputable def box368 : List (Fin 30) := [4,5,10,16,19,23,27]
private noncomputable def box369 : List (Fin 30) := [3,7,10,14,18,22,27]
private noncomputable def box370 : List (Fin 30) := [2,5,9,18,22,24,27]
private noncomputable def box371 : List (Fin 30) := [2,5,10,17,21,24,27]
private noncomputable def box372 : List (Fin 30) := [3,6,10,17,19,23,26]
private noncomputable def box373 : List (Fin 30) := [4,6,10,12,17,23,28]
private noncomputable def box374 : List (Fin 30) := [4,9,10,12,16,23,26]
private noncomputable def box375 : List (Fin 30) := [4,9,12,13,17,19,26]
private noncomputable def box376 : List (Fin 30) := [3,6,12,14,18,22,27]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(2460,box355),(8790,box356),(1350,box357),(13530,box246),(34020,box12),(22890,box358),(30300,box354),(960,box359),(4530,box360),(5190,box361),(4110,box362),(1830,box363),(60,box364),(13350,box365),(2040,box366),(5370,box367),(3750,box368),(5280,box369),(1770,box370),(1260,box371),(180,box372),(210,box373),(1020,box15),(3420,box374),(900,box375),(3330,box376)] [] 40110
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box377 : List (Fin 30) := [3,8,11,12,16,19,25]
private noncomputable def pos70 := box377 :: pos68
private noncomputable def neg70 := box377 :: neg47
private noncomputable def mask70 := fullMask 1 box377 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box377 ||| a) eq68
private noncomputable def box378 : List (Fin 30) := [2,5,7,17,21,24,29]
private noncomputable def box379 : List (Fin 30) := [2,7,11,15,19,22,26]
private noncomputable def box380 : List (Fin 30) := [1,4,14,18,22,24,27]
private noncomputable def box381 : List (Fin 30) := [2,5,10,15,20,22,29]
private noncomputable def box382 : List (Fin 30) := [4,5,11,13,20,23,27]
private noncomputable def box383 : List (Fin 30) := [4,5,7,15,20,23,29]
private noncomputable def box384 : List (Fin 30) := [2,7,10,14,18,23,27]
private noncomputable def box385 : List (Fin 30) := [3,7,10,14,17,23,26]
private noncomputable def box386 : List (Fin 30) := [2,4,14,17,21,23,27]
private noncomputable def box387 : List (Fin 30) := [1,4,10,15,21,26,29]
private noncomputable def box388 : List (Fin 30) := [2,5,9,15,20,24,28]
private noncomputable def box389 : List (Fin 30) := [3,5,9,13,22,23,28]
private noncomputable def box390 : List (Fin 30) := [1,5,7,17,22,26,29]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(150,box12),(30,box378),(30,box379),(150,box377),(90,box380),(30,box381),(30,box382),(30,box383),(60,box15),(60,box384),(30,box385),(30,box386),(60,box246),(30,box387),(30,box388),(30,box389),(30,box390)] [] 210
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box391 : List (Fin 30) := [1,8,12,14,17,19,29]
private noncomputable def box392 : List (Fin 30) := [2,8,14,15,18,19,26]
private noncomputable def box393 : List (Fin 30) := [4,5,9,11,17,24,28]
private noncomputable def box394 : List (Fin 30) := [4,5,9,10,21,22,29]
private noncomputable def box395 : List (Fin 30) := [3,5,6,11,19,28,29]
private noncomputable def box396 : List (Fin 30) := [2,5,10,11,20,23,29]
private noncomputable def box397 : List (Fin 30) := [2,3,8,11,25,28,29]
private noncomputable def box398 : List (Fin 30) := [2,4,13,15,20,23,27]
private noncomputable def box399 : List (Fin 30) := [3,4,14,15,20,23,26]
private noncomputable def box400 : List (Fin 30) := [3,4,13,16,19,22,27]
private noncomputable def box401 : List (Fin 30) := [3,4,12,17,22,23,25]
private noncomputable def box402 : List (Fin 30) := [2,7,10,14,17,22,27]
private noncomputable def box403 : List (Fin 30) := [3,7,9,13,18,23,26]
private noncomputable def box404 : List (Fin 30) := [1,7,9,14,18,25,27]
private noncomputable def box405 : List (Fin 30) := [4,6,12,14,16,20,26]
private noncomputable def box406 : List (Fin 30) := [1,5,11,18,22,23,26]
private noncomputable def box407 : List (Fin 30) := [1,5,12,16,21,24,26]
private noncomputable def box408 : List (Fin 30) := [2,5,7,16,18,24,29]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(19560,box391),(30,box392),(22470,box393),(13140,box394),(15720,box395),(2820,box396),(14610,box397),(18360,box398),(26550,box399),(8220,box400),(10260,box401),(56910,box402),(33840,box403),(25710,box404),(10200,box405),(51270,box246),(26880,box15),(56400,box12),(20670,box406),(17910,box407),(16470,box408)] [] 109200
private theorem checked72 : leaf72.checkCount tally 6 475020 mask70 pos70 neg47 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq70 checked72
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg47 := SignCertificate.splitExcludes box377 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg47 := SignCertificate.splitExcludes box354 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg47 := SignCertificate.splitExcludes box338 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg47 := SignCertificate.splitExcludes box325 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg47 := SignCertificate.splitExcludes box308 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg47 := SignCertificate.splitExcludes box301 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg47 := SignCertificate.splitExcludes box288 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg47 := SignCertificate.splitExcludes box280 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg47 := SignCertificate.splitExcludes box269 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg47 := SignCertificate.splitExcludes box263 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg47 := SignCertificate.splitExcludes box254 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos45 neg47 := SignCertificate.splitExcludes box247 (by decide) ok50 ok49
private noncomputable def box409 : List (Fin 30) := [3,5,8,11,18,22,24]
private noncomputable def pos73 := box409 :: pos47
private noncomputable def neg73 := box409 :: neg0
private noncomputable def mask73 := fullMask 1 box409 ||| mask47
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box409 ||| a) eq47
private noncomputable def box410 : List (Fin 30) := [2,7,15,17,20,23,26]
private noncomputable def box411 : List (Fin 30) := [2,4,12,14,21,26,29]
private noncomputable def box412 : List (Fin 30) := [1,4,13,17,21,26,29]
private noncomputable def box413 : List (Fin 30) := [4,9,13,14,17,20,27]
private noncomputable def box414 : List (Fin 30) := [2,4,13,18,20,27,28]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(90,box410),(240,box409),(30,box13),(90,box14),(180,box12),(90,box15),(90,box411),(30,box412),(30,box413),(30,box414)] [] 210
private theorem checked74 : leaf74.checkCount tally 6 475020 mask47 pos47 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos47 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq47 checked74
private noncomputable def box415 : List (Fin 30) := [2,3,7,10,14,22,29]
private noncomputable def pos75 := box415 :: pos73
private noncomputable def neg75 := box415 :: neg0
private noncomputable def mask75 := fullMask 1 box415 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box415 ||| a) eq73
private noncomputable def box416 : List (Fin 30) := [1,6,13,17,19,26,28]
private noncomputable def box417 : List (Fin 30) := [3,5,17,19,20,24,26]
private noncomputable def box418 : List (Fin 30) := [5,6,12,18,20,21,26]
private noncomputable def box419 : List (Fin 30) := [5,11,14,16,19,20,24]
private noncomputable def box420 : List (Fin 30) := [4,9,13,19,20,21,24]
private noncomputable def box421 : List (Fin 30) := [5,11,13,15,18,21,24]
private noncomputable def box422 : List (Fin 30) := [5,11,12,15,20,21,24]
private noncomputable def box423 : List (Fin 30) := [4,5,11,18,20,23,27]
private noncomputable def box424 : List (Fin 30) := [4,5,11,15,21,24,27]
private noncomputable def box425 : List (Fin 30) := [1,10,17,18,20,24,26]
private noncomputable def box426 : List (Fin 30) := [1,10,15,20,21,23,26]
private noncomputable def box427 : List (Fin 30) := [1,5,14,19,22,24,28]
private noncomputable def box428 : List (Fin 30) := [4,7,11,17,19,21,26]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(300,box416),(6300,box415),(1290,box13),(5310,box12),(3810,box14),(1320,box417),(690,box418),(240,box419),(1290,box420),(360,box421),(510,box422),(1020,box423),(1470,box424),(420,box425),(780,box426),(690,box427),(1200,box428)] [] 6300
private theorem checked76 : leaf76.checkCount tally 6 475020 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box429 : List (Fin 30) := [2,3,5,19,22,24,26]
private noncomputable def pos77 := box429 :: pos75
private noncomputable def neg77 := box429 :: neg0
private noncomputable def mask77 := fullMask 1 box429 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box429 ||| a) eq75
private noncomputable def box430 : List (Fin 30) := [4,8,11,13,18,21,27]
private noncomputable def box431 : List (Fin 30) := [4,9,11,13,17,21,27]
private noncomputable def box432 : List (Fin 30) := [4,10,11,14,17,20,27]
private noncomputable def box433 : List (Fin 30) := [4,7,10,12,15,23,29]
private noncomputable def box434 : List (Fin 30) := [3,10,11,14,18,23,26]
private noncomputable def box435 : List (Fin 30) := [3,7,12,13,17,21,29]
private noncomputable def box436 : List (Fin 30) := [4,8,11,14,17,23,26]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(210,box429),(120,box14),(210,box12),(150,box15),(60,box430),(30,box431),(60,box432),(30,box433),(30,box434),(30,box435),(30,box436)] [(60,box0)] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box437 : List (Fin 30) := [3,7,10,12,14,19,22]
private noncomputable def pos79 := box437 :: pos77
private noncomputable def neg79 := box437 :: neg0
private noncomputable def mask79 : Nat := unionDigits% 30 1 1 mask39 [1,7,10,12,15,19,24] [2,4,8,15,18,20,26] [1,3,6,13,20,22,28] [0,8,12,18,20,21,24] [3,5,8,11,18,22,24] [2,3,7,10,14,22,29] [2,3,5,19,22,24,26] [3,7,10,12,14,19,22]
private theorem cached79 : fullMask 1 box437 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box437 ||| a) eq77).trans cached79
private noncomputable def box438 : List (Fin 30) := [1,5,8,18,22,26,29]
private noncomputable def box439 : List (Fin 30) := [1,4,9,18,23,26,29]
private noncomputable def box440 : List (Fin 30) := [2,5,8,15,20,26,29]
private noncomputable def box441 : List (Fin 30) := [1,6,15,19,21,24,27]
private noncomputable def box442 : List (Fin 30) := [2,5,15,20,21,23,27]
private noncomputable def box443 : List (Fin 30) := [2,5,11,18,21,26,27]
private noncomputable def box444 : List (Fin 30) := [1,4,14,17,23,24,29]
private noncomputable def box445 : List (Fin 30) := [2,4,11,17,21,24,29]
private noncomputable def box446 : List (Fin 30) := [1,4,16,18,24,25,28]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(270,box437),(180,box12),(60,box438),(30,box439),(30,box440),(30,box441),(30,box442),(90,box443),(30,box444),(60,box445),(30,box446),(60,box14)] [] 210
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box447 : List (Fin 30) := [1,5,9,13,16,21,27]
private noncomputable def pos81 := box447 :: pos79
private noncomputable def neg81 := box447 :: neg0
private noncomputable def mask81 := fullMask 1 box447 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box447 ||| a) eq79
private noncomputable def box448 : List (Fin 30) := [3,4,10,17,23,24,28]
private noncomputable def box449 : List (Fin 30) := [3,4,8,18,20,25,29]
private noncomputable def box450 : List (Fin 30) := [1,4,12,18,23,24,29]
private noncomputable def box451 : List (Fin 30) := [2,8,10,11,20,24,29]
private noncomputable def box452 : List (Fin 30) := [4,7,12,18,20,23,24]
private noncomputable def box453 : List (Fin 30) := [3,8,11,13,21,23,26]
private noncomputable def box454 : List (Fin 30) := [3,8,10,14,19,24,26]
private noncomputable def box455 : List (Fin 30) := [3,7,8,14,18,23,29]
private noncomputable def box456 : List (Fin 30) := [3,7,11,16,18,23,26]
private noncomputable def box457 : List (Fin 30) := [3,8,10,15,18,24,26]
private noncomputable def box458 : List (Fin 30) := [2,8,11,16,21,23,26]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(2160,box447),(300,box448),(510,box449),(90,box450),(450,box15),(60,box14),(750,box13),(180,box451),(360,box452),(60,box453),(270,box454),(30,box455),(30,box456),(60,box457),(90,box458)] [] 1260
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box459 : List (Fin 30) := [1,2,5,11,20,27,29]
private noncomputable def pos83 := box459 :: pos81
private noncomputable def neg83 := box459 :: neg0
private noncomputable def mask83 := fullMask 1 box459 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box459 ||| a) eq81
private noncomputable def box460 : List (Fin 30) := [4,8,12,17,19,22,24]
private noncomputable def box461 : List (Fin 30) := [3,8,10,14,20,23,26]
private noncomputable def box462 : List (Fin 30) := [3,9,13,18,20,22,24]
private noncomputable def box463 : List (Fin 30) := [3,9,14,17,20,22,24]
private noncomputable def box464 : List (Fin 30) := [7,8,14,15,17,21,24]
private noncomputable def box465 : List (Fin 30) := [4,7,14,16,19,23,24]
private noncomputable def box466 : List (Fin 30) := [3,7,10,15,18,23,27]
private noncomputable def box467 : List (Fin 30) := [3,7,12,17,18,22,26]
private noncomputable def box468 : List (Fin 30) := [3,8,12,15,18,22,26]
private noncomputable def box469 : List (Fin 30) := [3,8,14,15,18,21,26]
private noncomputable def box470 : List (Fin 30) := [6,10,12,15,19,21,23]
private noncomputable def box471 : List (Fin 30) := [4,7,10,14,18,23,26]
private noncomputable def box472 : List (Fin 30) := [4,10,15,18,19,21,23]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(420,box459),(390,box12),(30,box13),(180,box460),(60,box461),(30,box462),(90,box463),(30,box464),(90,box465),(30,box466),(60,box467),(60,box468),(90,box469),(90,box470),(120,box471),(30,box472)] [] 420
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box473 : List (Fin 30) := [3,5,7,11,17,23,26]
private noncomputable def pos85 := box473 :: pos83
private noncomputable def neg85 := box473 :: neg0
private noncomputable def mask85 := fullMask 1 box473 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box473 ||| a) eq83
private noncomputable def box474 : List (Fin 30) := [2,4,12,15,20,24,29]
private noncomputable def box475 : List (Fin 30) := [1,4,13,14,21,27,29]
private noncomputable def box476 : List (Fin 30) := [4,9,10,14,19,22,25]
private noncomputable def box477 : List (Fin 30) := [2,8,13,19,21,22,25]
private noncomputable def box478 : List (Fin 30) := [2,8,13,15,21,22,26]
private noncomputable def box479 : List (Fin 30) := [1,10,12,15,21,22,28]
private noncomputable def box480 : List (Fin 30) := [1,9,13,18,20,22,27]
private noncomputable def box481 : List (Fin 30) := [2,4,14,18,20,24,28]
private noncomputable def box482 : List (Fin 30) := [2,4,13,16,22,24,28]
private noncomputable def box483 : List (Fin 30) := [1,10,12,18,21,22,27]
private noncomputable def box484 : List (Fin 30) := [2,10,13,14,18,22,27]
private noncomputable def box485 : List (Fin 30) := [2,8,12,14,20,21,28]
private noncomputable def box486 : List (Fin 30) := [2,4,14,19,21,25,27]
private noncomputable def box487 : List (Fin 30) := [4,8,11,13,21,22,25]
private noncomputable def box488 : List (Fin 30) := [1,7,13,15,22,24,27]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(2520,box473),(690,box474),(1650,box15),(1110,box14),(180,box475),(600,box476),(180,box477),(1350,box12),(90,box478),(30,box479),(570,box480),(600,box481),(60,box482),(90,box483),(150,box484),(480,box485),(270,box486),(120,box487),(60,box488)] [] 2520
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box489 : List (Fin 30) := [2,5,11,16,19,21,23]
private noncomputable def pos87 := box489 :: pos85
private noncomputable def neg87 := box489 :: neg0
private noncomputable def mask87 := fullMask 1 box489 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box489 ||| a) eq85
private noncomputable def box490 : List (Fin 30) := [4,7,10,14,17,21,27]
private noncomputable def box491 : List (Fin 30) := [3,4,8,18,20,24,29]
private noncomputable def box492 : List (Fin 30) := [3,4,11,15,18,24,29]
private noncomputable def box493 : List (Fin 30) := [1,4,11,14,21,27,29]
private noncomputable def box494 : List (Fin 30) := [1,8,12,14,20,26,27]
private noncomputable def box495 : List (Fin 30) := [4,7,10,12,19,22,27]
private noncomputable def box496 : List (Fin 30) := [4,8,11,14,15,20,28]
private noncomputable def box497 : List (Fin 30) := [3,8,12,14,15,22,28]
private noncomputable def box498 : List (Fin 30) := [1,8,12,15,18,24,28]
private noncomputable def box499 : List (Fin 30) := [1,5,8,14,22,27,29]
private noncomputable def box500 : List (Fin 30) := [1,4,8,17,22,27,29]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(330,box15),(270,box13),(1980,box12),(2310,box489),(150,box490),(270,box491),(180,box492),(60,box493),(420,box494),(210,box495),(60,box496),(180,box497),(180,box498),(270,box350),(90,box499),(270,box500)] [(930,box6)] 1470
private theorem checked88 : leaf88.checkCount tally 6 475020 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box501 : List (Fin 30) := [1,7,9,14,17,21,26]
private noncomputable def pos89 := box501 :: pos87
private noncomputable def neg89 := box501 :: neg0
private noncomputable def mask89 := fullMask 1 box501 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box501 ||| a) eq87
private noncomputable def box502 : List (Fin 30) := [2,4,12,18,20,24,28]
private noncomputable def box503 : List (Fin 30) := [3,5,12,19,20,22,27]
private noncomputable def box504 : List (Fin 30) := [3,6,12,17,20,23,25]
private noncomputable def box505 : List (Fin 30) := [3,4,8,17,20,24,29]
private noncomputable def box506 : List (Fin 30) := [2,4,11,16,19,24,29]
private noncomputable def box507 : List (Fin 30) := [2,4,11,19,23,25,27]
private noncomputable def box508 : List (Fin 30) := [2,5,10,15,19,23,29]
private noncomputable def box509 : List (Fin 30) := [3,5,8,15,20,23,29]
private noncomputable def box510 : List (Fin 30) := [3,5,12,17,18,24,27]
private noncomputable def box511 : List (Fin 30) := [3,8,11,12,18,23,27]
private noncomputable def box512 : List (Fin 30) := [4,5,12,15,20,22,27]
private noncomputable def box513 : List (Fin 30) := [4,8,11,15,18,23,24]
private noncomputable def box514 : List (Fin 30) := [2,5,10,19,22,24,27]
private noncomputable def box515 : List (Fin 30) := [2,5,8,14,21,24,29]
private noncomputable def box516 : List (Fin 30) := [3,5,8,13,20,24,29]
private noncomputable def box517 : List (Fin 30) := [2,4,12,15,21,23,29]
private noncomputable def leaf90 : SignCertificate.Tree 30 := .leaf [(120,box502),(30,box14),(90,box15),(720,box12),(960,box501),(330,box503),(30,box504),(150,box505),(90,box506),(90,box507),(150,box508),(60,box509),(30,box510),(120,box511),(30,box512),(210,box513),(90,box514),(30,box515),(120,box516),(150,box517)] [] 840
private theorem checked90 : leaf90.checkCount tally 6 475020 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 29 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box518 : List (Fin 30) := [2,3,12,15,18,22,27]
private noncomputable def pos91 := box518 :: pos89
private noncomputable def neg91 := box518 :: neg0
private noncomputable def mask91 := fullMask 1 box518 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box518 ||| a) eq89
private noncomputable def box519 : List (Fin 30) := [1,5,10,18,20,23,29]
private noncomputable def box520 : List (Fin 30) := [1,5,11,17,21,24,28]
private noncomputable def box521 : List (Fin 30) := [3,7,10,14,20,23,26]
private noncomputable def box522 : List (Fin 30) := [5,7,8,13,20,22,27]
private noncomputable def box523 : List (Fin 30) := [4,5,7,13,19,24,29]
private noncomputable def box524 : List (Fin 30) := [4,5,7,14,18,24,29]
private noncomputable def box525 : List (Fin 30) := [1,4,9,19,22,24,29]
private noncomputable def box526 : List (Fin 30) := [4,8,9,12,19,24,26]
private noncomputable def box527 : List (Fin 30) := [1,7,8,13,20,26,29]
private noncomputable def box528 : List (Fin 30) := [5,7,11,14,17,20,26]
private noncomputable def box529 : List (Fin 30) := [4,8,11,14,19,23,24]
private noncomputable def box530 : List (Fin 30) := [1,5,9,14,21,25,29]
private noncomputable def box531 : List (Fin 30) := [4,8,10,14,17,21,26]
private noncomputable def box532 : List (Fin 30) := [2,7,9,11,22,23,29]
private noncomputable def box533 : List (Fin 30) := [5,7,10,11,20,24,26]
private noncomputable def box534 : List (Fin 30) := [4,7,8,13,21,25,26]
private noncomputable def box535 : List (Fin 30) := [1,5,7,17,23,25,29]
private noncomputable def box536 : List (Fin 30) := [4,7,8,16,19,24,26]
private noncomputable def box537 : List (Fin 30) := [1,7,14,18,21,23,26]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(1350,box519),(1290,box520),(1950,box15),(4380,box12),(180,box521),(180,box522),(5490,box518),(30,box523),(30,box524),(720,box525),(180,box526),(600,box527),(1290,box528),(2220,box529),(210,box530),(1500,box531),(180,box532),(690,box533),(480,box534),(600,box535),(510,box536),(240,box537)] [] 5670
private theorem checked92 : leaf92.checkCount tally 6 475020 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box538 : List (Fin 30) := [1,2,8,14,20,26,29]
private noncomputable def pos93 := box538 :: pos91
private noncomputable def neg93 := box538 :: neg0
private noncomputable def mask93 := fullMask 1 box538 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box538 ||| a) eq91
private noncomputable def box539 : List (Fin 30) := [5,7,10,12,17,22,26]
private noncomputable def box540 : List (Fin 30) := [3,7,11,15,18,22,26]
private noncomputable def box541 : List (Fin 30) := [5,7,13,15,19,21,23]
private noncomputable def box542 : List (Fin 30) := [4,10,12,15,19,20,23]
private noncomputable def box543 : List (Fin 30) := [3,5,12,14,21,23,27]
private noncomputable def box544 : List (Fin 30) := [4,7,11,16,18,22,24]
private noncomputable def box545 : List (Fin 30) := [2,7,11,13,19,24,27]
private noncomputable def box546 : List (Fin 30) := [2,8,10,13,19,24,27]
private noncomputable def box547 : List (Fin 30) := [3,8,10,12,18,23,27]
private noncomputable def box548 : List (Fin 30) := [3,9,12,15,18,23,24]
private noncomputable def box549 : List (Fin 30) := [3,9,12,17,19,21,24]
private noncomputable def box550 : List (Fin 30) := [3,5,10,17,19,22,28]
private noncomputable def box551 : List (Fin 30) := [1,5,10,18,21,24,28]
private noncomputable def box552 : List (Fin 30) := [5,7,10,13,19,21,25]
private noncomputable def box553 : List (Fin 30) := [3,7,10,12,18,22,28]
private noncomputable def box554 : List (Fin 30) := [4,5,10,15,19,23,27]
private noncomputable def box555 : List (Fin 30) := [2,7,11,17,19,22,27]
private noncomputable def box556 : List (Fin 30) := [3,8,11,12,17,23,27]
private noncomputable def box557 : List (Fin 30) := [1,5,11,18,22,25,27]
private noncomputable def box558 : List (Fin 30) := [5,9,11,15,17,21,23]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(2580,box12),(90,box539),(2580,box538),(330,box540),(90,box541),(360,box542),(1260,box543),(1860,box544),(90,box545),(30,box546),(270,box547),(30,box548),(780,box549),(120,box550),(360,box15),(150,box551),(150,box552),(90,box553),(720,box554),(240,box555),(60,box556),(210,box557),(150,box558)] [] 2940
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box559 : List (Fin 30) := [2,4,8,12,17,26,29]
private noncomputable def pos95 := box559 :: pos93
private noncomputable def neg95 := box559 :: neg0
private noncomputable def mask95 : Nat := unionDigits% 30 1 1 mask79 [1,5,9,13,16,21,27] [1,2,5,11,20,27,29] [3,5,7,11,17,23,26] [2,5,11,16,19,21,23] [1,7,9,14,17,21,26] [2,3,12,15,18,22,27] [1,2,8,14,20,26,29] [2,4,8,12,17,26,29]
private theorem cached95 : fullMask 1 box559 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box559 ||| a) eq93).trans cached95
private noncomputable def box560 : List (Fin 30) := [1,5,11,17,23,24,27]
private noncomputable def box561 : List (Fin 30) := [1,5,13,18,21,23,27]
private noncomputable def box562 : List (Fin 30) := [1,3,12,19,22,25,28]
private noncomputable def box563 : List (Fin 30) := [2,7,10,16,19,22,27]
private noncomputable def box564 : List (Fin 30) := [3,7,12,15,20,22,24]
private noncomputable def box565 : List (Fin 30) := [3,7,11,14,18,20,27]
private noncomputable def box566 : List (Fin 30) := [3,7,10,15,19,21,26]
private noncomputable def box567 : List (Fin 30) := [1,5,11,15,19,23,29]
private noncomputable def box568 : List (Fin 30) := [4,7,10,14,18,22,24]
private noncomputable def box569 : List (Fin 30) := [4,9,11,14,18,20,23]
private noncomputable def box570 : List (Fin 30) := [1,5,14,19,21,24,26]
private noncomputable def box571 : List (Fin 30) := [2,5,10,18,21,23,27]
private noncomputable def box572 : List (Fin 30) := [3,8,11,17,20,21,24]
private noncomputable def box573 : List (Fin 30) := [3,8,11,15,17,20,26]
private noncomputable def box574 : List (Fin 30) := [2,8,10,13,20,22,27]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(30,box15),(180,box12),(30,box560),(60,box561),(30,box562),(30,box563),(60,box564),(30,box565),(30,box566),(60,box567),(120,box559),(60,box568),(30,box569),(30,box570),(30,box571),(30,box572),(30,box573),(30,box574)] [] 210
private theorem checked96 : leaf96.checkCount tally 6 475020 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box575 : List (Fin 30) := [1,6,7,13,21,25,28]
private noncomputable def box576 : List (Fin 30) := [1,6,7,12,23,24,28]
private noncomputable def box577 : List (Fin 30) := [1,5,9,15,20,25,27]
private noncomputable def box578 : List (Fin 30) := [3,8,11,15,18,20,22]
private noncomputable def box579 : List (Fin 30) := [4,10,11,14,15,17,22]
private noncomputable def box580 : List (Fin 30) := [7,8,10,12,15,17,22]
private noncomputable def box581 : List (Fin 30) := [0,6,11,13,23,26,27]
private noncomputable def box582 : List (Fin 30) := [0,6,10,14,19,23,29]
private noncomputable def box583 : List (Fin 30) := [3,4,5,16,20,26,29]
private noncomputable def box584 : List (Fin 30) := [3,4,5,17,22,25,28]
private noncomputable def box585 : List (Fin 30) := [2,7,11,13,18,19,27]
private noncomputable def box586 : List (Fin 30) := [1,2,9,18,24,25,28]
private noncomputable def box587 : List (Fin 30) := [0,2,8,18,24,27,29]
private noncomputable def box588 : List (Fin 30) := [1,2,14,18,19,27,28]
private noncomputable def box589 : List (Fin 30) := [2,9,13,14,17,19,24]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(540,box575),(300,box576),(1650,box577),(2520,box578),(780,box579),(1500,box580),(2100,box581),(1920,box582),(2100,box583),(450,box584),(1200,box585),(1560,box586),(180,box587),(210,box588),(990,box589)] [] 4200
private theorem checked97 : leaf97.checkCount tally 6 475020 mask95 pos95 neg0 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq95 checked97
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg0 := SignCertificate.splitExcludes box559 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg0 := SignCertificate.splitExcludes box538 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos89 neg0 := SignCertificate.splitExcludes box518 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg0 := SignCertificate.splitExcludes box501 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg0 := SignCertificate.splitExcludes box489 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg0 := SignCertificate.splitExcludes box473 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg0 := SignCertificate.splitExcludes box459 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg0 := SignCertificate.splitExcludes box447 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg0 := SignCertificate.splitExcludes box437 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos75 neg0 := SignCertificate.splitExcludes box429 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg0 := SignCertificate.splitExcludes box415 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 29 6 pos47 neg0 := SignCertificate.splitExcludes box409 (by decide) ok75 ok74
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg0 := SignCertificate.splitExcludes box246 (by decide) ok73 ok48
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg0 := SignCertificate.splitExcludes box233 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg0 := SignCertificate.splitExcludes box227 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg0 := SignCertificate.splitExcludes box215 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg0 := SignCertificate.splitExcludes box208 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg0 := SignCertificate.splitExcludes box203 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg0 := SignCertificate.splitExcludes box198 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg0 := SignCertificate.splitExcludes box188 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box182 (by decide) ok33 ok32
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box28 (by decide) ok31 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box23 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box590 : List (Fin 30) := [2,4,8,15,20,21,24]
private noncomputable def pos98 := box590 :: pos0
private noncomputable def neg98 := box590 :: seedNeg
private noncomputable def mask98 := fullMask 1 box590 ||| mask0
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box590 ||| a) eq0
private noncomputable def box591 : List (Fin 30) := [3,5,9,14,19,26,29]
private noncomputable def box592 : List (Fin 30) := [4,7,10,14,19,23,27]
private noncomputable def box593 : List (Fin 30) := [3,7,9,12,18,26,29]
private noncomputable def box594 : List (Fin 30) := [3,5,12,16,18,23,29]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(330,box12),(30,box591),(60,box592),(120,box14),(330,box590),(30,box593),(30,box594)] [(30,box7)] 210
private theorem checked99 : leaf99.checkCount tally 6 475020 mask0 pos0 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos0 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq0 checked99
private noncomputable def box595 : List (Fin 30) := [1,4,6,12,17,23,27]
private noncomputable def pos100 := box595 :: pos98
private noncomputable def neg100 := box595 :: seedNeg
private noncomputable def mask100 := fullMask 1 box595 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box595 ||| a) eq98
private noncomputable def box596 : List (Fin 30) := [2,9,14,15,19,21,29]
private noncomputable def box597 : List (Fin 30) := [3,10,14,18,19,21,26]
private noncomputable def box598 : List (Fin 30) := [3,5,11,17,21,22,29]
private noncomputable def box599 : List (Fin 30) := [3,9,11,18,20,22,26]
private noncomputable def box600 : List (Fin 30) := [2,9,11,19,21,24,26]
private noncomputable def box601 : List (Fin 30) := [3,8,11,19,21,22,26]
private noncomputable def box602 : List (Fin 30) := [5,10,14,16,21,22,24]
private noncomputable def box603 : List (Fin 30) := [5,10,15,16,20,22,24]
private noncomputable def box604 : List (Fin 30) := [3,8,11,15,20,21,28]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(120,box596),(90,box13),(690,box595),(330,box12),(30,box597),(30,box598),(210,box599),(30,box600),(60,box601),(60,box602),(60,box603),(90,box604)] [] 420
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box605 : List (Fin 30) := [2,7,8,12,15,18,22]
private noncomputable def pos102 := box605 :: pos100
private noncomputable def neg102 := box605 :: seedNeg
private noncomputable def mask102 := fullMask 1 box605 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box605 ||| a) eq100
private noncomputable def box606 : List (Fin 30) := [3,4,16,19,23,26,27]
private noncomputable def box607 : List (Fin 30) := [1,4,14,19,22,26,29]
private noncomputable def box608 : List (Fin 30) := [1,5,11,20,21,26,29]
private noncomputable def box609 : List (Fin 30) := [4,5,10,18,22,24,27]
private noncomputable def box610 : List (Fin 30) := [3,5,14,19,21,23,27]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(210,box12),(330,box605),(60,box606),(90,box607),(120,box608),(60,box609),(30,box610)] [] 210
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box611 : List (Fin 30) := [1,4,6,13,15,20,29]
private noncomputable def pos104 := box611 :: pos102
private noncomputable def neg104 := box611 :: seedNeg
private noncomputable def mask104 := fullMask 1 box611 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box611 ||| a) eq102
private noncomputable def box612 : List (Fin 30) := [2,9,11,18,21,24,26]
private noncomputable def box613 : List (Fin 30) := [2,5,10,19,23,24,28]
private noncomputable def box614 : List (Fin 30) := [3,9,10,18,20,23,26]
private noncomputable def box615 : List (Fin 30) := [2,10,11,19,21,22,27]
private noncomputable def box616 : List (Fin 30) := [3,9,11,16,21,22,26]
private noncomputable def box617 : List (Fin 30) := [5,8,10,12,19,22,28]
private noncomputable def box618 : List (Fin 30) := [3,7,11,18,19,24,26]
private noncomputable def box619 : List (Fin 30) := [3,9,11,19,22,23,25]
private noncomputable def box620 : List (Fin 30) := [4,7,10,19,21,22,26]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(330,box611),(150,box12),(180,box14),(30,box612),(30,box613),(60,box614),(30,box615),(60,box616),(30,box617),(30,box618),(60,box619),(30,box620)] [(120,box15)] 210
private theorem checked105 : leaf105.checkCount tally 6 475020 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box621 : List (Fin 30) := [1,4,11,14,18,21,26]
private noncomputable def pos106 := box621 :: pos104
private noncomputable def neg106 := box621 :: seedNeg
private noncomputable def mask106 := fullMask 1 box621 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box621 ||| a) eq104
private noncomputable def box622 : List (Fin 30) := [2,7,8,17,21,24,29]
private noncomputable def box623 : List (Fin 30) := [3,6,10,13,19,23,29]
private noncomputable def box624 : List (Fin 30) := [3,7,9,12,19,24,29]
private noncomputable def box625 : List (Fin 30) := [3,6,9,12,21,24,29]
private noncomputable def box626 : List (Fin 30) := [3,7,8,16,20,23,29]
private noncomputable def box627 : List (Fin 30) := [3,7,10,17,18,24,27]
private noncomputable def box628 : List (Fin 30) := [2,5,10,17,20,24,29]
private noncomputable def box629 : List (Fin 30) := [3,8,10,13,17,23,29]
private noncomputable def box630 : List (Fin 30) := [5,8,10,15,21,24,25]
private noncomputable def box631 : List (Fin 30) := [3,7,9,15,20,23,28]
private noncomputable def box632 : List (Fin 30) := [2,7,10,17,22,24,27]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(60,box622),(330,box12),(660,box621),(60,box623),(30,box624),(30,box625),(120,box626),(120,box14),(90,box627),(90,box628),(30,box629),(90,box630),(90,box631),(30,box632)] [(30,box0)] 420
private theorem checked107 : leaf107.checkCount tally 6 475020 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box633 : List (Fin 30) := [3,4,5,10,14,21,28]
private noncomputable def pos108 := box633 :: pos106
private noncomputable def neg108 := box633 :: seedNeg
private noncomputable def mask108 := fullMask 1 box633 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box633 ||| a) eq106
private noncomputable def box634 : List (Fin 30) := [2,9,11,15,20,22,28]
private noncomputable def box635 : List (Fin 30) := [6,9,11,16,20,23,24]
private noncomputable def box636 : List (Fin 30) := [2,7,15,16,22,24,26]
private noncomputable def box637 : List (Fin 30) := [6,7,14,17,20,23,24]
private noncomputable def box638 : List (Fin 30) := [2,7,10,17,20,22,29]
private noncomputable def box639 : List (Fin 30) := [2,6,11,18,20,22,29]
private noncomputable def box640 : List (Fin 30) := [2,8,11,18,22,24,26]
private noncomputable def box641 : List (Fin 30) := [2,9,11,20,22,23,26]
private noncomputable def leaf109 : SignCertificate.Tree 30 := .leaf [(30,box634),(90,box12),(210,box633),(30,box635),(210,box14),(30,box636),(120,box13),(30,box637),(30,box638),(60,box639),(30,box640),(30,box641)] [] 210
private theorem checked109 : leaf109.checkCount tally 6 475020 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 29 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box642 : List (Fin 30) := [1,7,10,12,18,20,23]
private noncomputable def pos110 := box642 :: pos108
private noncomputable def neg110 := box642 :: seedNeg
private noncomputable def mask110 : Nat := unionDigits% 30 1 1 seedMask [0,6,10,15,19,21,29] [2,4,8,15,20,21,24] [1,4,6,12,17,23,27] [2,7,8,12,15,18,22] [1,4,6,13,15,20,29] [1,4,11,14,18,21,26] [3,4,5,10,14,21,28] [1,7,10,12,18,20,23]
private theorem cached110 : fullMask 1 box642 ||| mask108 = mask110 := by decide +kernel
private theorem eq110 : fullUnion 1 pos110 = mask110 := (congrArg (fun a => fullMask 1 box642 ||| a) eq108).trans cached110
private noncomputable def box643 : List (Fin 30) := [3,5,7,16,20,27,29]
private noncomputable def box644 : List (Fin 30) := [3,5,12,16,20,26,27]
private noncomputable def box645 : List (Fin 30) := [4,5,10,15,21,26,27]
private noncomputable def box646 : List (Fin 30) := [3,4,16,20,22,25,27]
private noncomputable def box647 : List (Fin 30) := [3,4,11,16,22,24,29]
private noncomputable def box648 : List (Fin 30) := [2,5,8,15,22,26,29]
private noncomputable def box649 : List (Fin 30) := [3,5,8,15,22,24,29]
private noncomputable def box650 : List (Fin 30) := [2,4,13,17,19,26,29]
private noncomputable def box651 : List (Fin 30) := [3,4,13,15,18,27,29]
private noncomputable def leaf111 : SignCertificate.Tree 30 := .leaf [(30,box643),(420,box12),(660,box642),(120,box644),(120,box645),(60,box646),(60,box647),(30,box648),(120,box649),(150,box650),(30,box651)] [] 420
private theorem checked111 : leaf111.checkCount tally 6 475020 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 29 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box652 : List (Fin 30) := [2,3,5,11,14,24,29]
private noncomputable def pos112 := box652 :: pos110
private noncomputable def neg112 := box652 :: seedNeg
private noncomputable def mask112 := fullMask 1 box652 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box652 ||| a) eq110
private noncomputable def box653 : List (Fin 30) := [4,9,10,15,19,22,26]
private noncomputable def box654 : List (Fin 30) := [4,7,10,17,20,22,26]
private noncomputable def box655 : List (Fin 30) := [1,10,15,19,21,22,28]
private noncomputable def box656 : List (Fin 30) := [4,7,13,17,19,21,26]
private noncomputable def box657 : List (Fin 30) := [6,9,15,18,21,22,23]
private noncomputable def box658 : List (Fin 30) := [6,7,14,16,20,21,25]
private noncomputable def box659 : List (Fin 30) := [4,8,10,15,20,21,27]
private noncomputable def leaf113 : SignCertificate.Tree 30 := .leaf [(210,box652),(150,box12),(30,box13),(180,box14),(30,box653),(90,box654),(60,box655),(60,box656),(30,box657),(30,box658),(30,box659)] [] 210
private theorem checked113 : leaf113.checkCount tally 6 475020 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 29 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box660 : List (Fin 30) := [3,5,7,10,15,21,26]
private noncomputable def pos114 := box660 :: pos112
private noncomputable def neg114 := box660 :: seedNeg
private noncomputable def mask114 := fullMask 1 box660 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box660 ||| a) eq112
private noncomputable def box661 : List (Fin 30) := [2,4,13,18,20,24,29]
private noncomputable def box662 : List (Fin 30) := [1,9,12,18,21,22,29]
private noncomputable def box663 : List (Fin 30) := [2,9,14,18,21,23,25]
private noncomputable def box664 : List (Fin 30) := [1,10,11,18,20,24,28]
private noncomputable def box665 : List (Fin 30) := [1,8,10,21,22,24,28]
private noncomputable def box666 : List (Fin 30) := [4,11,12,16,20,22,24]
private noncomputable def box667 : List (Fin 30) := [2,10,11,14,18,22,29]
private noncomputable def leaf115 : SignCertificate.Tree 30 := .leaf [(480,box660),(360,box14),(300,box661),(360,box12),(60,box662),(60,box663),(30,box664),(30,box665),(60,box666),(60,box667)] [] 420
private theorem checked115 : leaf115.checkCount tally 6 475020 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 29 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box668 : List (Fin 30) := [0,6,9,13,19,24,28]
private noncomputable def pos116 := box668 :: pos114
private noncomputable def neg116 := box668 :: seedNeg
private noncomputable def mask116 := fullMask 1 box668 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box668 ||| a) eq114
private noncomputable def box669 : List (Fin 30) := [3,7,10,12,15,17,21]
private noncomputable def pos117 := box669 :: pos114
private noncomputable def neg117 := box669 :: neg116
private noncomputable def mask117 := fullMask 1 box669 ||| mask114
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box669 ||| a) eq114
private noncomputable def box670 : List (Fin 30) := [1,5,11,15,22,26,29]
private noncomputable def box671 : List (Fin 30) := [1,5,19,21,23,26,27]
private noncomputable def box672 : List (Fin 30) := [2,5,11,19,21,26,27]
private noncomputable def box673 : List (Fin 30) := [2,5,10,19,23,26,27]
private noncomputable def box674 : List (Fin 30) := [2,5,8,19,20,25,29]
private noncomputable def box675 : List (Fin 30) := [1,4,12,18,22,26,29]
private noncomputable def box676 : List (Fin 30) := [2,4,8,20,24,25,29]
private noncomputable def box677 : List (Fin 30) := [1,4,13,18,23,25,29]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(270,box669),(60,box14),(150,box668),(60,box12),(30,box670),(30,box671),(60,box672),(60,box673),(30,box674),(30,box675),(60,box676),(60,box677)] [] 210
private theorem checked118 : leaf118.checkCount tally 6 475020 mask114 pos114 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos114 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq114 checked118
private noncomputable def box678 : List (Fin 30) := [1,5,10,12,17,22,26]
private noncomputable def pos119 := box678 :: pos117
private noncomputable def neg119 := box678 :: neg116
private noncomputable def mask119 := fullMask 1 box678 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box678 ||| a) eq117
private noncomputable def box679 : List (Fin 30) := [3,7,8,15,19,23,29]
private noncomputable def box680 : List (Fin 30) := [2,4,14,16,20,24,29]
private noncomputable def box681 : List (Fin 30) := [3,4,12,15,20,24,29]
private noncomputable def box682 : List (Fin 30) := [4,8,15,17,18,21,25]
private noncomputable def box683 : List (Fin 30) := [3,8,11,16,20,21,27]
private noncomputable def box684 : List (Fin 30) := [2,4,8,19,21,26,29]
private noncomputable def box685 : List (Fin 30) := [3,4,10,14,21,25,29]
private noncomputable def box686 : List (Fin 30) := [3,7,14,18,21,22,25]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(330,box678),(120,box668),(90,box12),(60,box679),(60,box680),(30,box681),(60,box682),(60,box683),(30,box684),(30,box685),(30,box686)] [] 210
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box687 : List (Fin 30) := [2,3,11,16,20,22,23]
private noncomputable def pos121 := box687 :: pos119
private noncomputable def neg121 := box687 :: neg116
private noncomputable def mask121 := fullMask 1 box687 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box687 ||| a) eq119
private noncomputable def box688 : List (Fin 30) := [4,5,8,12,19,27,29]
private noncomputable def box689 : List (Fin 30) := [5,8,10,14,18,21,27]
private noncomputable def box690 : List (Fin 30) := [3,7,10,15,18,24,27]
private noncomputable def box691 : List (Fin 30) := [1,5,12,15,20,27,29]
private noncomputable def box692 : List (Fin 30) := [4,8,12,14,17,21,27]
private noncomputable def box693 : List (Fin 30) := [4,5,8,14,18,26,29]
private noncomputable def leaf122 : SignCertificate.Tree 30 := .leaf [(240,box687),(90,box13),(120,box668),(180,box12),(30,box688),(90,box689),(30,box690),(30,box691),(30,box692),(60,box693)] [] 210
private theorem checked122 : leaf122.checkCount tally 6 475020 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 29 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box694 : List (Fin 30) := [0,9,14,15,17,22,25]
private noncomputable def pos123 := box694 :: pos121
private noncomputable def neg123 := box694 :: neg116
private noncomputable def mask123 := fullMask 1 box694 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box694 ||| a) eq121
private noncomputable def box695 : List (Fin 30) := [2,4,5,8,18,26,29]
private noncomputable def pos124 := box695 :: pos121
private noncomputable def neg124 := box695 :: neg123
private noncomputable def mask124 := fullMask 1 box695 ||| mask121
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box695 ||| a) eq121
private noncomputable def box696 : List (Fin 30) := [2,7,11,15,17,23,29]
private noncomputable def box697 : List (Fin 30) := [5,9,10,17,21,23,24]
private noncomputable def box698 : List (Fin 30) := [3,8,12,15,21,23,25]
private noncomputable def box699 : List (Fin 30) := [3,7,12,16,20,21,27]
private noncomputable def box700 : List (Fin 30) := [3,7,11,14,19,23,27]
private noncomputable def box701 : List (Fin 30) := [3,6,11,15,20,23,27]
private noncomputable def box702 : List (Fin 30) := [4,7,11,13,16,23,28]
private noncomputable def box703 : List (Fin 30) := [6,11,12,16,21,22,23]
private noncomputable def box704 : List (Fin 30) := [7,10,13,16,20,21,23]
private noncomputable def box705 : List (Fin 30) := [3,8,11,16,19,21,27]
private noncomputable def box706 : List (Fin 30) := [3,9,11,16,20,23,25]
private noncomputable def box707 : List (Fin 30) := [7,10,11,15,20,21,24]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(30,box696),(1230,box695),(30,box697),(1200,box668),(300,box14),(1020,box694),(90,box698),(630,box699),(240,box700),(90,box701),(30,box702),(240,box703),(30,box704),(30,box705),(180,box706),(30,box707)] [] 1260
private theorem checked125 : leaf125.checkCount tally 6 475020 mask121 pos121 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos121 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq121 checked125
private noncomputable def box708 : List (Fin 30) := [3,5,7,12,16,21,27]
private noncomputable def pos126 := box708 :: pos124
private noncomputable def neg126 := box708 :: neg123
private noncomputable def mask126 := fullMask 1 box708 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box708 ||| a) eq124
private noncomputable def box709 : List (Fin 30) := [2,7,10,11,20,26,29]
private noncomputable def box710 : List (Fin 30) := [2,4,11,18,20,24,29]
private noncomputable def box711 : List (Fin 30) := [1,7,11,17,20,23,29]
private noncomputable def box712 : List (Fin 30) := [1,4,11,18,23,25,29]
private noncomputable def box713 : List (Fin 30) := [1,4,10,20,23,25,29]
private noncomputable def box714 : List (Fin 30) := [2,8,13,16,19,23,26]
private noncomputable def box715 : List (Fin 30) := [2,6,11,18,20,22,28]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(30,box709),(180,box694),(270,box708),(30,box12),(60,box710),(150,box668),(30,box711),(30,box712),(60,box713),(90,box714),(30,box715)] [(60,box6)] 210
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box716 : List (Fin 30) := [5,7,8,11,14,18,21]
private noncomputable def pos128 := box716 :: pos126
private noncomputable def neg128 := box716 :: neg123
private noncomputable def mask128 : Nat := unionDigits% 30 1 1 mask110 [2,3,5,11,14,24,29] [3,5,7,10,15,21,26] [3,7,10,12,15,17,21] [1,5,10,12,17,22,26] [2,3,11,16,20,22,23] [2,4,5,8,18,26,29] [3,5,7,12,16,21,27] [5,7,8,11,14,18,21]
private theorem cached128 : fullMask 1 box716 ||| mask126 = mask128 := by decide +kernel
private theorem eq128 : fullUnion 1 pos128 = mask128 := (congrArg (fun a => fullMask 1 box716 ||| a) eq126).trans cached128
private noncomputable def box717 : List (Fin 30) := [3,4,13,16,23,25,27]
private noncomputable def box718 : List (Fin 30) := [3,4,10,15,19,25,29]
private noncomputable def box719 : List (Fin 30) := [1,4,10,18,23,25,29]
private noncomputable def box720 : List (Fin 30) := [2,4,12,18,23,26,27]
private noncomputable def box721 : List (Fin 30) := [2,4,16,19,22,24,27]
private noncomputable def box722 : List (Fin 30) := [1,3,11,19,22,27,29]
private noncomputable def box723 : List (Fin 30) := [2,3,10,17,23,26,29]
private noncomputable def box724 : List (Fin 30) := [2,3,12,19,20,26,29]
private noncomputable def box725 : List (Fin 30) := [3,6,12,16,19,24,26]
private noncomputable def box726 : List (Fin 30) := [1,4,12,18,23,26,28]
private noncomputable def box727 : List (Fin 30) := [3,4,12,16,21,24,28]
private noncomputable def box728 : List (Fin 30) := [2,4,10,15,20,26,29]
private noncomputable def box729 : List (Fin 30) := [1,3,12,17,23,27,29]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(840,box716),(90,box717),(30,box718),(60,box719),(270,box720),(150,box721),(180,box12),(570,box668),(480,box694),(180,box722),(210,box723),(60,box724),(90,box725),(60,box726),(30,box727),(150,box728),(150,box729)] [] 840
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box730 : List (Fin 30) := [1,2,5,11,23,25,29]
private noncomputable def pos130 := box730 :: pos128
private noncomputable def neg130 := box730 :: neg123
private noncomputable def mask130 := fullMask 1 box730 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box730 ||| a) eq128
private noncomputable def box731 : List (Fin 30) := [2,6,11,16,21,22,28]
private noncomputable def box732 : List (Fin 30) := [2,6,11,13,20,24,28]
private noncomputable def box733 : List (Fin 30) := [5,8,10,14,18,20,27]
private noncomputable def box734 : List (Fin 30) := [4,7,12,15,18,20,27]
private noncomputable def box735 : List (Fin 30) := [3,7,10,16,19,22,27]
private noncomputable def box736 : List (Fin 30) := [3,10,14,17,20,21,24]
private noncomputable def box737 : List (Fin 30) := [6,8,12,14,16,21,26]
private noncomputable def box738 : List (Fin 30) := [3,8,13,16,18,21,26]
private noncomputable def box739 : List (Fin 30) := [3,8,13,14,18,22,26]
private noncomputable def box740 : List (Fin 30) := [4,6,10,15,20,23,26]
private noncomputable def box741 : List (Fin 30) := [4,9,10,14,20,21,26]
private noncomputable def box742 : List (Fin 30) := [4,8,10,14,17,23,26]
private noncomputable def box743 : List (Fin 30) := [4,7,10,15,17,22,27]
private noncomputable def box744 : List (Fin 30) := [3,7,12,15,17,21,28]
private noncomputable def box745 : List (Fin 30) := [3,7,10,17,21,22,26]
private noncomputable def box746 : List (Fin 30) := [4,8,12,15,17,21,26]
private noncomputable def box747 : List (Fin 30) := [3,6,10,15,17,22,29]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(1290,box731),(120,box732),(9720,box730),(9240,box668),(930,box14),(2370,box694),(1410,box733),(5010,box734),(3510,box735),(1770,box736),(360,box737),(1680,box738),(2100,box739),(390,box740),(810,box741),(90,box742),(270,box743),(480,box744),(180,box745),(4560,box746),(1410,box747)] [] 11130
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box748 : List (Fin 30) := [1,3,8,19,20,24,26]
private noncomputable def pos132 := box748 :: pos130
private noncomputable def neg132 := box748 :: neg123
private noncomputable def mask132 := fullMask 1 box748 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box748 ||| a) eq130
private noncomputable def box749 : List (Fin 30) := [4,5,10,14,18,22,29]
private noncomputable def box750 : List (Fin 30) := [2,5,11,17,18,23,29]
private noncomputable def box751 : List (Fin 30) := [4,7,11,12,18,23,27]
private noncomputable def box752 : List (Fin 30) := [5,7,12,13,17,21,27]
private noncomputable def box753 : List (Fin 30) := [5,7,11,13,16,22,27]
private noncomputable def box754 : List (Fin 30) := [2,7,11,15,17,22,29]
private noncomputable def box755 : List (Fin 30) := [4,7,10,12,16,22,29]
private noncomputable def box756 : List (Fin 30) := [2,10,12,14,17,23,27]
private noncomputable def box757 : List (Fin 30) := [2,6,12,15,21,23,27]
private noncomputable def box758 : List (Fin 30) := [2,5,12,15,21,23,28]
private noncomputable def box759 : List (Fin 30) := [4,7,11,15,17,21,27]
private noncomputable def box760 : List (Fin 30) := [4,9,10,13,18,21,27]
private noncomputable def box761 : List (Fin 30) := [2,7,11,14,20,21,29]
private noncomputable def box762 : List (Fin 30) := [2,9,11,14,17,21,29]
private noncomputable def box763 : List (Fin 30) := [2,7,10,14,17,23,29]
private noncomputable def box764 : List (Fin 30) := [4,6,11,14,18,22,27]
private noncomputable def box765 : List (Fin 30) := [2,7,12,13,18,22,29]
private noncomputable def box766 : List (Fin 30) := [5,6,11,15,18,21,27]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(630,box748),(180,box694),(450,box12),(180,box749),(90,box750),(150,box751),(30,box752),(60,box753),(30,box754),(120,box755),(60,box756),(60,box757),(180,box758),(90,box759),(60,box760),(30,box761),(60,box762),(90,box763),(30,box764),(30,box765),(90,box766)] [] 630
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box767 : List (Fin 30) := [1,3,5,14,21,26,29]
private noncomputable def pos134 := box767 :: pos132
private noncomputable def neg134 := box767 :: neg123
private noncomputable def mask134 := fullMask 1 box767 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box767 ||| a) eq132
private noncomputable def box768 : List (Fin 30) := [4,5,12,16,18,20,29]
private noncomputable def box769 : List (Fin 30) := [2,7,11,16,19,22,27]
private noncomputable def box770 : List (Fin 30) := [5,7,11,13,19,22,25]
private noncomputable def box771 : List (Fin 30) := [5,7,10,12,18,22,27]
private noncomputable def box772 : List (Fin 30) := [4,8,10,16,18,20,26]
private noncomputable def box773 : List (Fin 30) := [3,10,12,16,19,20,25]
private noncomputable def box774 : List (Fin 30) := [3,8,12,13,20,23,25]
private noncomputable def box775 : List (Fin 30) := [4,10,12,17,19,21,23]
private noncomputable def box776 : List (Fin 30) := [2,8,12,15,18,23,26]
private noncomputable def box777 : List (Fin 30) := [4,6,10,12,19,22,28]
private noncomputable def box778 : List (Fin 30) := [4,8,12,16,17,22,24]
private noncomputable def box779 : List (Fin 30) := [4,8,11,16,18,22,24]
private noncomputable def box780 : List (Fin 30) := [2,8,11,15,17,23,27]
private noncomputable def box781 : List (Fin 30) := [4,10,12,15,19,20,24]
private noncomputable def box782 : List (Fin 30) := [2,8,12,17,18,21,27]
private noncomputable def box783 : List (Fin 30) := [4,7,10,15,18,23,25]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(3000,box320),(120,box768),(21660,box767),(8070,box12),(15780,box668),(2430,box694),(2580,box14),(12540,box769),(960,box770),(2040,box771),(420,box772),(3420,box773),(660,box774),(2070,box775),(3660,box776),(930,box777),(1170,box778),(4710,box779),(6570,box780),(3120,box781),(2010,box782),(9240,box783)] [(960,box0)] 24780
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box784 : List (Fin 30) := [1,4,10,16,17,25,27]
private noncomputable def pos136 := box784 :: pos134
private noncomputable def neg136 := box784 :: neg123
private noncomputable def mask136 := fullMask 1 box784 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box784 ||| a) eq134
private noncomputable def box785 : List (Fin 30) := [2,5,10,15,21,22,29]
private noncomputable def box786 : List (Fin 30) := [2,5,12,14,20,23,28]
private noncomputable def box787 : List (Fin 30) := [2,7,8,13,20,23,29]
private noncomputable def box788 : List (Fin 30) := [3,5,8,14,20,23,29]
private noncomputable def box789 : List (Fin 30) := [2,5,10,14,19,23,29]
private noncomputable def box790 : List (Fin 30) := [3,7,11,14,18,22,26]
private noncomputable def box791 : List (Fin 30) := [2,8,12,15,18,22,26]
private noncomputable def box792 : List (Fin 30) := [3,7,11,15,19,21,26]
private noncomputable def box793 : List (Fin 30) := [4,5,8,12,21,23,29]
private noncomputable def box794 : List (Fin 30) := [2,7,10,11,21,23,29]
private noncomputable def box795 : List (Fin 30) := [3,5,9,12,21,23,29]
private noncomputable def box796 : List (Fin 30) := [1,7,12,18,20,23,27]
private noncomputable def box797 : List (Fin 30) := [2,6,11,14,18,22,29]
private noncomputable def box798 : List (Fin 30) := [5,8,12,16,18,21,23]
private noncomputable def box799 : List (Fin 30) := [3,8,12,15,18,21,25]
private noncomputable def box800 : List (Fin 30) := [2,7,12,14,19,22,27]
private noncomputable def box801 : List (Fin 30) := [3,7,12,15,21,23,24]
private noncomputable def box802 : List (Fin 30) := [2,5,12,15,19,22,29]
private noncomputable def box803 : List (Fin 30) := [2,8,11,12,18,22,29]
private noncomputable def box804 : List (Fin 30) := [1,7,12,13,21,23,29]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(150,box785),(1110,box784),(120,box786),(90,box787),(300,box788),(1140,box668),(120,box789),(30,box13),(390,box790),(360,box791),(90,box694),(480,box792),(150,box793),(60,box794),(30,box795),(120,box796),(120,box797),(210,box798),(90,box515),(30,box799),(30,box800),(30,box801),(90,box802),(30,box803),(30,box804)] [] 1260
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box805 : List (Fin 30) := [2,4,10,12,18,21,29]
private noncomputable def pos138 := box805 :: pos136
private noncomputable def neg138 := box805 :: neg123
private noncomputable def mask138 := fullMask 1 box805 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box805 ||| a) eq136
private noncomputable def box806 : List (Fin 30) := [1,5,15,16,22,26,27]
private noncomputable def box807 : List (Fin 30) := [1,5,14,17,21,26,27]
private noncomputable def box808 : List (Fin 30) := [3,5,12,15,20,23,26]
private noncomputable def box809 : List (Fin 30) := [3,5,8,17,20,26,27]
private noncomputable def box810 : List (Fin 30) := [3,7,8,14,20,23,27]
private noncomputable def box811 : List (Fin 30) := [3,7,8,15,19,23,27]
private noncomputable def box812 : List (Fin 30) := [3,5,11,17,19,24,26]
private noncomputable def box813 : List (Fin 30) := [1,8,13,16,20,23,26]
private noncomputable def box814 : List (Fin 30) := [1,5,7,19,22,26,29]
private noncomputable def box815 : List (Fin 30) := [2,5,15,17,20,23,26]
private noncomputable def box816 : List (Fin 30) := [1,7,11,18,21,23,27]
private noncomputable def box817 : List (Fin 30) := [1,8,11,15,22,23,27]
private noncomputable def box818 : List (Fin 30) := [5,7,11,14,17,22,24]
private noncomputable def box819 : List (Fin 30) := [3,6,8,16,19,24,27]
private noncomputable def box820 : List (Fin 30) := [4,7,11,15,18,20,25]
private noncomputable def box821 : List (Fin 30) := [3,5,8,15,22,25,27]
private noncomputable def box822 : List (Fin 30) := [4,5,8,16,20,22,28]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(300,box806),(240,box807),(30,box14),(210,box13),(1560,box668),(1980,box12),(1290,box694),(3330,box805),(210,box808),(60,box809),(1110,box810),(720,box811),(1350,box812),(750,box813),(450,box814),(210,box815),(210,box816),(540,box817),(240,box563),(630,box818),(240,box819),(210,box820),(90,box821),(240,box822)] [] 3780
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box823 : List (Fin 30) := [1,4,8,17,20,27,29]
private noncomputable def pos140 := box823 :: pos138
private noncomputable def neg140 := box823 :: neg123
private noncomputable def mask140 := fullMask 1 box823 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box823 ||| a) eq138
private noncomputable def box824 : List (Fin 30) := [2,5,8,18,22,24,27]
private noncomputable def box825 : List (Fin 30) := [4,7,11,12,17,21,26]
private noncomputable def box826 : List (Fin 30) := [3,5,10,14,19,23,27]
private noncomputable def box827 : List (Fin 30) := [2,7,10,15,18,23,26]
private noncomputable def box828 : List (Fin 30) := [1,4,12,16,21,24,29]
private noncomputable def box829 : List (Fin 30) := [2,8,12,15,18,21,25]
private noncomputable def box830 : List (Fin 30) := [2,5,7,15,21,24,29]
private noncomputable def box831 : List (Fin 30) := [1,5,12,17,21,22,29]
private noncomputable def box832 : List (Fin 30) := [1,7,12,16,20,22,27]
private noncomputable def box833 : List (Fin 30) := [3,7,11,14,18,20,26]
private noncomputable def box834 : List (Fin 30) := [4,8,11,14,17,20,24]
private noncomputable def box835 : List (Fin 30) := [2,5,11,18,21,23,26]
private noncomputable def box836 : List (Fin 30) := [2,8,11,14,17,22,26]
private noncomputable def box837 : List (Fin 30) := [3,7,10,12,18,22,27]
private noncomputable def box838 : List (Fin 30) := [1,3,11,18,22,25,29]
private noncomputable def box839 : List (Fin 30) := [2,4,12,17,20,22,29]
private noncomputable def box840 : List (Fin 30) := [4,7,10,15,17,20,25]
private noncomputable def box841 : List (Fin 30) := [3,7,10,15,17,21,26]
private noncomputable def box842 : List (Fin 30) := [4,5,11,15,21,22,25]
private noncomputable def box843 : List (Fin 30) := [1,5,10,15,21,24,29]
private noncomputable def box844 : List (Fin 30) := [4,8,12,15,17,20,23]
private noncomputable def box845 : List (Fin 30) := [4,5,8,11,20,23,29]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(780,box824),(8340,box668),(7830,box12),(60,box825),(7830,box826),(4500,box827),(5130,box828),(3240,box829),(930,box830),(3660,box823),(1890,box831),(3210,box832),(3870,box833),(750,box834),(1050,box835),(4950,box836),(690,box837),(2040,box838),(720,box839),(1170,box840),(1740,box841),(1890,box842),(240,box843),(1230,box844),(1560,box845)] [] 16170
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box846 : List (Fin 30) := [1,3,10,13,21,25,28]
private noncomputable def box847 : List (Fin 30) := [1,3,10,12,21,24,29]
private noncomputable def box848 : List (Fin 30) := [1,3,9,16,23,24,26]
private noncomputable def box849 : List (Fin 30) := [1,2,14,15,21,22,27]
private noncomputable def box850 : List (Fin 30) := [2,3,7,18,19,22,28]
private noncomputable def box851 : List (Fin 30) := [7,8,9,13,15,16,19]
private noncomputable def box852 : List (Fin 30) := [7,10,12,13,15,16,17]
private noncomputable def box853 : List (Fin 30) := [0,5,12,17,22,23,24]
private noncomputable def box854 : List (Fin 30) := [0,5,13,16,20,22,26]
private noncomputable def box855 : List (Fin 30) := [0,5,9,11,17,27,29]
private noncomputable def leaf142 : SignCertificate.Tree 30 := .leaf [(1110,box846),(1350,box847),(1770,box848),(1350,box849),(1830,box850),(1680,box851),(570,box852),(180,box853),(1170,box854),(1590,box855)] [] 2940
private theorem checked142 : leaf142.checkCount tally 6 475020 mask140 pos140 neg123 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 neg123 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf142 thresholdOK eq140 checked142
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 neg123 := SignCertificate.splitExcludes box823 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 neg123 := SignCertificate.splitExcludes box805 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 neg123 := SignCertificate.splitExcludes box784 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 neg123 := SignCertificate.splitExcludes box767 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 neg123 := SignCertificate.splitExcludes box748 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 neg123 := SignCertificate.splitExcludes box730 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 neg123 := SignCertificate.splitExcludes box716 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 neg123 := SignCertificate.splitExcludes box708 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos121 neg123 := SignCertificate.splitExcludes box695 (by decide) ok126 ok125
private noncomputable def box856 : List (Fin 30) := [4,5,10,12,15,18,23]
private noncomputable def pos143 := box856 :: pos123
private noncomputable def neg143 := box856 :: neg116
private noncomputable def mask143 := fullMask 1 box856 ||| mask123
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box856 ||| a) eq123
private noncomputable def box857 : List (Fin 30) := [2,3,13,16,21,26,29]
private noncomputable def box858 : List (Fin 30) := [2,7,8,13,21,24,29]
private noncomputable def box859 : List (Fin 30) := [2,8,11,16,21,22,27]
private noncomputable def box860 : List (Fin 30) := [3,7,8,16,20,25,27]
private noncomputable def box861 : List (Fin 30) := [3,8,11,16,19,22,26]
private noncomputable def leaf144 : SignCertificate.Tree 30 := .leaf [(150,box668),(60,box12),(210,box856),(60,box857),(60,box858),(90,box722),(90,box859),(30,box860),(30,box861),(120,box13)] [] 210
private theorem checked144 : leaf144.checkCount tally 6 475020 mask123 pos123 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 29 6 pos123 neg143 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf144 thresholdOK eq123 checked144
private noncomputable def box862 : List (Fin 30) := [1,3,11,15,20,23,26]
private noncomputable def pos145 := box862 :: pos143
private noncomputable def neg145 := box862 :: neg116
private noncomputable def mask145 : Nat := unionDigits% 30 1 1 mask110 [2,3,5,11,14,24,29] [3,5,7,10,15,21,26] [3,7,10,12,15,17,21] [1,5,10,12,17,22,26] [2,3,11,16,20,22,23] [0,9,14,15,17,22,25] [4,5,10,12,15,18,23] [1,3,11,15,20,23,26]
private theorem cached145 : fullMask 1 box862 ||| mask143 = mask145 := by decide +kernel
private theorem eq145 : fullUnion 1 pos145 = mask145 := (congrArg (fun a => fullMask 1 box862 ||| a) eq143).trans cached145
private noncomputable def box863 : List (Fin 30) := [4,8,10,16,17,21,27]
private noncomputable def box864 : List (Fin 30) := [7,8,12,14,17,19,27]
private noncomputable def box865 : List (Fin 30) := [4,8,11,12,19,22,27]
private noncomputable def box866 : List (Fin 30) := [4,7,10,16,18,21,27]
private noncomputable def box867 : List (Fin 30) := [2,7,14,16,19,22,27]
private noncomputable def box868 : List (Fin 30) := [5,7,10,14,18,21,27]
private noncomputable def box869 : List (Fin 30) := [4,5,8,14,18,24,29]
private noncomputable def box870 : List (Fin 30) := [2,5,8,14,20,25,29]
private noncomputable def box871 : List (Fin 30) := [4,7,8,14,18,22,29]
private noncomputable def box872 : List (Fin 30) := [5,8,12,15,17,22,25]
private noncomputable def box873 : List (Fin 30) := [4,5,10,14,19,22,29]
private noncomputable def box874 : List (Fin 30) := [2,7,10,16,18,22,29]
private noncomputable def leaf146 : SignCertificate.Tree 30 := .leaf [(780,box668),(30,box14),(780,box12),(1920,box862),(90,box863),(90,box864),(300,box865),(300,box866),(90,box867),(360,box868),(210,box869),(390,box870),(30,box871),(300,box872),(210,box873),(540,box874)] [(120,box0)] 1470
private theorem checked146 : leaf146.checkCount tally 6 475020 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 29 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box875 : List (Fin 30) := [2,4,10,14,16,21,27]
private noncomputable def pos147 := box875 :: pos145
private noncomputable def neg147 := box875 :: neg116
private noncomputable def mask147 := fullMask 1 box875 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box875 ||| a) eq145
private noncomputable def box876 : List (Fin 30) := [1,6,10,18,22,23,29]
private noncomputable def box877 : List (Fin 30) := [3,8,12,17,19,22,25]
private noncomputable def box878 : List (Fin 30) := [1,5,8,16,22,26,29]
private noncomputable def box879 : List (Fin 30) := [3,5,8,14,22,23,29]
private noncomputable def box880 : List (Fin 30) := [3,5,7,18,22,23,29]
private noncomputable def box881 : List (Fin 30) := [3,8,11,17,18,22,26]
private noncomputable def box882 : List (Fin 30) := [3,7,11,17,18,23,26]
private noncomputable def box883 : List (Fin 30) := [3,5,8,12,20,25,29]
private noncomputable def box884 : List (Fin 30) := [5,8,11,15,17,22,25]
private noncomputable def box885 : List (Fin 30) := [1,5,11,17,21,24,29]
private noncomputable def box886 : List (Fin 30) := [1,8,11,18,20,22,29]
private noncomputable def box887 : List (Fin 30) := [1,5,9,19,23,24,29]
private noncomputable def box888 : List (Fin 30) := [3,5,11,13,18,23,29]
private noncomputable def box889 : List (Fin 30) := [5,9,12,17,20,22,23]
private noncomputable def leaf148 : SignCertificate.Tree 30 := .leaf [(120,box876),(1200,box875),(120,box14),(630,box13),(30,box12),(900,box668),(120,box877),(120,box878),(150,box879),(60,box880),(90,box881),(360,box882),(150,box883),(120,box884),(60,box885),(180,box886),(90,box887),(120,box888),(30,box889)] [(150,box0)] 1050
private theorem checked148 : leaf148.checkCount tally 6 475020 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 29 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box890 : List (Fin 30) := [1,3,6,8,17,26,29]
private noncomputable def pos149 := box890 :: pos147
private noncomputable def neg149 := box890 :: neg116
private noncomputable def mask149 := fullMask 1 box890 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box890 ||| a) eq147
private noncomputable def box891 : List (Fin 30) := [4,10,14,16,19,20,24]
private noncomputable def box892 : List (Fin 30) := [4,11,15,16,20,21,23]
private noncomputable def box893 : List (Fin 30) := [2,10,14,16,21,22,25]
private noncomputable def box894 : List (Fin 30) := [2,5,13,18,21,23,27]
private noncomputable def box895 : List (Fin 30) := [2,9,12,14,20,22,27]
private noncomputable def box896 : List (Fin 30) := [2,5,13,14,20,24,28]
private noncomputable def box897 : List (Fin 30) := [5,10,12,15,17,21,24]
private noncomputable def box898 : List (Fin 30) := [4,7,11,15,20,22,25]
private noncomputable def box899 : List (Fin 30) := [4,11,12,15,18,20,25]
private noncomputable def box900 : List (Fin 30) := [4,5,11,15,19,22,28]
private noncomputable def box901 : List (Fin 30) := [4,10,11,14,17,23,25]
private noncomputable def box902 : List (Fin 30) := [4,9,11,15,19,23,24]
private noncomputable def box903 : List (Fin 30) := [5,7,11,16,19,21,25]
private noncomputable def box904 : List (Fin 30) := [4,9,12,14,19,21,25]
private noncomputable def leaf150 : SignCertificate.Tree 30 := .leaf [(360,box668),(150,box12),(330,box14),(840,box890),(30,box891),(60,box892),(180,box893),(270,box894),(240,box895),(150,box896),(150,box897),(240,box898),(60,box899),(180,box900),(30,box901),(150,box902),(90,box903),(90,box904)] [] 840
private theorem checked150 : leaf150.checkCount tally 6 475020 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 29 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box905 : List (Fin 30) := [1,3,5,12,21,25,29]
private noncomputable def pos151 := box905 :: pos149
private noncomputable def neg151 := box905 :: neg116
private noncomputable def mask151 := fullMask 1 box905 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box905 ||| a) eq149
private noncomputable def box906 : List (Fin 30) := [4,7,12,14,17,22,26]
private noncomputable def box907 : List (Fin 30) := [2,8,10,14,20,22,28]
private noncomputable def box908 : List (Fin 30) := [2,10,14,16,19,21,26]
private noncomputable def box909 : List (Fin 30) := [2,7,10,17,19,23,27]
private noncomputable def box910 : List (Fin 30) := [2,7,11,15,20,23,27]
private noncomputable def box911 : List (Fin 30) := [4,8,11,16,18,23,24]
private noncomputable def box912 : List (Fin 30) := [2,6,10,17,18,22,29]
private noncomputable def box913 : List (Fin 30) := [5,7,10,14,17,22,26]
private noncomputable def box914 : List (Fin 30) := [3,9,10,15,17,22,27]
private noncomputable def box915 : List (Fin 30) := [4,8,11,15,18,20,26]
private noncomputable def box916 : List (Fin 30) := [4,10,13,15,17,22,24]
private noncomputable def leaf152 : SignCertificate.Tree 30 := .leaf [(150,box668),(180,box905),(30,box12),(60,box14),(60,box906),(30,box907),(30,box908),(30,box909),(90,box910),(30,box911),(30,box912),(30,box913),(30,box914),(90,box915),(30,box916)] [] 210
private theorem checked152 : leaf152.checkCount tally 6 475020 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 29 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box917 : List (Fin 30) := [1,2,5,17,20,27,29]
private noncomputable def pos153 := box917 :: pos151
private noncomputable def neg153 := box917 :: neg116
private noncomputable def mask153 := fullMask 1 box917 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box917 ||| a) eq151
private noncomputable def box918 : List (Fin 30) := [1,6,9,14,23,26,28]
private noncomputable def box919 : List (Fin 30) := [3,8,10,12,16,22,29]
private noncomputable def box920 : List (Fin 30) := [4,7,8,11,20,23,28]
private noncomputable def box921 : List (Fin 30) := [4,7,11,15,17,21,26]
private noncomputable def box922 : List (Fin 30) := [4,7,11,14,17,22,26]
private noncomputable def box923 : List (Fin 30) := [3,8,10,14,19,22,26]
private noncomputable def box924 : List (Fin 30) := [3,8,11,14,20,21,26]
private noncomputable def box925 : List (Fin 30) := [5,8,11,14,18,22,24]
private noncomputable def box926 : List (Fin 30) := [5,9,11,12,18,22,25]
private noncomputable def box927 : List (Fin 30) := [4,8,10,15,19,23,24]
private noncomputable def box928 : List (Fin 30) := [4,9,12,16,19,22,23]
private noncomputable def box929 : List (Fin 30) := [2,9,12,15,20,23,25]
private noncomputable def box930 : List (Fin 30) := [3,6,12,15,21,23,25]
private noncomputable def box931 : List (Fin 30) := [3,7,11,14,21,23,25]
private noncomputable def box932 : List (Fin 30) := [3,7,10,15,18,23,26]
private noncomputable def box933 : List (Fin 30) := [2,10,12,14,20,21,27]
private noncomputable def box934 : List (Fin 30) := [4,10,12,14,18,21,24]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(60,box918),(990,box668),(2640,box12),(510,box14),(360,box13),(210,box919),(300,box920),(240,box921),(330,box922),(510,box923),(570,box924),(360,box787),(3420,box917),(510,box925),(60,box926),(1020,box927),(630,box928),(150,box929),(300,box930),(480,box931),(1740,box540),(180,box932),(60,box933),(1470,box934)] [] 3990
private theorem checked154 : leaf154.checkCount tally 6 475020 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box935 : List (Fin 30) := [3,7,8,11,15,20,27]
private noncomputable def pos155 := box935 :: pos153
private noncomputable def neg155 := box935 :: neg116
private noncomputable def mask155 := fullMask 1 box935 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box935 ||| a) eq153
private noncomputable def box936 : List (Fin 30) := [2,4,14,20,23,24,26]
private noncomputable def box937 : List (Fin 30) := [1,5,10,17,22,23,29]
private noncomputable def box938 : List (Fin 30) := [4,5,13,16,19,22,26]
private noncomputable def box939 : List (Fin 30) := [1,4,12,17,21,24,29]
private noncomputable def box940 : List (Fin 30) := [1,11,14,18,19,22,26]
private noncomputable def box941 : List (Fin 30) := [2,10,12,17,18,22,25]
private noncomputable def box942 : List (Fin 30) := [2,9,10,17,18,23,26]
private noncomputable def box943 : List (Fin 30) := [2,5,13,18,21,23,26]
private noncomputable def leaf156 : SignCertificate.Tree 30 := .leaf [(30,box936),(60,box668),(150,box12),(210,box935),(60,box937),(60,box938),(120,box939),(30,box940),(60,box941),(30,box942),(30,box789),(60,box943)] [] 210
private theorem checked156 : leaf156.checkCount tally 6 475020 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 29 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box944 : List (Fin 30) := [3,5,7,11,21,23,27]
private noncomputable def pos157 := box944 :: pos155
private noncomputable def neg157 := box944 :: neg116
private noncomputable def mask157 := fullMask 1 box944 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box944 ||| a) eq155
private noncomputable def box945 : List (Fin 30) := [1,7,10,15,20,22,29]
private noncomputable def box946 : List (Fin 30) := [3,8,11,14,17,18,29]
private noncomputable def box947 : List (Fin 30) := [1,5,13,16,18,25,28]
private noncomputable def box948 : List (Fin 30) := [1,8,12,15,18,24,27]
private noncomputable def box949 : List (Fin 30) := [2,10,13,14,17,22,26]
private noncomputable def box950 : List (Fin 30) := [2,11,14,17,18,21,24]
private noncomputable def box951 : List (Fin 30) := [2,8,10,16,19,22,26]
private noncomputable def box952 : List (Fin 30) := [1,5,11,18,21,22,29]
private noncomputable def box953 : List (Fin 30) := [2,4,9,17,18,24,29]
private noncomputable def box954 : List (Fin 30) := [1,4,11,16,21,24,29]
private noncomputable def box955 : List (Fin 30) := [2,4,10,18,20,22,29]
private noncomputable def box956 : List (Fin 30) := [4,7,12,15,17,20,25]
private noncomputable def box957 : List (Fin 30) := [3,8,12,15,17,20,26]
private noncomputable def box958 : List (Fin 30) := [4,6,14,15,17,20,26]
private noncomputable def box959 : List (Fin 30) := [1,5,10,14,19,25,29]
private noncomputable def box960 : List (Fin 30) := [1,4,13,17,20,23,29]
private noncomputable def box961 : List (Fin 30) := [2,9,12,15,18,21,26]
private noncomputable def box962 : List (Fin 30) := [2,8,12,14,19,22,26]
private noncomputable def box963 : List (Fin 30) := [2,8,14,15,18,21,26]
private noncomputable def leaf158 : SignCertificate.Tree 30 := .leaf [(150,box945),(180,box946),(240,box947),(4350,box668),(5070,box12),(240,box14),(2430,box948),(6990,box944),(1620,box949),(240,box950),(2820,box951),(600,box952),(660,box953),(1980,box954),(1830,box955),(2520,box956),(2490,box957),(240,box958),(1830,box959),(2430,box960),(990,box961),(660,box962),(840,box963)] [] 9660
private theorem checked158 : leaf158.checkCount tally 6 475020 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 29 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box964 : List (Fin 30) := [1,9,12,17,18,24,25]
private noncomputable def box965 : List (Fin 30) := [2,4,7,17,21,23,29]
private noncomputable def box966 : List (Fin 30) := [2,9,11,12,19,20,28]
private noncomputable def box967 : List (Fin 30) := [5,8,12,13,14,19,26]
private noncomputable def box968 : List (Fin 30) := [2,5,6,16,22,25,28]
private noncomputable def box969 : List (Fin 30) := [1,3,11,13,22,26,29]
private noncomputable def box970 : List (Fin 30) := [3,4,11,14,17,22,29]
private noncomputable def box971 : List (Fin 30) := [0,3,11,19,22,26,29]
private noncomputable def box972 : List (Fin 30) := [5,8,10,12,18,20,24]
private noncomputable def box973 : List (Fin 30) := [5,8,9,16,18,20,23]
private noncomputable def box974 : List (Fin 30) := [5,8,10,14,17,20,23]
private noncomputable def box975 : List (Fin 30) := [2,4,12,15,19,26,27]
private noncomputable def box976 : List (Fin 30) := [2,3,14,19,22,23,27]
private noncomputable def box977 : List (Fin 30) := [1,3,14,18,20,24,28]
private noncomputable def box978 : List (Fin 30) := [1,7,12,15,21,23,26]
private noncomputable def box979 : List (Fin 30) := [3,7,12,15,19,22,23]
private noncomputable def box980 : List (Fin 30) := [1,5,9,15,21,24,28]
private noncomputable def box981 : List (Fin 30) := [1,5,14,18,20,22,27]
private noncomputable def box982 : List (Fin 30) := [2,7,10,15,19,21,27]
private noncomputable def box983 : List (Fin 30) := [3,5,11,14,18,24,26]
private noncomputable def box984 : List (Fin 30) := [3,6,11,16,18,23,24]
private noncomputable def box985 : List (Fin 30) := [1,4,15,18,22,24,26]
private noncomputable def box986 : List (Fin 30) := [3,8,11,15,18,20,24]
private noncomputable def box987 : List (Fin 30) := [1,4,8,19,24,26,27]
private noncomputable def leaf159 : SignCertificate.Tree 30 := .leaf [(1410,box964),(13620,box965),(7710,box966),(780,box967),(5850,box968),(6480,box969),(22590,box970),(2910,box971),(48600,box12),(17880,box972),(2190,box973),(10020,box974),(3210,box975),(3750,box976),(1770,box977),(18330,box978),(2190,box979),(2190,box980),(9240,box981),(21720,box982),(7710,box983),(1410,box984),(4350,box14),(2850,box985),(7050,box986),(13590,box987)] [] 55860
private theorem checked159 : leaf159.checkCount tally 6 475020 mask157 pos157 neg116 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 29 6 pos157 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf159 thresholdOK eq157 checked159
private theorem ok157 : SignCertificate.Excludes 29 6 pos155 neg116 := SignCertificate.splitExcludes box944 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 29 6 pos153 neg116 := SignCertificate.splitExcludes box935 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 29 6 pos151 neg116 := SignCertificate.splitExcludes box917 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 29 6 pos149 neg116 := SignCertificate.splitExcludes box905 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 29 6 pos147 neg116 := SignCertificate.splitExcludes box890 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 29 6 pos145 neg116 := SignCertificate.splitExcludes box875 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 29 6 pos143 neg116 := SignCertificate.splitExcludes box862 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 29 6 pos123 neg116 := SignCertificate.splitExcludes box856 (by decide) ok145 ok144
private theorem ok123 : SignCertificate.Excludes 29 6 pos121 neg116 := SignCertificate.splitExcludes box694 (by decide) ok143 ok124
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg116 := SignCertificate.splitExcludes box687 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg116 := SignCertificate.splitExcludes box678 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos114 neg116 := SignCertificate.splitExcludes box669 (by decide) ok119 ok118
private noncomputable def box988 : List (Fin 30) := [2,3,8,11,19,21,27]
private noncomputable def pos160 := box988 :: pos116
private noncomputable def neg160 := box988 :: seedNeg
private noncomputable def mask160 := fullMask 1 box988 ||| mask116
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box988 ||| a) eq116
private noncomputable def box989 : List (Fin 30) := [4,6,14,15,18,23,26]
private noncomputable def box990 : List (Fin 30) := [1,5,14,17,21,24,29]
private noncomputable def box991 : List (Fin 30) := [4,10,12,16,18,23,24]
private noncomputable def box992 : List (Fin 30) := [5,10,14,16,19,20,24]
private noncomputable def box993 : List (Fin 30) := [1,7,15,18,20,22,29]
private noncomputable def box994 : List (Fin 30) := [5,8,13,15,18,23,24]
private noncomputable def box995 : List (Fin 30) := [4,7,14,18,20,22,24]
private noncomputable def box996 : List (Fin 30) := [1,5,9,17,23,26,29]
private noncomputable def box997 : List (Fin 30) := [4,9,10,15,17,23,26]
private noncomputable def box998 : List (Fin 30) := [5,7,11,14,17,23,26]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(2310,box12),(2910,box988),(150,box989),(750,box990),(540,box991),(600,box13),(60,box992),(660,box993),(630,box994),(330,box995),(300,box996),(90,box997),(570,box998)] [] 2310
private theorem checked161 : leaf161.checkCount tally 6 475020 mask116 pos116 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos116 neg160 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq116 checked161
private noncomputable def box999 : List (Fin 30) := [0,8,12,16,19,22,26]
private noncomputable def pos162 := box999 :: pos160
private noncomputable def neg162 := box999 :: seedNeg
private noncomputable def mask162 := fullMask 1 box999 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box999 ||| a) eq160
private noncomputable def box1000 : List (Fin 30) := [2,5,8,14,17,22,24]
private noncomputable def pos163 := box1000 :: pos160
private noncomputable def neg163 := box1000 :: neg162
private noncomputable def mask163 := fullMask 1 box1000 ||| mask160
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box1000 ||| a) eq160
private noncomputable def box1001 : List (Fin 30) := [1,4,11,17,21,28,29]
private noncomputable def box1002 : List (Fin 30) := [4,7,10,15,20,21,27]
private noncomputable def box1003 : List (Fin 30) := [3,9,11,14,20,21,27]
private noncomputable def box1004 : List (Fin 30) := [3,4,11,19,20,23,29]
private noncomputable def box1005 : List (Fin 30) := [3,7,10,12,18,23,29]
private noncomputable def leaf164 : SignCertificate.Tree 30 := .leaf [(60,box14),(210,box1000),(30,box1001),(60,box1002),(120,box13),(210,box12),(60,box1003),(120,box1004),(30,box1005)] [] 210
private theorem checked164 : leaf164.checkCount tally 6 475020 mask160 pos160 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 29 6 pos160 neg163 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf164 thresholdOK eq160 checked164
private noncomputable def box1006 : List (Fin 30) := [2,3,5,14,20,23,29]
private noncomputable def pos165 := box1006 :: pos163
private noncomputable def neg165 := box1006 :: neg162
private noncomputable def mask165 := fullMask 1 box1006 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1006 ||| a) eq163
private noncomputable def box1007 : List (Fin 30) := [4,7,10,14,18,22,27]
private noncomputable def box1008 : List (Fin 30) := [4,8,11,15,18,20,27]
private noncomputable def box1009 : List (Fin 30) := [6,10,11,15,19,21,24]
private noncomputable def box1010 : List (Fin 30) := [1,9,11,18,22,24,27]
private noncomputable def box1011 : List (Fin 30) := [4,10,11,15,20,23,24]
private noncomputable def box1012 : List (Fin 30) := [4,7,10,12,21,23,27]
private noncomputable def box1013 : List (Fin 30) := [4,7,11,16,19,21,26]
private noncomputable def box1014 : List (Fin 30) := [6,9,11,17,18,21,24]
private noncomputable def leaf166 : SignCertificate.Tree 30 := .leaf [(210,box1006),(30,box14),(30,box13),(210,box12),(120,box999),(60,box1007),(60,box1008),(30,box1009),(30,box1010),(30,box1011),(30,box1012),(30,box1013),(30,box1014)] [] 210
private theorem checked166 : leaf166.checkCount tally 6 475020 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 29 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box1015 : List (Fin 30) := [1,4,6,8,11,27,29]
private noncomputable def pos167 := box1015 :: pos165
private noncomputable def neg167 := box1015 :: neg162
private noncomputable def mask167 := fullMask 1 box1015 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1015 ||| a) eq165
private noncomputable def box1016 : List (Fin 30) := [3,10,16,17,19,21,24]
private noncomputable def box1017 : List (Fin 30) := [3,10,13,19,20,21,24]
private noncomputable def box1018 : List (Fin 30) := [3,9,13,15,18,22,25]
private noncomputable def box1019 : List (Fin 30) := [2,10,13,17,20,22,25]
private noncomputable def box1020 : List (Fin 30) := [2,5,13,17,20,23,28]
private noncomputable def box1021 : List (Fin 30) := [3,9,12,15,18,21,26]
private noncomputable def box1022 : List (Fin 30) := [3,7,14,18,21,23,24]
private noncomputable def box1023 : List (Fin 30) := [5,10,12,14,18,21,24]
private noncomputable def leaf168 : SignCertificate.Tree 30 := .leaf [(240,box1015),(60,box13),(120,box999),(30,box1016),(30,box1017),(30,box1018),(60,box1019),(120,box1020),(30,box1021),(60,box12),(90,box1022),(60,box1023)] [(30,box15)] 210
private theorem checked168 : leaf168.checkCount tally 6 475020 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 29 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1024 : List (Fin 30) := [3,7,10,11,15,21,23]
private noncomputable def pos169 := box1024 :: pos167
private noncomputable def neg169 := box1024 :: neg162
private noncomputable def mask169 : Nat := unionDigits% 30 1 1 mask110 [2,3,5,11,14,24,29] [3,5,7,10,15,21,26] [0,6,9,13,19,24,28] [2,3,8,11,19,21,27] [2,5,8,14,17,22,24] [2,3,5,14,20,23,29] [1,4,6,8,11,27,29] [3,7,10,11,15,21,23]
private theorem cached169 : fullMask 1 box1024 ||| mask167 = mask169 := by decide +kernel
private theorem eq169 : fullUnion 1 pos169 = mask169 := (congrArg (fun a => fullMask 1 box1024 ||| a) eq167).trans cached169
private noncomputable def box1025 : List (Fin 30) := [4,5,8,14,20,24,29]
private noncomputable def box1026 : List (Fin 30) := [1,5,14,17,20,24,29]
private noncomputable def box1027 : List (Fin 30) := [2,5,13,18,20,24,27]
private noncomputable def box1028 : List (Fin 30) := [3,4,8,18,19,27,29]
private noncomputable def box1029 : List (Fin 30) := [2,4,12,15,19,26,29]
private noncomputable def box1030 : List (Fin 30) := [2,4,8,16,22,27,29]
private noncomputable def box1031 : List (Fin 30) := [1,4,11,18,21,26,29]
private noncomputable def leaf170 : SignCertificate.Tree 30 := .leaf [(210,box1024),(120,box999),(210,box12),(30,box1025),(30,box1026),(150,box1027),(30,box1028),(30,box1029),(30,box1030),(60,box1031)] [] 210
private theorem checked170 : leaf170.checkCount tally 6 475020 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 29 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def pos171 := box862 :: pos169
private noncomputable def neg171 := box862 :: neg162
private noncomputable def mask171 := fullMask 1 box862 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box862 ||| a) eq169
private noncomputable def box1032 : List (Fin 30) := [5,8,13,14,18,22,24]
private noncomputable def box1033 : List (Fin 30) := [5,7,8,14,18,21,29]
private noncomputable def box1034 : List (Fin 30) := [5,8,10,12,19,21,27]
private noncomputable def box1035 : List (Fin 30) := [5,7,10,12,19,22,27]
private noncomputable def box1036 : List (Fin 30) := [2,5,10,17,18,24,29]
private noncomputable def box1037 : List (Fin 30) := [4,7,10,12,17,21,29]
private noncomputable def box1038 : List (Fin 30) := [4,7,10,15,18,21,27]
private noncomputable def box1039 : List (Fin 30) := [2,7,10,17,19,22,28]
private noncomputable def leaf172 : SignCertificate.Tree 30 := .leaf [(300,box862),(210,box12),(30,box999),(60,box1032),(60,box871),(30,box1033),(30,box1034),(30,box1035),(60,box1036),(30,box1037),(30,box1038),(30,box1039)] [] 210
private theorem checked172 : leaf172.checkCount tally 6 475020 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 29 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1040 : List (Fin 30) := [3,4,7,11,18,20,29]
private noncomputable def pos173 := box1040 :: pos171
private noncomputable def neg173 := box1040 :: neg162
private noncomputable def mask173 := fullMask 1 box1040 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1040 ||| a) eq171
private noncomputable def box1041 : List (Fin 30) := [2,9,10,14,19,24,27]
private noncomputable def box1042 : List (Fin 30) := [2,9,10,15,18,24,27]
private noncomputable def box1043 : List (Fin 30) := [5,9,10,15,19,22,24]
private noncomputable def box1044 : List (Fin 30) := [2,5,14,15,22,24,27]
private noncomputable def box1045 : List (Fin 30) := [2,5,13,17,21,23,27]
private noncomputable def box1046 : List (Fin 30) := [5,9,13,15,19,21,23]
private noncomputable def leaf174 : SignCertificate.Tree 30 := .leaf [(210,box1040),(210,box12),(210,box999),(30,box1041),(30,box1042),(30,box1043),(120,box1044),(30,box1045),(30,box1046)] [] 210
private theorem checked174 : leaf174.checkCount tally 6 475020 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 29 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1047 : List (Fin 30) := [1,2,7,12,19,27,29]
private noncomputable def pos175 := box1047 :: pos173
private noncomputable def neg175 := box1047 :: neg162
private noncomputable def mask175 := fullMask 1 box1047 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1047 ||| a) eq173
private noncomputable def box1048 : List (Fin 30) := [3,10,11,15,21,23,24]
private noncomputable def box1049 : List (Fin 30) := [4,6,10,17,18,22,26]
private noncomputable def box1050 : List (Fin 30) := [4,5,10,17,21,23,26]
private noncomputable def box1051 : List (Fin 30) := [5,8,11,15,18,21,24]
private noncomputable def box1052 : List (Fin 30) := [3,4,15,18,20,22,28]
private noncomputable def box1053 : List (Fin 30) := [4,9,11,14,19,20,25]
private noncomputable def box1054 : List (Fin 30) := [3,8,11,15,19,22,25]
private noncomputable def box1055 : List (Fin 30) := [4,10,11,14,18,22,24]
private noncomputable def box1056 : List (Fin 30) := [4,5,10,14,18,23,28]
private noncomputable def box1057 : List (Fin 30) := [4,11,14,15,18,21,23]
private noncomputable def box1058 : List (Fin 30) := [5,9,11,16,18,22,23]
private noncomputable def box1059 : List (Fin 30) := [4,9,11,15,17,23,24]
private noncomputable def box1060 : List (Fin 30) := [3,6,11,16,19,23,26]
private noncomputable def box1061 : List (Fin 30) := [3,5,12,18,20,23,26]
private noncomputable def box1062 : List (Fin 30) := [3,5,14,17,21,22,26]
private noncomputable def box1063 : List (Fin 30) := [3,10,14,16,18,21,24]
private noncomputable def box1064 : List (Fin 30) := [4,8,10,15,20,23,24]
private noncomputable def leaf176 : SignCertificate.Tree 30 := .leaf [(1980,box12),(540,box999),(30,box1048),(2520,box1047),(210,box1049),(180,box1050),(690,box1051),(60,box1052),(90,box1053),(450,box1054),(210,box1055),(480,box1056),(90,box1057),(90,box1058),(180,box153),(360,box1059),(330,box1060),(120,box1061),(960,box1062),(390,box1063),(840,box1064)] [] 2520
private theorem checked176 : leaf176.checkCount tally 6 475020 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 29 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1065 : List (Fin 30) := [1,5,8,10,19,24,29]
private noncomputable def pos177 := box1065 :: pos175
private noncomputable def neg177 := box1065 :: neg162
private noncomputable def mask177 := fullMask 1 box1065 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1065 ||| a) eq175
private noncomputable def box1066 : List (Fin 30) := [4,11,12,14,18,22,23]
private noncomputable def box1067 : List (Fin 30) := [2,7,13,16,18,22,26]
private noncomputable def box1068 : List (Fin 30) := [2,4,15,18,21,23,27]
private noncomputable def box1069 : List (Fin 30) := [3,4,12,17,19,23,28]
private noncomputable def box1070 : List (Fin 30) := [3,6,12,14,21,22,26]
private noncomputable def box1071 : List (Fin 30) := [3,7,13,14,19,22,25]
private noncomputable def box1072 : List (Fin 30) := [4,7,11,15,17,20,26]
private noncomputable def box1073 : List (Fin 30) := [3,9,11,13,17,22,26]
private noncomputable def box1074 : List (Fin 30) := [3,7,11,15,17,23,26]
private noncomputable def box1075 : List (Fin 30) := [3,7,12,14,19,20,27]
private noncomputable def box1076 : List (Fin 30) := [2,7,12,17,18,21,27]
private noncomputable def box1077 : List (Fin 30) := [2,7,12,15,20,21,27]
private noncomputable def leaf178 : SignCertificate.Tree 30 := .leaf [(30,box1066),(30,box999),(180,box12),(210,box1065),(30,box1067),(120,box1068),(30,box1069),(30,box1070),(30,box1071),(30,box1072),(60,box1073),(30,box1074),(30,box1075),(30,box1076),(30,box1077)] [] 210
private theorem checked178 : leaf178.checkCount tally 6 475020 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 29 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1078 : List (Fin 30) := [3,5,12,15,18,21,24]
private noncomputable def pos179 := box1078 :: pos177
private noncomputable def neg179 := box1078 :: neg162
private noncomputable def mask179 := fullMask 1 box1078 ||| mask177
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1078 ||| a) eq177
private noncomputable def box1079 : List (Fin 30) := [3,5,7,13,20,26,29]
private noncomputable def box1080 : List (Fin 30) := [4,7,11,17,19,20,24]
private noncomputable def box1081 : List (Fin 30) := [4,7,8,12,19,23,27]
private noncomputable def box1082 : List (Fin 30) := [1,3,9,18,23,26,29]
private noncomputable def box1083 : List (Fin 30) := [1,8,11,17,20,22,27]
private noncomputable def box1084 : List (Fin 30) := [2,8,10,14,20,23,26]
private noncomputable def box1085 : List (Fin 30) := [4,8,10,14,16,20,26]
private noncomputable def box1086 : List (Fin 30) := [2,4,10,18,20,23,29]
private noncomputable def box1087 : List (Fin 30) := [4,6,10,14,17,22,26]
private noncomputable def box1088 : List (Fin 30) := [2,8,11,14,19,22,26]
private noncomputable def box1089 : List (Fin 30) := [2,7,11,14,19,22,27]
private noncomputable def box1090 : List (Fin 30) := [1,4,8,19,23,27,28]
private noncomputable def box1091 : List (Fin 30) := [1,4,11,17,22,24,29]
private noncomputable def box1092 : List (Fin 30) := [1,4,10,16,21,26,29]
private noncomputable def box1093 : List (Fin 30) := [1,5,10,17,19,26,29]
private noncomputable def box1094 : List (Fin 30) := [3,7,11,15,17,20,27]
private noncomputable def box1095 : List (Fin 30) := [1,7,11,15,20,22,29]
private noncomputable def leaf180 : SignCertificate.Tree 30 := .leaf [(60,box1079),(1830,box12),(240,box1080),(240,box1081),(60,box999),(1590,box1078),(210,box1082),(270,box1083),(720,box1084),(30,box1085),(240,box1086),(210,box1087),(60,box1088),(870,box1089),(30,box1090),(120,box1091),(450,box500),(300,box1092),(240,box1093),(30,box1094),(30,box920),(270,box1095)] [] 1890
private theorem checked180 : leaf180.checkCount tally 6 475020 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 29 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1096 : List (Fin 30) := [3,5,7,19,21,23,27]
private noncomputable def box1097 : List (Fin 30) := [3,6,10,12,17,24,27]
private noncomputable def box1098 : List (Fin 30) := [1,8,12,16,18,23,26]
private noncomputable def box1099 : List (Fin 30) := [1,8,12,17,18,22,26]
private noncomputable def box1100 : List (Fin 30) := [2,5,10,15,17,23,29]
private noncomputable def box1101 : List (Fin 30) := [2,5,7,14,22,24,29]
private noncomputable def box1102 : List (Fin 30) := [1,4,10,17,22,23,29]
private noncomputable def box1103 : List (Fin 30) := [1,4,11,15,22,24,29]
private noncomputable def box1104 : List (Fin 30) := [4,7,12,14,19,20,24]
private noncomputable def box1105 : List (Fin 30) := [2,8,11,13,19,20,27]
private noncomputable def box1106 : List (Fin 30) := [3,5,9,11,21,23,29]
private noncomputable def box1107 : List (Fin 30) := [1,3,11,17,20,26,29]
private noncomputable def box1108 : List (Fin 30) := [3,5,11,14,18,21,29]
private noncomputable def box1109 : List (Fin 30) := [2,5,11,17,21,23,26]
private noncomputable def box1110 : List (Fin 30) := [2,5,9,18,21,24,26]
private noncomputable def box1111 : List (Fin 30) := [2,4,11,18,22,24,26]
private noncomputable def box1112 : List (Fin 30) := [2,8,10,12,21,23,26]
private noncomputable def box1113 : List (Fin 30) := [3,7,10,15,18,21,26]
private noncomputable def box1114 : List (Fin 30) := [2,8,12,14,17,21,26]
private noncomputable def box1115 : List (Fin 30) := [2,7,12,14,17,21,27]
private noncomputable def box1116 : List (Fin 30) := [2,5,10,16,20,23,27]
private noncomputable def box1117 : List (Fin 30) := [2,5,10,14,18,24,28]
private noncomputable def box1118 : List (Fin 30) := [2,5,8,18,20,24,27]
private noncomputable def box1119 : List (Fin 30) := [3,5,10,15,20,22,27]
private noncomputable def leaf181 : SignCertificate.Tree 30 := .leaf [(2070,box1096),(390,box13),(6960,box12),(390,box1097),(1440,box1098),(1080,box1099),(1050,box1100),(150,box1101),(1890,box1102),(2640,box1103),(2400,box1104),(2490,box1105),(360,box1106),(300,box1107),(960,box1108),(180,box1109),(30,box1110),(420,box1111),(300,box1112),(2100,box1113),(1110,box1114),(240,box1115),(60,box1116),(390,box1117),(930,box1118),(1170,box1119)] [] 7350
private theorem checked181 : leaf181.checkCount tally 6 475020 mask179 pos179 neg162 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 29 6 pos179 neg162 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf181 thresholdOK eq179 checked181
private theorem ok179 : SignCertificate.Excludes 29 6 pos177 neg162 := SignCertificate.splitExcludes box1078 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 29 6 pos175 neg162 := SignCertificate.splitExcludes box1065 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 29 6 pos173 neg162 := SignCertificate.splitExcludes box1047 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 29 6 pos171 neg162 := SignCertificate.splitExcludes box1040 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 29 6 pos169 neg162 := SignCertificate.splitExcludes box862 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 29 6 pos167 neg162 := SignCertificate.splitExcludes box1024 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 29 6 pos165 neg162 := SignCertificate.splitExcludes box1015 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 29 6 pos163 neg162 := SignCertificate.splitExcludes box1006 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 29 6 pos160 neg162 := SignCertificate.splitExcludes box1000 (by decide) ok165 ok164
private noncomputable def box1120 : List (Fin 30) := [2,3,8,10,18,24,26]
private noncomputable def pos182 := box1120 :: pos162
private noncomputable def neg182 := box1120 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1120 ||| mask162
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1120 ||| a) eq162
private noncomputable def box1121 : List (Fin 30) := [4,7,14,15,20,21,25]
private noncomputable def box1122 : List (Fin 30) := [4,5,10,15,20,22,28]
private noncomputable def box1123 : List (Fin 30) := [4,7,11,12,20,21,28]
private noncomputable def box1124 : List (Fin 30) := [5,7,11,12,17,20,29]
private noncomputable def box1125 : List (Fin 30) := [1,7,14,18,20,22,29]
private noncomputable def box1126 : List (Fin 30) := [1,5,14,17,22,23,29]
private noncomputable def box1127 : List (Fin 30) := [1,7,13,15,21,23,29]
private noncomputable def box1128 : List (Fin 30) := [4,6,12,15,19,21,27]
private noncomputable def box1129 : List (Fin 30) := [4,11,12,14,16,20,27]
private noncomputable def box1130 : List (Fin 30) := [1,7,11,17,21,23,29]
private noncomputable def box1131 : List (Fin 30) := [4,5,11,15,20,21,29]
private noncomputable def box1132 : List (Fin 30) := [5,7,11,14,18,20,27]
private noncomputable def box1133 : List (Fin 30) := [5,10,13,15,19,22,23]
private noncomputable def box1134 : List (Fin 30) := [5,11,12,15,21,22,23]
private noncomputable def box1135 : List (Fin 30) := [4,7,11,15,16,22,27]
private noncomputable def leaf183 : SignCertificate.Tree 30 := .leaf [(1680,box1120),(720,box14),(1350,box12),(330,box1121),(180,box1122),(150,box1123),(30,box1124),(480,box1125),(660,box1126),(90,box1127),(240,box752),(360,box1128),(90,box1129),(60,box1130),(360,box1131),(60,box1132),(60,box1133),(90,box1134),(210,box1135)] [] 1680
private theorem checked183 : leaf183.checkCount tally 6 475020 mask162 pos162 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 29 6 pos162 neg182 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf183 thresholdOK eq162 checked183
private noncomputable def box1136 : List (Fin 30) := [1,3,6,10,15,26,29]
private noncomputable def pos184 := box1136 :: pos182
private noncomputable def neg184 := box1136 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1136 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1136 ||| a) eq182
private noncomputable def box1137 : List (Fin 30) := [5,9,12,14,18,22,24]
private noncomputable def box1138 : List (Fin 30) := [4,11,12,14,19,22,24]
private noncomputable def box1139 : List (Fin 30) := [2,7,14,19,21,23,25]
private noncomputable def box1140 : List (Fin 30) := [2,5,9,17,20,25,28]
private noncomputable def box1141 : List (Fin 30) := [4,7,12,17,19,21,25]
private noncomputable def box1142 : List (Fin 30) := [4,5,11,17,20,21,28]
private noncomputable def box1143 : List (Fin 30) := [2,7,11,18,21,22,27]
private noncomputable def box1144 : List (Fin 30) := [2,5,10,17,20,24,28]
private noncomputable def box1145 : List (Fin 30) := [4,8,11,17,20,22,24]
private noncomputable def box1146 : List (Fin 30) := [2,7,12,17,20,21,28]
private noncomputable def box1147 : List (Fin 30) := [2,5,13,17,19,23,28]
private noncomputable def box1148 : List (Fin 30) := [2,5,14,17,21,23,27]
private noncomputable def box1149 : List (Fin 30) := [4,5,14,18,20,21,27]
private noncomputable def box1150 : List (Fin 30) := [2,10,12,14,20,22,27]
private noncomputable def box1151 : List (Fin 30) := [5,9,13,14,19,21,24]
private noncomputable def leaf185 : SignCertificate.Tree 30 := .leaf [(1260,box1136),(510,box14),(60,box1137),(90,box1138),(60,box1139),(120,box1140),(330,box1141),(750,box12),(30,box1142),(90,box1143),(30,box1144),(780,box1145),(30,box1146),(300,box1147),(390,box1148),(30,box1149),(240,box1150),(300,box1151)] [] 1260
private theorem checked185 : leaf185.checkCount tally 6 475020 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 29 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1152 : List (Fin 30) := [1,2,7,11,20,26,29]
private noncomputable def pos186 := box1152 :: pos184
private noncomputable def neg186 := box1152 :: seedNeg
private noncomputable def mask186 : Nat := unionDigits% 30 1 1 mask110 [2,3,5,11,14,24,29] [3,5,7,10,15,21,26] [0,6,9,13,19,24,28] [2,3,8,11,19,21,27] [0,8,12,16,19,22,26] [2,3,8,10,18,24,26] [1,3,6,10,15,26,29] [1,2,7,11,20,26,29]
private theorem cached186 : fullMask 1 box1152 ||| mask184 = mask186 := by decide +kernel
private theorem eq186 : fullUnion 1 pos186 = mask186 := (congrArg (fun a => fullMask 1 box1152 ||| a) eq184).trans cached186
private noncomputable def box1153 : List (Fin 30) := [5,6,10,18,20,22,25]
private noncomputable def box1154 : List (Fin 30) := [5,10,13,14,17,21,24]
private noncomputable def box1155 : List (Fin 30) := [5,9,12,15,17,21,24]
private noncomputable def box1156 : List (Fin 30) := [4,6,14,17,18,22,25]
private noncomputable def box1157 : List (Fin 30) := [4,8,12,14,19,21,25]
private noncomputable def box1158 : List (Fin 30) := [4,8,13,15,18,22,24]
private noncomputable def box1159 : List (Fin 30) := [3,9,10,13,19,22,27]
private noncomputable def box1160 : List (Fin 30) := [3,5,10,14,21,23,28]
private noncomputable def box1161 : List (Fin 30) := [3,5,10,16,19,23,28]
private noncomputable def box1162 : List (Fin 30) := [3,5,14,17,19,22,27]
private noncomputable def box1163 : List (Fin 30) := [3,5,10,15,20,25,27]
private noncomputable def box1164 : List (Fin 30) := [3,5,9,17,21,24,27]
private noncomputable def box1165 : List (Fin 30) := [3,6,10,14,20,23,27]
private noncomputable def box1166 : List (Fin 30) := [4,10,14,17,19,21,23]
private noncomputable def box1167 : List (Fin 30) := [4,10,12,15,19,21,24]
private noncomputable def leaf187 : SignCertificate.Tree 30 := .leaf [(120,box1153),(1650,box14),(4410,box1152),(2760,box12),(30,box1154),(1110,box1155),(570,box1156),(690,box1157),(2070,box1158),(300,box1159),(300,box1160),(1350,box1161),(990,box1162),(270,box1163),(240,box1164),(960,box1165),(120,box1166),(960,box1167)] [] 4410
private theorem checked187 : leaf187.checkCount tally 6 475020 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 29 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1168 : List (Fin 30) := [3,5,10,14,18,20,23]
private noncomputable def pos188 := box1168 :: pos186
private noncomputable def neg188 := box1168 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1168 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1168 ||| a) eq186
private noncomputable def box1169 : List (Fin 30) := [2,4,8,17,21,26,29]
private noncomputable def box1170 : List (Fin 30) := [4,7,9,11,21,24,27]
private noncomputable def box1171 : List (Fin 30) := [1,4,12,19,22,24,29]
private noncomputable def box1172 : List (Fin 30) := [1,4,11,15,24,26,29]
private noncomputable def box1173 : List (Fin 30) := [4,8,12,13,15,22,27]
private noncomputable def box1174 : List (Fin 30) := [2,8,10,13,21,24,27]
private noncomputable def box1175 : List (Fin 30) := [2,7,12,16,19,22,27]
private noncomputable def box1176 : List (Fin 30) := [2,6,11,14,21,24,27]
private noncomputable def box1177 : List (Fin 30) := [2,7,9,15,22,24,27]
private noncomputable def box1178 : List (Fin 30) := [2,7,11,14,17,22,29]
private noncomputable def box1179 : List (Fin 30) := [4,7,10,11,20,22,28]
private noncomputable def box1180 : List (Fin 30) := [1,8,11,18,21,24,27]
private noncomputable def leaf189 : SignCertificate.Tree 30 := .leaf [(900,box1168),(210,box14),(300,box13),(750,box12),(360,box1169),(30,box1170),(150,box1171),(90,box1172),(60,box1173),(30,box1174),(120,box1175),(30,box1176),(60,box1177),(240,box1178),(90,box1179),(180,box1180)] [] 840
private theorem checked189 : leaf189.checkCount tally 6 475020 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 29 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1181 : List (Fin 30) := [1,4,8,12,20,23,29]
private noncomputable def pos190 := box1181 :: pos188
private noncomputable def neg190 := box1181 :: seedNeg
private noncomputable def mask190 := fullMask 1 box1181 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1181 ||| a) eq188
private noncomputable def box1182 : List (Fin 30) := [2,5,14,17,19,23,27]
private noncomputable def box1183 : List (Fin 30) := [3,7,12,14,19,22,26]
private noncomputable def box1184 : List (Fin 30) := [5,7,11,15,18,23,24]
private noncomputable def box1185 : List (Fin 30) := [2,7,10,16,21,24,26]
private noncomputable def box1186 : List (Fin 30) := [3,9,11,15,18,21,26]
private noncomputable def box1187 : List (Fin 30) := [3,10,11,14,19,21,26]
private noncomputable def box1188 : List (Fin 30) := [3,5,11,17,18,22,28]
private noncomputable def box1189 : List (Fin 30) := [3,6,11,17,19,22,26]
private noncomputable def box1190 : List (Fin 30) := [5,9,10,15,18,22,24]
private noncomputable def box1191 : List (Fin 30) := [2,7,14,15,18,22,27]
private noncomputable def box1192 : List (Fin 30) := [2,5,14,16,19,24,27]
private noncomputable def box1193 : List (Fin 30) := [4,7,13,17,19,21,24]
private noncomputable def leaf191 : SignCertificate.Tree 30 := .leaf [(60,box1182),(540,box12),(90,box13),(630,box1181),(30,box1183),(30,box148),(60,box1184),(30,box1185),(150,box1186),(150,box1187),(90,box1188),(180,box1189),(240,box371),(60,box1190),(240,box1191),(60,box1192),(60,box1193)] [] 630
private theorem checked191 : leaf191.checkCount tally 6 475020 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 29 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1194 : List (Fin 30) := [4,8,11,12,14,17,22]
private noncomputable def pos192 := box1194 :: pos190
private noncomputable def neg192 := box1194 :: seedNeg
private noncomputable def mask192 := fullMask 1 box1194 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1194 ||| a) eq190
private noncomputable def box1195 : List (Fin 30) := [2,5,9,18,20,25,27]
private noncomputable def box1196 : List (Fin 30) := [2,3,13,18,20,24,29]
private noncomputable def box1197 : List (Fin 30) := [1,3,10,18,23,26,29]
private noncomputable def box1198 : List (Fin 30) := [1,3,11,18,21,27,29]
private noncomputable def box1199 : List (Fin 30) := [2,5,7,15,20,26,29]
private noncomputable def box1200 : List (Fin 30) := [1,7,18,19,20,21,28]
private noncomputable def box1201 : List (Fin 30) := [1,5,16,19,23,24,26]
private noncomputable def box1202 : List (Fin 30) := [3,7,14,18,20,21,24]
private noncomputable def box1203 : List (Fin 30) := [2,7,10,15,19,23,27]
private noncomputable def box1204 : List (Fin 30) := [3,7,8,14,19,24,27]
private noncomputable def box1205 : List (Fin 30) := [1,3,9,17,24,27,29]
private noncomputable def box1206 : List (Fin 30) := [1,4,15,21,23,24,27]
private noncomputable def box1207 : List (Fin 30) := [1,6,14,18,20,23,27]
private noncomputable def leaf193 : SignCertificate.Tree 30 := .leaf [(30,box1195),(1170,box1194),(90,box13),(150,box1196),(1200,box12),(540,box1197),(90,box1198),(360,box1199),(60,box1200),(120,box1201),(90,box814),(360,box1202),(60,box1203),(660,box571),(90,box1204),(30,box1205),(90,box1206),(210,box1207)] [] 1260
private theorem checked193 : leaf193.checkCount tally 6 475020 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 29 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1208 : List (Fin 30) := [1,4,12,20,22,23,24]
private noncomputable def pos194 := box1208 :: pos192
private noncomputable def neg194 := box1208 :: seedNeg
private noncomputable def mask194 := fullMask 1 box1208 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1208 ||| a) eq192
private noncomputable def box1209 : List (Fin 30) := [1,5,15,17,21,23,27]
private noncomputable def box1210 : List (Fin 30) := [4,5,10,17,19,22,26]
private noncomputable def box1211 : List (Fin 30) := [4,5,10,13,18,21,29]
private noncomputable def box1212 : List (Fin 30) := [3,7,10,14,18,21,27]
private noncomputable def box1213 : List (Fin 30) := [1,3,11,17,21,26,29]
private noncomputable def box1214 : List (Fin 30) := [3,7,11,13,17,23,26]
private noncomputable def box1215 : List (Fin 30) := [2,8,10,12,17,22,29]
private noncomputable def box1216 : List (Fin 30) := [2,7,12,15,17,22,27]
private noncomputable def box1217 : List (Fin 30) := [2,5,12,14,18,22,29]
private noncomputable def box1218 : List (Fin 30) := [2,5,8,15,19,24,29]
private noncomputable def box1219 : List (Fin 30) := [3,8,11,15,18,20,26]
private noncomputable def box1220 : List (Fin 30) := [4,7,11,14,18,20,26]
private noncomputable def box1221 : List (Fin 30) := [2,7,10,17,19,21,27]
private noncomputable def box1222 : List (Fin 30) := [5,8,11,14,15,19,27]
private noncomputable def box1223 : List (Fin 30) := [4,8,11,12,15,19,29]
private noncomputable def box1224 : List (Fin 30) := [3,5,11,14,19,23,27]
private noncomputable def box1225 : List (Fin 30) := [4,8,11,13,17,19,27]
private noncomputable def leaf195 : SignCertificate.Tree 30 := .leaf [(210,box1209),(60,box13),(1860,box12),(180,box1210),(30,box1211),(720,box1212),(270,box1213),(180,box835),(60,box1214),(990,box1208),(330,box1215),(120,box1216),(60,box1217),(720,box1218),(390,box1219),(300,box1220),(270,box1221),(60,box1222),(120,box1223),(240,box1224),(60,box1225)] [(30,box668)] 1680
private theorem checked195 : leaf195.checkCount tally 6 475020 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 29 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1226 : List (Fin 30) := [3,5,10,14,21,23,26]
private noncomputable def box1227 : List (Fin 30) := [1,5,11,17,19,23,29]
private noncomputable def box1228 : List (Fin 30) := [1,5,11,14,20,24,29]
private noncomputable def box1229 : List (Fin 30) := [2,7,11,14,18,21,27]
private noncomputable def box1230 : List (Fin 30) := [2,7,11,13,17,22,27]
private noncomputable def box1231 : List (Fin 30) := [2,4,9,18,22,24,27]
private noncomputable def box1232 : List (Fin 30) := [2,4,14,18,20,22,27]
private noncomputable def box1233 : List (Fin 30) := [3,7,13,15,19,21,24]
private noncomputable def box1234 : List (Fin 30) := [3,8,14,16,18,22,23]
private noncomputable def box1235 : List (Fin 30) := [3,7,8,15,20,22,26]
private noncomputable def box1236 : List (Fin 30) := [1,4,12,15,22,24,29]
private noncomputable def box1237 : List (Fin 30) := [1,4,9,15,21,26,29]
private noncomputable def box1238 : List (Fin 30) := [3,8,10,12,18,22,26]
private noncomputable def box1239 : List (Fin 30) := [1,4,10,15,20,26,29]
private noncomputable def box1240 : List (Fin 30) := [4,8,10,15,18,21,24]
private noncomputable def box1241 : List (Fin 30) := [2,5,8,16,20,23,28]
private noncomputable def box1242 : List (Fin 30) := [1,4,12,17,20,24,29]
private noncomputable def box1243 : List (Fin 30) := [3,7,10,14,17,20,27]
private noncomputable def box1244 : List (Fin 30) := [3,7,8,12,19,23,27]
private noncomputable def box1245 : List (Fin 30) := [2,6,11,16,19,22,26]
private noncomputable def box1246 : List (Fin 30) := [2,5,10,17,20,22,27]
private noncomputable def box1247 : List (Fin 30) := [2,6,10,14,18,23,27]
private noncomputable def box1248 : List (Fin 30) := [2,5,11,15,19,23,27]
private noncomputable def leaf196 : SignCertificate.Tree 30 := .leaf [(960,box13),(1140,box1226),(1440,box1227),(990,box1228),(4290,box12),(1290,box1229),(390,box1230),(210,box1231),(720,box1232),(570,box1233),(270,box1234),(210,box1235),(900,box1236),(750,box1237),(1230,box1238),(90,box1239),(1500,box1240),(960,box1241),(1080,box1242),(750,box1243),(1080,box1244),(870,box1245),(450,box1246),(90,box1247),(270,box1248)] [] 5250
private theorem checked196 : leaf196.checkCount tally 6 475020 mask194 pos194 seedNeg := by decide +kernel
private theorem ok196 : SignCertificate.Excludes 29 6 pos194 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf196 thresholdOK eq194 checked196
private theorem ok194 : SignCertificate.Excludes 29 6 pos192 seedNeg := SignCertificate.splitExcludes box1208 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 29 6 pos190 seedNeg := SignCertificate.splitExcludes box1194 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 29 6 pos188 seedNeg := SignCertificate.splitExcludes box1181 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 29 6 pos186 seedNeg := SignCertificate.splitExcludes box1168 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 29 6 pos184 seedNeg := SignCertificate.splitExcludes box1152 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 29 6 pos182 seedNeg := SignCertificate.splitExcludes box1136 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 29 6 pos162 seedNeg := SignCertificate.splitExcludes box1120 (by decide) ok184 ok183
private theorem ok162 : SignCertificate.Excludes 29 6 pos160 seedNeg := SignCertificate.splitExcludes box999 (by decide) ok182 ok163
private theorem ok160 : SignCertificate.Excludes 29 6 pos116 seedNeg := SignCertificate.splitExcludes box988 (by decide) ok162 ok161
private theorem ok116 : SignCertificate.Excludes 29 6 pos114 seedNeg := SignCertificate.splitExcludes box668 (by decide) ok160 ok117
private theorem ok114 : SignCertificate.Excludes 29 6 pos112 seedNeg := SignCertificate.splitExcludes box660 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 29 6 pos110 seedNeg := SignCertificate.splitExcludes box652 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 29 6 pos108 seedNeg := SignCertificate.splitExcludes box642 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 29 6 pos106 seedNeg := SignCertificate.splitExcludes box633 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 seedNeg := SignCertificate.splitExcludes box621 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 seedNeg := SignCertificate.splitExcludes box611 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 seedNeg := SignCertificate.splitExcludes box605 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 seedNeg := SignCertificate.splitExcludes box595 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box590 (by decide) ok100 ok99
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok98 ok1

theorem region13 : SignCertificate.Excludes 29 6 [[0,3,10,16,21,26,27],[3,4,8,14,17,20,23],[1,5,9,11,15,20,25],[1,2,5,7,17,21,29],[3,5,7,10,14,17,21],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,6,9,13,16,25,28],[0,7,12,15,19,25,26],[0,8,12,16,18,23,27]] := ok0

end MMSConjecture.N30K7
