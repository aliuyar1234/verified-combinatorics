import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [2,5,8,13,16,20,23]
private noncomputable def box1 : List (Fin 30) := [1,5,8,12,16,22,27]
private noncomputable def box2 : List (Fin 30) := [0,6,13,16,20,25,27]
private noncomputable def box3 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def box4 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box5 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box6 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box7 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box8 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box9 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box10 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10]
private noncomputable def box11 : List (Fin 30) := [0,3,10,15,19,25,29]
private noncomputable def seedNeg : List (List (Fin 30)) := [box11]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [0,8,12,16,18,23,27] [0,6,13,16,20,25,27] [1,5,8,12,16,22,27] [2,5,8,13,16,20,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box12 : List (Fin 30) := [0,4,7,15,21,23,29]
private noncomputable def pos0 := box12 :: seedPos
private noncomputable def neg0 := box12 :: seedNeg
private noncomputable def mask0 := fullMask 1 box12 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box12 ||| a) seedEq
private noncomputable def box13 : List (Fin 30) := [1,2,6,12,19,23,28]
private noncomputable def pos1 := box13 :: seedPos
private noncomputable def neg1 := box13 :: neg0
private noncomputable def mask1 := fullMask 1 box13 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box13 ||| a) seedEq
private noncomputable def box14 : List (Fin 30) := [4,7,11,16,20,22,26]
private noncomputable def box15 : List (Fin 30) := [6,9,12,15,17,24,25]
private noncomputable def box16 : List (Fin 30) := [5,9,13,14,18,21,26]
private noncomputable def box17 : List (Fin 30) := [5,8,10,14,18,22,27]
private noncomputable def box18 : List (Fin 30) := [5,8,11,14,17,22,27]
private noncomputable def box19 : List (Fin 30) := [5,7,11,16,18,21,27]
private noncomputable def box20 : List (Fin 30) := [3,8,13,16,18,24,26]
private noncomputable def box21 : List (Fin 30) := [3,9,11,16,17,24,27]
private noncomputable def box22 : List (Fin 30) := [3,7,9,17,20,25,27]
private noncomputable def box23 : List (Fin 30) := [4,8,10,13,18,25,27]
private noncomputable def box24 : List (Fin 30) := [7,10,13,16,17,20,26]
private noncomputable def box25 : List (Fin 30) := [6,9,10,14,17,25,26]
private noncomputable def box26 : List (Fin 30) := [4,8,10,16,18,24,26]
private noncomputable def box27 : List (Fin 30) := [8,9,12,16,17,22,25]
private noncomputable def box28 : List (Fin 30) := [3,7,10,14,21,24,27]
private noncomputable def box29 : List (Fin 30) := [4,9,11,17,20,22,25]
private noncomputable def box30 : List (Fin 30) := [7,9,10,16,20,22,25]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(540,box11),(1050,box13),(240,box14),(30,box15),(510,box12),(450,box16),(150,box17),(390,box18),(60,box19),(210,box20),(240,box21),(30,box22),(150,box23),(90,box24),(30,box25),(30,box26),(120,box27),(30,box28),(120,box29),(30,box30)] [] 1050
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box31 : List (Fin 30) := [0,2,5,15,20,26,29]
private noncomputable def pos3 := box31 :: pos1
private noncomputable def neg3 := box31 :: neg0
private noncomputable def mask3 := fullMask 1 box31 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box31 ||| a) eq1
private noncomputable def box32 : List (Fin 30) := [4,7,9,11,14,18,23]
private noncomputable def pos4 := box32 :: pos1
private noncomputable def neg4 := box32 :: neg3
private noncomputable def mask4 := fullMask 1 box32 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box32 ||| a) eq1
private noncomputable def box33 : List (Fin 30) := [3,6,10,17,21,23,27]
private noncomputable def box34 : List (Fin 30) := [1,8,12,19,21,25,28]
private noncomputable def box35 : List (Fin 30) := [1,6,16,17,22,26,28]
private noncomputable def box36 : List (Fin 30) := [1,11,13,16,21,25,28]
private noncomputable def box37 : List (Fin 30) := [3,8,10,13,22,24,27]
private noncomputable def box38 : List (Fin 30) := [3,12,15,16,19,22,25]
private noncomputable def box39 : List (Fin 30) := [3,7,12,16,19,22,27]
private noncomputable def leaf5 : SignCertificate.Tree 30 := .leaf [(210,box31),(270,box32),(120,box33),(90,box34),(30,box35),(90,box36),(30,box37),(30,box38),(30,box39)] [] 210
private theorem checked5 : leaf5.checkCount tally 6 475020 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 29 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box40 : List (Fin 30) := [1,8,9,12,18,23,25]
private noncomputable def pos6 := box40 :: pos4
private noncomputable def neg6 := box40 :: neg3
private noncomputable def mask6 := fullMask 1 box40 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box40 ||| a) eq4
private noncomputable def box41 : List (Fin 30) := [4,11,14,16,20,22,24]
private noncomputable def box42 : List (Fin 30) := [4,7,11,14,17,22,28]
private noncomputable def box43 : List (Fin 30) := [4,7,12,15,19,21,27]
private noncomputable def box44 : List (Fin 30) := [3,7,11,17,19,22,27]
private noncomputable def box45 : List (Fin 30) := [3,6,11,15,17,24,28]
private noncomputable def box46 : List (Fin 30) := [3,6,10,14,19,24,28]
private noncomputable def box47 : List (Fin 30) := [3,6,12,16,21,22,27]
private noncomputable def box48 : List (Fin 30) := [6,10,12,14,17,20,27]
private noncomputable def box49 : List (Fin 30) := [6,7,11,14,19,21,27]
private noncomputable def box50 : List (Fin 30) := [6,11,13,16,19,21,24]
private noncomputable def box51 : List (Fin 30) := [5,10,11,13,17,22,27]
private noncomputable def box52 : List (Fin 30) := [5,7,10,16,17,21,28]
private noncomputable def box53 : List (Fin 30) := [4,8,10,14,17,24,27]
private noncomputable def box54 : List (Fin 30) := [3,9,11,16,19,21,27]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(6210,box31),(8070,box40),(540,box41),(3120,box42),(2100,box43),(330,box44),(1230,box45),(2490,box46),(2520,box47),(390,box48),(150,box49),(570,box50),(930,box12),(630,box51),(300,box52),(450,box53),(570,box54)] [] 7140
private theorem checked7 : leaf7.checkCount tally 6 475020 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box55 : List (Fin 30) := [1,8,11,14,17,21,25]
private noncomputable def pos8 := box55 :: pos6
private noncomputable def neg8 := box55 :: neg3
private noncomputable def mask8 := fullMask 1 box55 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box55 ||| a) eq6
private noncomputable def box56 : List (Fin 30) := [4,6,10,14,18,23,28]
private noncomputable def box57 : List (Fin 30) := [5,6,10,13,18,23,28]
private noncomputable def box58 : List (Fin 30) := [4,6,9,13,22,23,28]
private noncomputable def box59 : List (Fin 30) := [3,6,10,17,19,24,27]
private noncomputable def box60 : List (Fin 30) := [4,5,12,16,19,24,27]
private noncomputable def box61 : List (Fin 30) := [4,6,11,12,19,24,28]
private noncomputable def box62 : List (Fin 30) := [3,7,9,13,20,24,28]
private noncomputable def box63 : List (Fin 30) := [3,6,11,13,19,24,28]
private noncomputable def box64 : List (Fin 30) := [3,9,10,13,20,24,27]
private noncomputable def box65 : List (Fin 30) := [4,9,12,13,18,22,27]
private noncomputable def box66 : List (Fin 30) := [3,7,10,16,19,23,27]
private noncomputable def box67 : List (Fin 30) := [6,7,9,16,19,22,27]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(300,box31),(540,box55),(60,box56),(90,box57),(60,box58),(60,box59),(30,box60),(60,box61),(90,box62),(60,box63),(30,box64),(90,box65),(120,box12),(180,box66),(30,box67)] [] 420
private theorem checked9 : leaf9.checkCount tally 6 475020 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box68 : List (Fin 30) := [3,6,7,10,13,18,27]
private noncomputable def pos10 := box68 :: pos8
private noncomputable def neg10 := box68 :: neg3
private noncomputable def mask10 := fullMask 1 box68 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box68 ||| a) eq8
private noncomputable def box69 : List (Fin 30) := [4,9,12,17,21,23,24]
private noncomputable def box70 : List (Fin 30) := [1,9,13,18,20,24,28]
private noncomputable def box71 : List (Fin 30) := [1,9,12,17,22,24,28]
private noncomputable def box72 : List (Fin 30) := [4,8,11,17,19,23,25]
private noncomputable def box73 : List (Fin 30) := [4,8,12,16,20,22,25]
private noncomputable def box74 : List (Fin 30) := [1,8,14,16,21,25,28]
private noncomputable def box75 : List (Fin 30) := [2,11,14,15,21,23,26]
private noncomputable def box76 : List (Fin 30) := [2,10,14,18,21,24,25]
private noncomputable def box77 : List (Fin 30) := [8,10,12,14,18,21,25]
private noncomputable def box78 : List (Fin 30) := [5,8,12,14,19,23,25]
private noncomputable def box79 : List (Fin 30) := [1,12,14,21,23,25,26]
private noncomputable def box80 : List (Fin 30) := [4,9,11,17,19,22,25]
private noncomputable def box81 : List (Fin 30) := [4,9,14,16,19,21,25]
private noncomputable def box82 : List (Fin 30) := [1,11,14,19,20,23,28]
private noncomputable def box83 : List (Fin 30) := [1,11,12,16,22,24,28]
private noncomputable def box84 : List (Fin 30) := [5,8,14,16,19,23,24]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(1170,box31),(180,box69),(1500,box68),(30,box70),(300,box12),(690,box71),(240,box72),(150,box73),(300,box74),(270,box75),(30,box76),(120,box77),(30,box78),(30,box79),(360,box80),(210,box81),(150,box82),(270,box83),(270,box84)] [] 1470
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box85 : List (Fin 30) := [4,8,10,12,16,18,22]
private noncomputable def pos12 := box85 :: pos10
private noncomputable def neg12 := box85 :: neg3
private noncomputable def mask12 := fullMask 1 box85 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box85 ||| a) eq10
private noncomputable def box86 : List (Fin 30) := [1,9,13,17,20,24,28]
private noncomputable def box87 : List (Fin 30) := [1,7,10,19,22,25,28]
private noncomputable def box88 : List (Fin 30) := [3,6,10,14,21,24,27]
private noncomputable def box89 : List (Fin 30) := [3,6,11,13,21,25,27]
private noncomputable def box90 : List (Fin 30) := [3,7,9,14,19,23,28]
private noncomputable def box91 : List (Fin 30) := [1,7,14,19,23,25,27]
private noncomputable def box92 : List (Fin 30) := [3,7,9,13,23,25,27]
private noncomputable def box93 : List (Fin 30) := [1,7,14,17,21,24,28]
private noncomputable def box94 : List (Fin 30) := [1,6,13,16,24,25,28]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(210,box31),(270,box85),(30,box86),(30,box87),(60,box88),(60,box89),(60,box90),(60,box91),(30,box92),(60,box93),(30,box94)] [] 210
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box95 : List (Fin 30) := [1,4,6,12,19,23,28]
private noncomputable def pos14 := box95 :: pos12
private noncomputable def neg14 := box95 :: neg3
private noncomputable def mask14 := fullMask 1 box95 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box95 ||| a) eq12
private noncomputable def box96 : List (Fin 30) := [6,8,10,15,17,21,27]
private noncomputable def box97 : List (Fin 30) := [8,11,13,14,17,21,25]
private noncomputable def box98 : List (Fin 30) := [3,11,13,17,20,21,25]
private noncomputable def box99 : List (Fin 30) := [8,9,11,17,20,21,24]
private noncomputable def box100 : List (Fin 30) := [2,8,10,15,21,24,27]
private noncomputable def box101 : List (Fin 30) := [3,9,10,14,18,24,27]
private noncomputable def box102 : List (Fin 30) := [3,8,10,14,21,24,26]
private noncomputable def box103 : List (Fin 30) := [6,8,11,16,18,22,25]
private noncomputable def box104 : List (Fin 30) := [8,9,11,15,18,21,25]
private noncomputable def box105 : List (Fin 30) := [7,10,13,15,17,23,24]
private noncomputable def box106 : List (Fin 30) := [3,8,11,16,18,22,27]
private noncomputable def box107 : List (Fin 30) := [7,10,12,15,17,21,25]
private noncomputable def box108 : List (Fin 30) := [7,9,11,13,21,22,25]
private noncomputable def box109 : List (Fin 30) := [7,9,13,14,17,22,25]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(420,box95),(390,box31),(30,box96),(60,box97),(30,box98),(30,box99),(30,box12),(30,box100),(180,box101),(30,box102),(30,box103),(30,box104),(60,box105),(180,box106),(60,box107),(60,box108),(150,box109)] [] 420
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box110 : List (Fin 30) := [0,1,6,9,16,26,29]
private noncomputable def pos16 := box110 :: pos14
private noncomputable def neg16 := box110 :: neg3
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,2,6,12,19,23,28] [4,7,9,11,14,18,23] [1,8,9,12,18,23,25] [1,8,11,14,17,21,25] [3,6,7,10,13,18,27] [4,8,10,12,16,18,22] [1,4,6,12,19,23,28] [0,1,6,9,16,26,29]
private theorem cached16 : fullMask 1 box110 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box110 ||| a) eq14).trans cached16
private noncomputable def box111 : List (Fin 30) := [2,7,10,13,21,24,28]
private noncomputable def box112 : List (Fin 30) := [5,10,14,15,19,21,24]
private noncomputable def box113 : List (Fin 30) := [5,10,13,14,19,23,24]
private noncomputable def box114 : List (Fin 30) := [3,10,13,15,20,22,25]
private noncomputable def box115 : List (Fin 30) := [3,8,13,17,20,22,25]
private noncomputable def box116 : List (Fin 30) := [4,8,13,14,17,20,28]
private noncomputable def box117 : List (Fin 30) := [4,8,11,17,19,22,25]
private noncomputable def box118 : List (Fin 30) := [4,10,12,17,18,21,25]
private noncomputable def box119 : List (Fin 30) := [3,8,10,13,19,24,27]
private noncomputable def box120 : List (Fin 30) := [3,8,11,14,18,23,27]
private noncomputable def box121 : List (Fin 30) := [2,7,11,17,20,23,27]
private noncomputable def box122 : List (Fin 30) := [2,5,11,18,20,23,28]
private noncomputable def box123 : List (Fin 30) := [3,8,12,15,19,21,27]
private noncomputable def box124 : List (Fin 30) := [3,7,13,15,20,21,27]
private noncomputable def box125 : List (Fin 30) := [4,7,13,14,17,22,27]
private noncomputable def box126 : List (Fin 30) := [2,4,12,17,21,24,28]
private noncomputable def box127 : List (Fin 30) := [4,8,12,15,20,22,25]
private noncomputable def box128 : List (Fin 30) := [4,8,13,15,19,22,25]
private noncomputable def box129 : List (Fin 30) := [5,8,12,15,18,22,25]
private noncomputable def box130 : List (Fin 30) := [3,7,12,14,18,23,27]
private noncomputable def box131 : List (Fin 30) := [3,7,12,15,18,22,27]
private noncomputable def box132 : List (Fin 30) := [3,5,10,14,19,24,28]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(750,box111),(2730,box110),(420,box112),(360,box113),(270,box114),(150,box115),(30,box116),(480,box117),(510,box118),(60,box119),(390,box120),(720,box121),(810,box122),(300,box123),(300,box124),(390,box125),(450,box126),(450,box127),(420,box128),(450,box129),(450,box130),(120,box131),(690,box132)] [] 2730
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box133 : List (Fin 30) := [1,3,8,16,18,23,28]
private noncomputable def pos18 := box133 :: pos16
private noncomputable def neg18 := box133 :: neg3
private noncomputable def mask18 := fullMask 1 box133 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box133 ||| a) eq16
private noncomputable def box134 : List (Fin 30) := [4,6,10,12,21,25,27]
private noncomputable def box135 : List (Fin 30) := [4,6,11,13,21,24,26]
private noncomputable def box136 : List (Fin 30) := [6,8,11,14,19,22,25]
private noncomputable def box137 : List (Fin 30) := [4,9,12,16,20,22,24]
private noncomputable def box138 : List (Fin 30) := [4,7,10,14,17,24,27]
private noncomputable def box139 : List (Fin 30) := [5,9,11,13,17,21,27]
private noncomputable def box140 : List (Fin 30) := [6,9,12,13,19,22,25]
private noncomputable def box141 : List (Fin 30) := [6,10,11,13,19,22,25]
private noncomputable def box142 : List (Fin 30) := [7,10,12,13,19,21,25]
private noncomputable def box143 : List (Fin 30) := [5,9,10,12,19,22,27]
private noncomputable def box144 : List (Fin 30) := [2,7,11,14,21,24,27]
private noncomputable def box145 : List (Fin 30) := [6,10,12,13,20,21,25]
private noncomputable def box146 : List (Fin 30) := [4,9,12,14,18,21,26]
private noncomputable def box147 : List (Fin 30) := [6,9,12,14,17,22,25]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(690,box31),(840,box133),(30,box134),(30,box135),(30,box136),(120,box137),(390,box138),(180,box139),(150,box140),(300,box141),(150,box142),(90,box143),(150,box12),(150,box144),(30,box145),(120,box146),(150,box147)] [] 840
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box148 : List (Fin 30) := [2,6,9,12,16,20,26]
private noncomputable def pos20 := box148 :: pos18
private noncomputable def neg20 := box148 :: neg3
private noncomputable def mask20 := fullMask 1 box148 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box148 ||| a) eq18
private noncomputable def box149 : List (Fin 30) := [1,5,14,18,23,24,28]
private noncomputable def box150 : List (Fin 30) := [1,8,11,17,22,24,28]
private noncomputable def box151 : List (Fin 30) := [5,8,12,14,19,21,25]
private noncomputable def box152 : List (Fin 30) := [4,5,10,15,18,25,27]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(390,box148),(120,box149),(90,box150),(120,box11),(90,box12),(60,box151),(30,box152)] [] 210
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box153 : List (Fin 30) := [1,7,10,12,17,23,28]
private noncomputable def pos22 := box153 :: pos20
private noncomputable def neg22 := box153 :: neg3
private noncomputable def mask22 := fullMask 1 box153 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box153 ||| a) eq20
private noncomputable def box154 : List (Fin 30) := [3,7,11,16,19,21,27]
private noncomputable def box155 : List (Fin 30) := [4,7,9,18,19,21,27]
private noncomputable def box156 : List (Fin 30) := [3,8,14,17,18,22,25]
private noncomputable def box157 : List (Fin 30) := [4,9,13,14,19,21,25]
private noncomputable def box158 : List (Fin 30) := [3,6,11,14,19,23,27]
private noncomputable def box159 : List (Fin 30) := [4,9,13,16,18,22,24]
private noncomputable def box160 : List (Fin 30) := [6,9,11,13,18,22,25]
private noncomputable def box161 : List (Fin 30) := [3,7,11,13,18,24,27]
private noncomputable def box162 : List (Fin 30) := [4,8,11,14,21,22,25]
private noncomputable def box163 : List (Fin 30) := [4,6,13,15,21,22,25]
private noncomputable def box164 : List (Fin 30) := [3,6,9,16,19,24,27]
private noncomputable def box165 : List (Fin 30) := [5,8,11,14,18,22,25]
private noncomputable def box166 : List (Fin 30) := [6,8,11,14,19,21,25]
private noncomputable def box167 : List (Fin 30) := [6,8,9,14,18,21,27]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(840,box31),(840,box153),(150,box154),(30,box155),(90,box156),(210,box157),(150,box158),(240,box159),(30,box160),(180,box161),(180,box162),(180,box163),(270,box164),(120,box165),(30,box166),(60,box167)] [] 840
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box168 : List (Fin 30) := [4,10,11,12,16,18,23]
private noncomputable def pos24 := box168 :: pos22
private noncomputable def neg24 := box168 :: neg3
private noncomputable def mask24 := fullMask 1 box168 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box168 ||| a) eq22
private noncomputable def box169 : List (Fin 30) := [1,7,9,17,22,25,28]
private noncomputable def box170 : List (Fin 30) := [3,6,8,14,21,24,27]
private noncomputable def box171 : List (Fin 30) := [3,7,8,13,21,23,28]
private noncomputable def box172 : List (Fin 30) := [3,7,11,13,18,22,28]
private noncomputable def box173 : List (Fin 30) := [3,8,13,16,19,21,25]
private noncomputable def box174 : List (Fin 30) := [3,7,14,17,19,21,25]
private noncomputable def box175 : List (Fin 30) := [3,8,9,17,18,21,28]
private noncomputable def box176 : List (Fin 30) := [1,8,14,18,19,26,27]
private noncomputable def box177 : List (Fin 30) := [1,9,14,17,21,22,28]
private noncomputable def box178 : List (Fin 30) := [3,8,9,14,21,22,27]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(840,box31),(1080,box168),(720,box169),(600,box170),(30,box171),(30,box172),(30,box173),(60,box174),(30,box175),(90,box176),(30,box177),(60,box178)] [] 840
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box179 : List (Fin 30) := [1,7,12,17,19,22,25]
private noncomputable def pos26 := box179 :: pos24
private noncomputable def neg26 := box179 :: neg3
private noncomputable def mask26 := fullMask 1 box179 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box179 ||| a) eq24
private noncomputable def box180 : List (Fin 30) := [6,7,11,16,18,22,24]
private noncomputable def box181 : List (Fin 30) := [4,6,12,15,16,21,28]
private noncomputable def box182 : List (Fin 30) := [3,8,10,14,16,23,28]
private noncomputable def box183 : List (Fin 30) := [4,9,10,13,16,23,27]
private noncomputable def box184 : List (Fin 30) := [4,8,11,14,18,20,27]
private noncomputable def box185 : List (Fin 30) := [4,6,10,14,17,23,27]
private noncomputable def box186 : List (Fin 30) := [3,7,10,13,18,24,27]
private noncomputable def box187 : List (Fin 30) := [3,6,12,13,17,23,28]
private noncomputable def box188 : List (Fin 30) := [3,6,9,11,21,24,28]
private noncomputable def box189 : List (Fin 30) := [3,6,9,13,18,24,28]
private noncomputable def box190 : List (Fin 30) := [6,9,13,14,17,21,24]
private noncomputable def box191 : List (Fin 30) := [8,11,13,14,16,21,24]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(840,box31),(840,box179),(90,box180),(30,box181),(270,box182),(330,box183),(300,box184),(120,box185),(90,box186),(60,box187),(360,box188),(120,box189),(60,box190),(90,box191)] [] 840
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box192 : List (Fin 30) := [1,4,8,14,23,25,28]
private noncomputable def pos28 := box192 :: pos26
private noncomputable def neg28 := box192 :: neg3
private noncomputable def mask28 := fullMask 1 box192 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box192 ||| a) eq26
private noncomputable def box193 : List (Fin 30) := [7,9,11,16,18,19,24]
private noncomputable def box194 : List (Fin 30) := [6,7,10,14,17,21,25]
private noncomputable def box195 : List (Fin 30) := [6,7,10,13,17,22,25]
private noncomputable def box196 : List (Fin 30) := [1,9,12,17,20,23,28]
private noncomputable def box197 : List (Fin 30) := [3,9,11,16,19,22,24]
private noncomputable def box198 : List (Fin 30) := [3,7,12,13,18,21,27]
private noncomputable def box199 : List (Fin 30) := [6,10,11,16,18,19,24]
private noncomputable def box200 : List (Fin 30) := [4,8,10,12,17,22,27]
private noncomputable def box201 : List (Fin 30) := [6,8,10,12,16,21,27]
private noncomputable def box202 : List (Fin 30) := [6,9,11,13,17,22,24]
private noncomputable def box203 : List (Fin 30) := [4,6,10,13,17,22,27]
private noncomputable def box204 : List (Fin 30) := [1,9,14,17,19,23,28]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(210,box31),(150,box192),(30,box193),(30,box194),(30,box195),(30,box196),(90,box197),(120,box198),(60,box199),(30,box200),(30,box201),(30,box202),(30,box203),(30,box204)] [] 210
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box205 : List (Fin 30) := [1,8,11,16,21,25,26]
private noncomputable def box206 : List (Fin 30) := [1,8,11,15,20,25,27]
private noncomputable def box207 : List (Fin 30) := [1,8,11,14,21,23,28]
private noncomputable def box208 : List (Fin 30) := [1,8,12,18,20,21,28]
private noncomputable def box209 : List (Fin 30) := [2,6,14,16,18,22,24]
private noncomputable def box210 : List (Fin 30) := [2,6,7,10,13,25,29]
private noncomputable def box211 : List (Fin 30) := [0,6,10,17,21,22,29]
private noncomputable def box212 : List (Fin 30) := [0,6,10,19,25,26,27]
private noncomputable def box213 : List (Fin 30) := [0,6,11,13,18,25,29]
private noncomputable def box214 : List (Fin 30) := [0,6,11,15,22,27,28]
private noncomputable def box215 : List (Fin 30) := [4,5,8,14,19,21,25]
private noncomputable def box216 : List (Fin 30) := [3,5,10,14,19,20,26]
private noncomputable def box217 : List (Fin 30) := [4,5,10,15,18,20,25]
private noncomputable def box218 : List (Fin 30) := [7,9,12,14,16,17,24]
private noncomputable def box219 : List (Fin 30) := [8,9,10,13,15,17,26]
private noncomputable def box220 : List (Fin 30) := [1,3,13,17,19,27,28]
private noncomputable def box221 : List (Fin 30) := [3,9,12,13,18,21,23]
private noncomputable def box222 : List (Fin 30) := [1,4,13,19,22,23,27]
private noncomputable def box223 : List (Fin 30) := [3,4,9,12,18,23,27]
private noncomputable def box224 : List (Fin 30) := [3,4,7,13,20,23,27]
private noncomputable def box225 : List (Fin 30) := [3,4,10,13,18,23,26]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(450,box205),(240,box206),(15270,box207),(1650,box208),(2970,box209),(10620,box210),(270,box211),(2190,box212),(2700,box213),(8430,box214),(7830,box215),(7590,box216),(3060,box217),(13500,box31),(10440,box218),(1650,box219),(1740,box220),(9300,box221),(7740,box222),(5700,box223),(1050,box224),(1710,box225)] [] 27090
private theorem checked30 : leaf30.checkCount tally 6 475020 mask28 pos28 neg3 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq28 checked30
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg3 := SignCertificate.splitExcludes box192 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg3 := SignCertificate.splitExcludes box179 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg3 := SignCertificate.splitExcludes box168 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg3 := SignCertificate.splitExcludes box153 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg3 := SignCertificate.splitExcludes box148 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg3 := SignCertificate.splitExcludes box133 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg3 := SignCertificate.splitExcludes box110 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg3 := SignCertificate.splitExcludes box95 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg3 := SignCertificate.splitExcludes box85 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg3 := SignCertificate.splitExcludes box68 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 neg3 := SignCertificate.splitExcludes box55 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos4 neg3 := SignCertificate.splitExcludes box40 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.splitExcludes box32 (by decide) ok6 ok5
private noncomputable def box226 : List (Fin 30) := [1,7,11,13,17,21,23]
private noncomputable def pos31 := box226 :: pos3
private noncomputable def neg31 := box226 :: neg0
private noncomputable def mask31 := fullMask 1 box226 ||| mask3
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box226 ||| a) eq3
private noncomputable def box227 : List (Fin 30) := [4,5,9,14,19,26,28]
private noncomputable def box228 : List (Fin 30) := [4,6,9,14,19,26,27]
private noncomputable def box229 : List (Fin 30) := [5,6,9,15,18,25,27]
private noncomputable def box230 : List (Fin 30) := [3,6,10,12,20,26,28]
private noncomputable def box231 : List (Fin 30) := [3,6,8,16,19,26,28]
private noncomputable def box232 : List (Fin 30) := [2,5,12,16,22,24,28]
private noncomputable def box233 : List (Fin 30) := [2,5,12,15,20,27,28]
private noncomputable def box234 : List (Fin 30) := [2,5,10,17,20,27,28]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(150,box11),(330,box226),(60,box227),(90,box228),(60,box229),(30,box230),(30,box231),(60,box12),(30,box232),(30,box233),(30,box234)] [] 210
private theorem checked32 : leaf32.checkCount tally 6 475020 mask3 pos3 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos3 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq3 checked32
private noncomputable def box235 : List (Fin 30) := [2,6,9,12,17,19,22]
private noncomputable def pos33 := box235 :: pos31
private noncomputable def neg33 := box235 :: neg0
private noncomputable def mask33 := fullMask 1 box235 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box235 ||| a) eq31
private noncomputable def box236 : List (Fin 30) := [5,7,8,11,23,25,28]
private noncomputable def box237 : List (Fin 30) := [3,5,8,14,23,26,28]
private noncomputable def box238 : List (Fin 30) := [1,5,12,18,24,27,28]
private noncomputable def box239 : List (Fin 30) := [1,11,14,16,23,26,27]
private noncomputable def box240 : List (Fin 30) := [4,7,9,14,16,25,28]
private noncomputable def box241 : List (Fin 30) := [4,5,10,15,17,26,28]
private noncomputable def box242 : List (Fin 30) := [3,5,11,14,20,24,28]
private noncomputable def box243 : List (Fin 30) := [5,9,11,13,16,21,28]
private noncomputable def box244 : List (Fin 30) := [1,5,11,19,26,27,28]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(30,box236),(60,box237),(30,box11),(1050,box235),(180,box238),(600,box12),(390,box239),(120,box240),(30,box241),(120,box242),(30,box243),(60,box244)] [] 630
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box245 : List (Fin 30) := [4,6,8,11,14,17,22]
private noncomputable def pos35 := box245 :: pos33
private noncomputable def neg35 := box245 :: neg0
private noncomputable def mask35 := fullMask 1 box245 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box245 ||| a) eq33
private noncomputable def box246 : List (Fin 30) := [2,9,12,15,18,23,28]
private noncomputable def box247 : List (Fin 30) := [2,9,13,16,20,24,26]
private noncomputable def box248 : List (Fin 30) := [1,5,13,18,24,26,28]
private noncomputable def box249 : List (Fin 30) := [1,5,12,19,24,26,28]
private noncomputable def box250 : List (Fin 30) := [1,5,17,20,21,26,28]
private noncomputable def box251 : List (Fin 30) := [2,6,12,17,21,24,27]
private noncomputable def box252 : List (Fin 30) := [2,7,13,16,21,23,27]
private noncomputable def box253 : List (Fin 30) := [2,7,9,17,20,24,28]
private noncomputable def box254 : List (Fin 30) := [2,8,9,21,22,24,27]
private noncomputable def box255 : List (Fin 30) := [1,9,13,20,21,26,27]
private noncomputable def box256 : List (Fin 30) := [1,9,15,18,21,25,27]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(120,box246),(30,box247),(630,box11),(810,box245),(30,box248),(390,box249),(30,box250),(90,box251),(300,box252),(60,box253),(30,box254),(120,box255),(60,box256)] [] 630
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box257 : List (Fin 30) := [2,5,6,10,16,20,27]
private noncomputable def pos37 := box257 :: pos35
private noncomputable def neg37 := box257 :: neg0
private noncomputable def mask37 := fullMask 1 box257 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box257 ||| a) eq35
private noncomputable def box258 : List (Fin 30) := [4,9,13,14,18,21,26]
private noncomputable def box259 : List (Fin 30) := [1,8,14,18,22,23,28]
private noncomputable def box260 : List (Fin 30) := [1,8,13,17,21,24,28]
private noncomputable def box261 : List (Fin 30) := [1,7,12,18,22,24,28]
private noncomputable def box262 : List (Fin 30) := [4,10,12,14,17,22,26]
private noncomputable def box263 : List (Fin 30) := [1,11,14,21,22,25,26]
private noncomputable def box264 : List (Fin 30) := [4,9,12,13,18,23,26]
private noncomputable def box265 : List (Fin 30) := [3,7,13,14,19,24,26]
private noncomputable def box266 : List (Fin 30) := [6,9,13,14,17,22,25]
private noncomputable def box267 : List (Fin 30) := [8,9,11,14,16,22,26]
private noncomputable def box268 : List (Fin 30) := [3,8,11,17,18,23,26]
private noncomputable def box269 : List (Fin 30) := [1,12,16,18,22,25,26]
private noncomputable def box270 : List (Fin 30) := [1,9,14,17,19,25,28]
private noncomputable def box271 : List (Fin 30) := [1,9,12,17,21,24,28]
private noncomputable def box272 : List (Fin 30) := [4,9,12,14,19,23,25]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(810,box11),(1710,box257),(150,box258),(90,box259),(150,box260),(570,box261),(810,box12),(30,box262),(120,box263),(450,box264),(480,box265),(240,box266),(180,box267),(90,box268),(120,box269),(150,box270),(270,box271),(30,box272)] [(150,box31)] 1470
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box273 : List (Fin 30) := [1,8,10,13,17,19,26]
private noncomputable def pos39 := box273 :: pos37
private noncomputable def neg39 := box273 :: neg0
private noncomputable def mask39 := fullMask 1 box273 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box273 ||| a) eq37
private noncomputable def box274 : List (Fin 30) := [2,6,12,16,21,24,27]
private noncomputable def box275 : List (Fin 30) := [5,6,10,12,22,24,27]
private noncomputable def box276 : List (Fin 30) := [5,6,12,15,22,23,25]
private noncomputable def box277 : List (Fin 30) := [4,6,10,12,18,25,28]
private noncomputable def box278 : List (Fin 30) := [4,6,11,12,21,25,27]
private noncomputable def box279 : List (Fin 30) := [3,5,9,16,22,23,28]
private noncomputable def box280 : List (Fin 30) := [2,5,9,16,22,25,28]
private noncomputable def box281 : List (Fin 30) := [3,6,12,14,18,25,27]
private noncomputable def box282 : List (Fin 30) := [2,6,12,14,20,24,28]
private noncomputable def box283 : List (Fin 30) := [3,4,11,14,22,25,28]
private noncomputable def box284 : List (Fin 30) := [3,5,12,17,19,22,28]
private noncomputable def box285 : List (Fin 30) := [3,7,11,15,19,22,27]
private noncomputable def box286 : List (Fin 30) := [2,6,11,15,20,24,28]
private noncomputable def box287 : List (Fin 30) := [3,6,11,14,18,23,28]
private noncomputable def box288 : List (Fin 30) := [3,7,10,12,19,24,28]
private noncomputable def box289 : List (Fin 30) := [2,5,11,17,20,24,28]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(90,box11),(60,box274),(750,box12),(1230,box273),(30,box275),(240,box276),(30,box277),(30,box278),(300,box279),(150,box280),(270,box281),(120,box282),(30,box283),(30,box284),(60,box285),(30,box286),(30,box287),(30,box288),(90,box289)] [] 840
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box290 : List (Fin 30) := [1,3,10,16,18,20,26]
private noncomputable def pos41 := box290 :: pos39
private noncomputable def neg41 := box290 :: neg0
private noncomputable def mask41 : Nat := unionDigits% 30 1 1 seedMask [1,2,6,12,19,23,28] [0,2,5,15,20,26,29] [1,7,11,13,17,21,23] [2,6,9,12,17,19,22] [4,6,8,11,14,17,22] [2,5,6,10,16,20,27] [1,8,10,13,17,19,26] [1,3,10,16,18,20,26]
private theorem cached41 : fullMask 1 box290 ||| mask39 = mask41 := by decide +kernel
private theorem eq41 : fullUnion 1 pos41 = mask41 := (congrArg (fun a => fullMask 1 box290 ||| a) eq39).trans cached41
private noncomputable def box291 : List (Fin 30) := [6,7,12,13,17,22,27]
private noncomputable def box292 : List (Fin 30) := [4,6,12,13,17,23,28]
private noncomputable def box293 : List (Fin 30) := [2,6,10,14,22,24,28]
private noncomputable def box294 : List (Fin 30) := [4,6,9,12,19,25,28]
private noncomputable def box295 : List (Fin 30) := [4,6,8,13,19,25,28]
private noncomputable def box296 : List (Fin 30) := [5,9,12,14,19,21,25]
private noncomputable def box297 : List (Fin 30) := [7,8,11,14,17,24,25]
private noncomputable def box298 : List (Fin 30) := [2,9,12,14,17,25,28]
private noncomputable def box299 : List (Fin 30) := [2,9,11,14,21,24,27]
private noncomputable def box300 : List (Fin 30) := [5,7,9,13,19,23,27]
private noncomputable def box301 : List (Fin 30) := [5,6,11,13,19,23,27]
private noncomputable def box302 : List (Fin 30) := [2,8,11,13,19,25,28]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(60,box291),(210,box12),(240,box290),(30,box292),(30,box293),(30,box294),(30,box295),(30,box296),(30,box297),(60,box298),(60,box299),(30,box300),(30,box301),(30,box302)] [] 210
private theorem checked42 : leaf42.checkCount tally 6 475020 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box303 : List (Fin 30) := [3,5,8,11,13,21,24]
private noncomputable def pos43 := box303 :: pos41
private noncomputable def neg43 := box303 :: neg0
private noncomputable def mask43 := fullMask 1 box303 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box303 ||| a) eq41
private noncomputable def box304 : List (Fin 30) := [1,6,15,17,20,26,28]
private noncomputable def box305 : List (Fin 30) := [1,6,15,19,22,26,27]
private noncomputable def box306 : List (Fin 30) := [2,10,14,17,18,22,27]
private noncomputable def box307 : List (Fin 30) := [2,9,14,16,18,23,27]
private noncomputable def box308 : List (Fin 30) := [2,7,9,18,20,23,28]
private noncomputable def box309 : List (Fin 30) := [1,7,12,17,20,26,28]
private noncomputable def box310 : List (Fin 30) := [2,9,12,18,19,22,27]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(60,box304),(30,box305),(150,box11),(270,box303),(30,box306),(120,box307),(30,box308),(60,box12),(120,box309),(30,box310)] [] 210
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box311 : List (Fin 30) := [1,2,5,12,18,27,28]
private noncomputable def pos45 := box311 :: pos43
private noncomputable def neg45 := box311 :: neg0
private noncomputable def mask45 := fullMask 1 box311 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box311 ||| a) eq43
private noncomputable def box312 : List (Fin 30) := [6,10,11,16,19,20,25]
private noncomputable def box313 : List (Fin 30) := [3,7,11,17,20,22,26]
private noncomputable def box314 : List (Fin 30) := [3,8,12,14,19,23,26]
private noncomputable def box315 : List (Fin 30) := [6,9,12,15,19,21,24]
private noncomputable def box316 : List (Fin 30) := [7,9,13,15,17,22,24]
private noncomputable def box317 : List (Fin 30) := [8,9,12,16,17,22,24]
private noncomputable def box318 : List (Fin 30) := [6,9,13,16,17,22,24]
private noncomputable def box319 : List (Fin 30) := [4,8,10,14,20,22,26]
private noncomputable def box320 : List (Fin 30) := [6,9,11,14,19,20,26]
private noncomputable def box321 : List (Fin 30) := [6,8,11,14,18,22,25]
private noncomputable def box322 : List (Fin 30) := [4,8,11,14,18,22,26]
private noncomputable def box323 : List (Fin 30) := [6,9,10,14,18,21,26]
private noncomputable def box324 : List (Fin 30) := [3,8,11,16,20,24,25]
private noncomputable def box325 : List (Fin 30) := [7,9,11,16,19,21,24]
private noncomputable def box326 : List (Fin 30) := [6,10,11,14,19,23,24]
private noncomputable def box327 : List (Fin 30) := [6,10,13,14,17,21,25]
private noncomputable def box328 : List (Fin 30) := [7,9,11,13,16,23,26]
private noncomputable def box329 : List (Fin 30) := [3,9,11,17,19,23,25]
private noncomputable def box330 : List (Fin 30) := [6,8,11,13,17,23,26]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(9030,box311),(3270,box11),(5760,box12),(30,box312),(780,box313),(1140,box314),(150,box315),(1590,box316),(90,box317),(3090,box318),(3180,box319),(1860,box320),(210,box321),(90,box322),(690,box323),(3180,box324),(750,box325),(180,box326),(1680,box327),(150,box328),(660,box329),(1140,box330)] [] 9030
private theorem checked46 : leaf46.checkCount tally 6 475020 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box331 : List (Fin 30) := [2,8,10,11,14,19,26]
private noncomputable def pos47 := box331 :: pos45
private noncomputable def neg47 := box331 :: neg0
private noncomputable def mask47 := fullMask 1 box331 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box331 ||| a) eq45
private noncomputable def box332 : List (Fin 30) := [1,6,13,17,22,24,28]
private noncomputable def box333 : List (Fin 30) := [5,6,14,16,18,24,25]
private noncomputable def box334 : List (Fin 30) := [3,5,12,17,18,25,27]
private noncomputable def box335 : List (Fin 30) := [5,9,14,15,18,20,25]
private noncomputable def box336 : List (Fin 30) := [3,6,9,17,19,24,27]
private noncomputable def box337 : List (Fin 30) := [1,5,13,18,22,25,28]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(90,box332),(300,box331),(210,box12),(30,box333),(30,box334),(30,box335),(90,box336),(120,box337)] [] 210
private theorem checked48 : leaf48.checkCount tally 6 475020 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box338 : List (Fin 30) := [1,6,9,10,17,20,28]
private noncomputable def pos49 := box338 :: pos47
private noncomputable def neg49 := box338 :: neg0
private noncomputable def mask49 := fullMask 1 box338 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box338 ||| a) eq47
private noncomputable def box339 : List (Fin 30) := [2,5,11,16,22,25,27]
private noncomputable def box340 : List (Fin 30) := [2,8,12,16,19,23,27]
private noncomputable def box341 : List (Fin 30) := [3,8,12,14,18,24,26]
private noncomputable def box342 : List (Fin 30) := [5,7,13,14,17,22,26]
private noncomputable def box343 : List (Fin 30) := [4,7,12,13,18,22,27]
private noncomputable def box344 : List (Fin 30) := [2,5,13,19,21,23,27]
private noncomputable def box345 : List (Fin 30) := [5,8,12,15,19,22,24]
private noncomputable def box346 : List (Fin 30) := [4,10,13,14,19,21,25]
private noncomputable def box347 : List (Fin 30) := [2,10,13,16,19,23,26]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(60,box11),(210,box338),(120,box339),(30,box340),(150,box12),(150,box341),(30,box342),(30,box343),(30,box344),(30,box345),(30,box346),(30,box347)] [] 210
private theorem checked50 : leaf50.checkCount tally 6 475020 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box348 : List (Fin 30) := [1,4,7,14,19,23,26]
private noncomputable def pos51 := box348 :: pos49
private noncomputable def neg51 := box348 :: neg0
private noncomputable def mask51 := fullMask 1 box348 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box348 ||| a) eq49
private noncomputable def box349 : List (Fin 30) := [3,6,11,13,17,25,28]
private noncomputable def box350 : List (Fin 30) := [6,10,12,16,17,21,24]
private noncomputable def box351 : List (Fin 30) := [3,6,12,17,18,22,27]
private noncomputable def box352 : List (Fin 30) := [2,9,11,16,18,22,28]
private noncomputable def box353 : List (Fin 30) := [5,8,12,13,17,21,27]
private noncomputable def box354 : List (Fin 30) := [3,6,9,13,18,25,28]
private noncomputable def box355 : List (Fin 30) := [6,9,11,12,18,21,27]
private noncomputable def box356 : List (Fin 30) := [5,6,9,12,18,24,28]
private noncomputable def box357 : List (Fin 30) := [6,9,11,13,17,24,25]
private noncomputable def box358 : List (Fin 30) := [5,6,10,13,21,22,27]
private noncomputable def box359 : List (Fin 30) := [2,6,10,13,23,24,28]
private noncomputable def box360 : List (Fin 30) := [2,6,11,13,20,25,28]
private noncomputable def box361 : List (Fin 30) := [3,6,12,13,20,22,28]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(450,box11),(180,box12),(750,box348),(30,box349),(90,box350),(90,box351),(420,box352),(330,box353),(30,box354),(60,box355),(30,box356),(90,box357),(30,box358),(60,box359),(30,box360),(30,box361)] [] 630
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box362 : List (Fin 30) := [1,2,11,16,18,24,27]
private noncomputable def pos53 := box362 :: pos51
private noncomputable def neg53 := box362 :: neg0
private noncomputable def mask53 := fullMask 1 box362 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box362 ||| a) eq51
private noncomputable def box363 : List (Fin 30) := [5,8,10,14,19,22,25]
private noncomputable def box364 : List (Fin 30) := [5,8,11,12,20,22,26]
private noncomputable def box365 : List (Fin 30) := [6,9,10,13,17,22,26]
private noncomputable def box366 : List (Fin 30) := [3,5,9,14,20,24,28]
private noncomputable def box367 : List (Fin 30) := [3,9,12,14,18,20,28]
private noncomputable def box368 : List (Fin 30) := [3,7,8,13,19,25,28]
private noncomputable def box369 : List (Fin 30) := [6,8,12,14,17,20,26]
private noncomputable def box370 : List (Fin 30) := [3,5,10,13,19,25,28]
private noncomputable def box371 : List (Fin 30) := [4,6,10,13,18,22,28]
private noncomputable def box372 : List (Fin 30) := [3,9,12,15,19,22,25]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(210,box12),(210,box362),(30,box363),(30,box364),(90,box365),(60,box366),(30,box367),(30,box368),(90,box369),(60,box370),(30,box371),(30,box372)] [] 210
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box373 : List (Fin 30) := [1,2,6,18,22,24,27]
private noncomputable def pos55 := box373 :: pos53
private noncomputable def neg55 := box373 :: neg0
private noncomputable def mask55 := fullMask 1 box373 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box373 ||| a) eq53
private noncomputable def box374 : List (Fin 30) := [5,8,11,13,16,20,28]
private noncomputable def box375 : List (Fin 30) := [3,9,13,14,17,23,26]
private noncomputable def box376 : List (Fin 30) := [5,9,12,14,17,20,26]
private noncomputable def box377 : List (Fin 30) := [4,9,12,16,17,21,25]
private noncomputable def box378 : List (Fin 30) := [6,9,10,13,16,23,26]
private noncomputable def box379 : List (Fin 30) := [4,8,10,12,19,21,28]
private noncomputable def box380 : List (Fin 30) := [7,8,11,14,16,21,26]
private noncomputable def box381 : List (Fin 30) := [4,7,11,14,19,23,25]
private noncomputable def box382 : List (Fin 30) := [3,7,11,12,17,24,28]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(120,box11),(90,box12),(210,box373),(120,box374),(60,box375),(90,box376),(30,box377),(30,box378),(60,box379),(30,box380),(30,box381),(30,box382)] [] 210
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box383 : List (Fin 30) := [2,5,7,11,17,22,27]
private noncomputable def pos57 := box383 :: pos55
private noncomputable def neg57 := box383 :: neg0
private noncomputable def mask57 : Nat := unionDigits% 30 1 1 mask41 [3,5,8,11,13,21,24] [1,2,5,12,18,27,28] [2,8,10,11,14,19,26] [1,6,9,10,17,20,28] [1,4,7,14,19,23,26] [1,2,11,16,18,24,27] [1,2,6,18,22,24,27] [2,5,7,11,17,22,27]
private theorem cached57 : fullMask 1 box383 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box383 ||| a) eq55).trans cached57
private noncomputable def box384 : List (Fin 30) := [1,9,13,20,22,24,26]
private noncomputable def box385 : List (Fin 30) := [1,13,14,19,20,24,26]
private noncomputable def box386 : List (Fin 30) := [6,9,11,13,16,21,26]
private noncomputable def box387 : List (Fin 30) := [1,9,12,16,20,24,28]
private noncomputable def box388 : List (Fin 30) := [1,8,13,16,19,25,28]
private noncomputable def box389 : List (Fin 30) := [1,8,13,15,20,25,28]
private noncomputable def box390 : List (Fin 30) := [4,9,10,14,18,21,26]
private noncomputable def box391 : List (Fin 30) := [4,6,10,16,20,23,25]
private noncomputable def box392 : List (Fin 30) := [4,6,13,16,18,21,26]
private noncomputable def box393 : List (Fin 30) := [4,6,11,14,18,23,26]
private noncomputable def box394 : List (Fin 30) := [3,6,12,14,19,24,26]
private noncomputable def box395 : List (Fin 30) := [6,9,12,14,16,21,25]
private noncomputable def box396 : List (Fin 30) := [6,8,12,14,18,21,24]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(540,box383),(270,box11),(30,box384),(90,box385),(30,box386),(210,box387),(30,box388),(60,box389),(120,box390),(150,box12),(30,box391),(30,box392),(90,box393),(30,box394),(30,box395),(60,box396)] [] 420
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box397 : List (Fin 30) := [1,3,8,12,18,26,28]
private noncomputable def pos59 := box397 :: pos57
private noncomputable def neg59 := box397 :: neg0
private noncomputable def mask59 := fullMask 1 box397 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box397 ||| a) eq57
private noncomputable def box398 : List (Fin 30) := [1,6,10,16,22,26,28]
private noncomputable def box399 : List (Fin 30) := [4,8,10,15,18,22,25]
private noncomputable def box400 : List (Fin 30) := [5,9,11,15,19,20,24]
private noncomputable def box401 : List (Fin 30) := [5,7,11,16,18,22,24]
private noncomputable def box402 : List (Fin 30) := [6,7,11,14,17,22,25]
private noncomputable def box403 : List (Fin 30) := [6,10,11,14,17,21,24]
private noncomputable def box404 : List (Fin 30) := [2,11,13,17,19,22,25]
private noncomputable def box405 : List (Fin 30) := [2,10,14,16,20,22,25]
private noncomputable def box406 : List (Fin 30) := [5,9,10,14,19,22,24]
private noncomputable def box407 : List (Fin 30) := [5,9,12,14,17,20,25]
private noncomputable def box408 : List (Fin 30) := [2,9,12,15,19,22,27]
private noncomputable def box409 : List (Fin 30) := [5,9,13,15,16,22,24]
private noncomputable def box410 : List (Fin 30) := [2,6,11,16,20,24,27]
private noncomputable def box411 : List (Fin 30) := [5,8,10,13,19,22,25]
private noncomputable def box412 : List (Fin 30) := [6,7,10,13,17,21,27]
private noncomputable def box413 : List (Fin 30) := [5,9,10,13,16,21,27]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(60,box398),(1680,box11),(30,box399),(7560,box12),(9180,box397),(630,box400),(30,box401),(780,box402),(930,box403),(1950,box404),(660,box405),(2160,box406),(1680,box185),(3030,box407),(1710,box408),(570,box409),(4920,box410),(1110,box411),(870,box412),(60,box413)] [] 9240
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box414 : List (Fin 30) := [1,6,9,16,19,22,25]
private noncomputable def pos61 := box414 :: pos59
private noncomputable def neg61 := box414 :: neg0
private noncomputable def mask61 := fullMask 1 box414 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box414 ||| a) eq59
private noncomputable def box415 : List (Fin 30) := [4,5,11,14,18,23,27]
private noncomputable def box416 : List (Fin 30) := [5,7,12,13,18,20,26]
private noncomputable def box417 : List (Fin 30) := [2,8,11,14,17,24,28]
private noncomputable def box418 : List (Fin 30) := [2,5,11,13,20,26,28]
private noncomputable def box419 : List (Fin 30) := [3,8,10,12,18,24,27]
private noncomputable def box420 : List (Fin 30) := [3,8,12,14,17,21,27]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(60,box11),(210,box414),(150,box12),(60,box415),(60,box416),(120,box417),(90,box418),(90,box419),(60,box420)] [] 210
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box421 : List (Fin 30) := [4,5,9,13,16,18,24]
private noncomputable def pos63 := box421 :: pos61
private noncomputable def neg63 := box421 :: neg0
private noncomputable def mask63 := fullMask 1 box421 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box421 ||| a) eq61
private noncomputable def box422 : List (Fin 30) := [1,9,12,17,22,23,27]
private noncomputable def box423 : List (Fin 30) := [1,8,12,19,21,22,28]
private noncomputable def box424 : List (Fin 30) := [1,7,11,18,22,23,28]
private noncomputable def box425 : List (Fin 30) := [2,5,8,14,22,26,28]
private noncomputable def box426 : List (Fin 30) := [2,6,8,13,23,25,28]
private noncomputable def box427 : List (Fin 30) := [2,8,11,14,21,24,26]
private noncomputable def box428 : List (Fin 30) := [2,7,8,17,22,25,27]
private noncomputable def box429 : List (Fin 30) := [2,8,12,14,20,22,27]
private noncomputable def box430 : List (Fin 30) := [3,7,11,12,21,22,27]
private noncomputable def box431 : List (Fin 30) := [2,7,11,15,17,23,28]
private noncomputable def box432 : List (Fin 30) := [1,7,10,15,21,26,28]
private noncomputable def box433 : List (Fin 30) := [1,7,11,17,20,25,28]
private noncomputable def box434 : List (Fin 30) := [1,7,8,17,24,26,28]
private noncomputable def box435 : List (Fin 30) := [1,6,10,14,23,27,28]
private noncomputable def box436 : List (Fin 30) := [1,6,12,17,22,26,27]
private noncomputable def box437 : List (Fin 30) := [1,8,12,17,20,26,27]
private noncomputable def box438 : List (Fin 30) := [2,8,11,17,19,23,26]
private noncomputable def box439 : List (Fin 30) := [2,6,10,14,20,23,28]
private noncomputable def box440 : List (Fin 30) := [3,8,11,14,19,21,26]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(1110,box11),(1590,box421),(90,box422),(120,box423),(90,box424),(30,box425),(90,box426),(150,box427),(90,box428),(510,box429),(240,box430),(60,box431),(270,box432),(330,box433),(30,box434),(30,box435),(510,box436),(210,box437),(570,box12),(120,box438),(630,box439),(330,box440)] [] 1680
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box441 : List (Fin 30) := [0,5,9,11,15,20,29]
private noncomputable def pos65 := box441 :: pos63
private noncomputable def neg65 := box441 :: neg0
private noncomputable def mask65 := fullMask 1 box441 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box441 ||| a) eq63
private noncomputable def box442 : List (Fin 30) := [1,5,15,18,21,25,27]
private noncomputable def box443 : List (Fin 30) := [2,7,11,13,19,25,27]
private noncomputable def box444 : List (Fin 30) := [1,4,13,19,22,24,28]
private noncomputable def box445 : List (Fin 30) := [1,10,14,18,21,24,25]
private noncomputable def box446 : List (Fin 30) := [2,7,10,13,19,23,28]
private noncomputable def box447 : List (Fin 30) := [3,8,10,16,18,23,25]
private noncomputable def box448 : List (Fin 30) := [2,8,13,16,19,23,25]
private noncomputable def box449 : List (Fin 30) := [2,7,10,14,21,23,27]
private noncomputable def box450 : List (Fin 30) := [4,6,10,14,17,24,26]
private noncomputable def box451 : List (Fin 30) := [3,6,10,16,18,23,26]
private noncomputable def box452 : List (Fin 30) := [2,8,12,16,19,21,27]
private noncomputable def box453 : List (Fin 30) := [2,6,8,17,21,25,27]
private noncomputable def box454 : List (Fin 30) := [3,6,12,17,19,22,25]
private noncomputable def box455 : List (Fin 30) := [1,7,12,17,22,24,27]
private noncomputable def box456 : List (Fin 30) := [2,4,14,17,18,24,28]
private noncomputable def box457 : List (Fin 30) := [1,8,14,17,19,25,27]
private noncomputable def box458 : List (Fin 30) := [2,4,8,16,21,26,28]
private noncomputable def box459 : List (Fin 30) := [3,7,12,14,18,21,26]
private noncomputable def box460 : List (Fin 30) := [4,8,12,13,17,22,25]
private noncomputable def box461 : List (Fin 30) := [3,7,12,14,16,22,27]
private noncomputable def box462 : List (Fin 30) := [4,6,10,13,17,23,27]
private noncomputable def box463 : List (Fin 30) := [1,6,12,14,22,25,28]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(30,box442),(150,box443),(4200,box441),(2040,box444),(150,box445),(660,box446),(870,box447),(780,box448),(180,box449),(630,box450),(1200,box451),(210,box452),(1260,box453),(30,box454),(1110,box455),(270,box456),(330,box457),(690,box458),(1680,box459),(60,box460),(420,box461),(510,box462),(540,box463)] [] 4200
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box464 : List (Fin 30) := [2,8,12,14,18,20,24]
private noncomputable def pos67 := box464 :: pos65
private noncomputable def neg67 := box464 :: neg0
private noncomputable def mask67 := fullMask 1 box464 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box464 ||| a) eq65
private noncomputable def box465 : List (Fin 30) := [3,6,11,15,17,23,26]
private noncomputable def box466 : List (Fin 30) := [1,7,11,13,22,25,28]
private noncomputable def box467 : List (Fin 30) := [3,7,11,13,19,22,26]
private noncomputable def box468 : List (Fin 30) := [3,6,10,16,18,21,27]
private noncomputable def box469 : List (Fin 30) := [1,6,10,16,21,25,28]
private noncomputable def box470 : List (Fin 30) := [5,6,11,12,16,23,27]
private noncomputable def box471 : List (Fin 30) := [5,6,9,13,17,23,27]
private noncomputable def box472 : List (Fin 30) := [4,6,9,13,19,22,27]
private noncomputable def box473 : List (Fin 30) := [1,5,11,14,22,27,28]
private noncomputable def box474 : List (Fin 30) := [3,7,9,11,19,23,28]
private noncomputable def box475 : List (Fin 30) := [1,5,10,15,22,26,28]
private noncomputable def box476 : List (Fin 30) := [1,9,11,16,20,23,28]
private noncomputable def box477 : List (Fin 30) := [1,5,9,17,22,26,28]
private noncomputable def box478 : List (Fin 30) := [1,5,11,17,24,26,27]
private noncomputable def box479 : List (Fin 30) := [4,7,10,11,17,24,27]
private noncomputable def box480 : List (Fin 30) := [2,5,11,16,19,25,27]
private noncomputable def box481 : List (Fin 30) := [4,8,11,16,17,19,26]
private noncomputable def box482 : List (Fin 30) := [4,8,11,13,16,20,27]
private noncomputable def box483 : List (Fin 30) := [5,9,11,13,17,19,26]
private noncomputable def box484 : List (Fin 30) := [3,6,9,14,18,23,27]
private noncomputable def box485 : List (Fin 30) := [3,7,10,13,17,23,27]
private noncomputable def box486 : List (Fin 30) := [3,6,11,13,16,25,27]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(4080,box12),(5850,box464),(2220,box11),(270,box465),(60,box466),(870,box467),(270,box468),(1950,box469),(450,box470),(210,box471),(1350,box472),(270,box473),(30,box474),(600,box475),(240,box476),(3150,box477),(30,box478),(420,box479),(450,box480),(240,box481),(210,box482),(1140,box483),(180,box484),(840,box485),(1620,box486)] [] 6300
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box487 : List (Fin 30) := [2,4,11,18,19,24,27]
private noncomputable def box488 : List (Fin 30) := [3,7,8,14,16,24,27]
private noncomputable def box489 : List (Fin 30) := [1,3,12,17,21,26,28]
private noncomputable def box490 : List (Fin 30) := [1,8,12,17,20,24,26]
private noncomputable def box491 : List (Fin 30) := [3,7,12,13,18,21,26]
private noncomputable def box492 : List (Fin 30) := [4,6,11,13,16,22,26]
private noncomputable def box493 : List (Fin 30) := [2,6,11,16,19,22,27]
private noncomputable def box494 : List (Fin 30) := [1,5,12,16,20,24,28]
private noncomputable def box495 : List (Fin 30) := [1,9,10,18,21,24,26]
private noncomputable def box496 : List (Fin 30) := [3,5,10,13,17,22,28]
private noncomputable def box497 : List (Fin 30) := [3,5,9,13,18,22,28]
private noncomputable def box498 : List (Fin 30) := [5,7,10,13,17,19,26]
private noncomputable def box499 : List (Fin 30) := [1,6,10,13,21,25,28]
private noncomputable def box500 : List (Fin 30) := [1,5,11,14,21,25,28]
private noncomputable def box501 : List (Fin 30) := [5,7,9,14,17,21,25]
private noncomputable def box502 : List (Fin 30) := [2,6,11,14,19,23,27]
private noncomputable def box503 : List (Fin 30) := [5,8,9,13,16,20,26]
private noncomputable def box504 : List (Fin 30) := [2,6,9,14,18,23,28]
private noncomputable def box505 : List (Fin 30) := [2,9,13,14,18,21,27]
private noncomputable def box506 : List (Fin 30) := [4,8,10,14,18,20,25]
private noncomputable def box507 : List (Fin 30) := [4,8,9,13,18,22,25]
private noncomputable def box508 : List (Fin 30) := [3,7,10,12,17,22,27]
private noncomputable def box509 : List (Fin 30) := [1,7,11,17,20,24,27]
private noncomputable def box510 : List (Fin 30) := [1,4,13,18,22,24,27]
private noncomputable def box511 : List (Fin 30) := [2,7,11,13,18,24,27]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(360,box487),(10020,box12),(9930,box11),(480,box488),(1740,box489),(7350,box490),(90,box491),(4830,box492),(5070,box493),(5940,box494),(840,box495),(360,box496),(2520,box497),(1470,box498),(120,box499),(2460,box500),(3570,box501),(3120,box502),(3630,box503),(6810,box504),(1110,box505),(2400,box506),(1470,box507),(4830,box508),(630,box509),(870,box510),(3480,box511)] [] 19950
private theorem checked69 : leaf69.checkCount tally 6 475020 mask67 pos67 neg0 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq67 checked69
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg0 := SignCertificate.splitExcludes box464 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg0 := SignCertificate.splitExcludes box441 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg0 := SignCertificate.splitExcludes box421 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg0 := SignCertificate.splitExcludes box414 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg0 := SignCertificate.splitExcludes box397 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg0 := SignCertificate.splitExcludes box383 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg0 := SignCertificate.splitExcludes box373 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg0 := SignCertificate.splitExcludes box362 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg0 := SignCertificate.splitExcludes box348 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos47 neg0 := SignCertificate.splitExcludes box338 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg0 := SignCertificate.splitExcludes box331 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg0 := SignCertificate.splitExcludes box311 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg0 := SignCertificate.splitExcludes box303 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg0 := SignCertificate.splitExcludes box290 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg0 := SignCertificate.splitExcludes box273 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg0 := SignCertificate.splitExcludes box257 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg0 := SignCertificate.splitExcludes box245 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg0 := SignCertificate.splitExcludes box235 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box226 (by decide) ok33 ok32
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box31 (by decide) ok31 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box13 (by decide) ok3 ok2
private noncomputable def box512 : List (Fin 30) := [1,6,8,14,18,22,24]
private noncomputable def pos70 := box512 :: pos0
private noncomputable def neg70 := box512 :: seedNeg
private noncomputable def mask70 := fullMask 1 box512 ||| mask0
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box512 ||| a) eq0
private noncomputable def box513 : List (Fin 30) := [4,7,12,13,17,24,27]
private noncomputable def box514 : List (Fin 30) := [4,5,13,17,21,22,27]
private noncomputable def box515 : List (Fin 30) := [4,9,11,13,17,21,28]
private noncomputable def box516 : List (Fin 30) := [2,5,11,16,21,25,28]
private noncomputable def box517 : List (Fin 30) := [4,5,11,12,20,26,28]
private noncomputable def box518 : List (Fin 30) := [5,9,12,13,17,21,27]
private noncomputable def box519 : List (Fin 30) := [4,7,11,13,17,22,28]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(210,box11),(30,box513),(360,box512),(30,box514),(60,box515),(60,box516),(60,box517),(60,box518),(30,box519)] [] 210
private theorem checked71 : leaf71.checkCount tally 6 475020 mask0 pos0 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos0 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq0 checked71
private noncomputable def box520 : List (Fin 30) := [2,5,9,13,16,20,23]
private noncomputable def pos72 := box520 :: pos70
private noncomputable def neg72 := box520 :: seedNeg
private noncomputable def mask72 := fullMask 1 box520 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box520 ||| a) eq70
private noncomputable def box521 : List (Fin 30) := [1,7,11,17,22,26,28]
private noncomputable def box522 : List (Fin 30) := [4,7,8,13,25,26,27]
private noncomputable def box523 : List (Fin 30) := [6,7,8,12,19,25,28]
private noncomputable def box524 : List (Fin 30) := [1,8,12,21,23,26,27]
private noncomputable def box525 : List (Fin 30) := [6,7,8,17,18,26,27]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(180,box521),(210,box11),(390,box520),(30,box522),(30,box523),(30,box524),(30,box525)] [] 210
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box526 : List (Fin 30) := [0,4,8,17,20,26,28]
private noncomputable def pos74 := box526 :: pos72
private noncomputable def neg74 := box526 :: seedNeg
private noncomputable def mask74 := fullMask 1 box526 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box526 ||| a) eq72
private noncomputable def box527 : List (Fin 30) := [4,7,9,12,13,18,22]
private noncomputable def pos75 := box527 :: pos72
private noncomputable def neg75 := box527 :: neg74
private noncomputable def mask75 := fullMask 1 box527 ||| mask72
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box527 ||| a) eq72
private noncomputable def box528 : List (Fin 30) := [2,9,12,15,19,24,27]
private noncomputable def box529 : List (Fin 30) := [2,6,13,19,21,23,27]
private noncomputable def box530 : List (Fin 30) := [2,6,11,17,23,24,27]
private noncomputable def box531 : List (Fin 30) := [2,6,11,16,21,26,27]
private noncomputable def box532 : List (Fin 30) := [1,6,15,21,22,24,28]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(60,box528),(210,box11),(270,box527),(30,box529),(60,box530),(150,box526),(60,box531),(60,box532)] [] 210
private theorem checked76 : leaf76.checkCount tally 6 475020 mask72 pos72 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos72 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq72 checked76
private noncomputable def box533 : List (Fin 30) := [1,2,9,14,20,23,26]
private noncomputable def pos77 := box533 :: pos75
private noncomputable def neg77 := box533 :: neg74
private noncomputable def mask77 := fullMask 1 box533 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box533 ||| a) eq75
private noncomputable def box534 : List (Fin 30) := [6,8,12,14,16,21,27]
private noncomputable def box535 : List (Fin 30) := [4,7,11,13,17,24,27]
private noncomputable def box536 : List (Fin 30) := [4,7,10,15,17,21,28]
private noncomputable def box537 : List (Fin 30) := [4,7,10,14,16,23,28]
private noncomputable def box538 : List (Fin 30) := [4,7,11,15,17,22,27]
private noncomputable def box539 : List (Fin 30) := [4,6,8,13,18,24,29]
private noncomputable def box540 : List (Fin 30) := [6,8,12,16,20,22,24]
private noncomputable def box541 : List (Fin 30) := [5,8,11,16,18,22,25]
private noncomputable def box542 : List (Fin 30) := [4,8,13,16,18,22,25]
private noncomputable def box543 : List (Fin 30) := [3,7,12,16,19,21,27]
private noncomputable def box544 : List (Fin 30) := [4,6,11,13,19,22,28]
private noncomputable def box545 : List (Fin 30) := [5,8,11,13,18,21,27]
private noncomputable def box546 : List (Fin 30) := [5,6,12,16,18,21,27]
private noncomputable def box547 : List (Fin 30) := [5,7,12,13,19,21,27]
private noncomputable def box548 : List (Fin 30) := [6,7,12,15,18,19,28]
private noncomputable def box549 : List (Fin 30) := [5,6,11,12,17,24,28]
private noncomputable def box550 : List (Fin 30) := [5,7,10,13,17,22,28]
private noncomputable def box551 : List (Fin 30) := [3,7,12,13,18,22,28]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(5280,box11),(30,box534),(6510,box533),(2130,box535),(360,box536),(600,box537),(90,box538),(1560,box526),(1230,box539),(1860,box540),(1470,box541),(90,box542),(360,box543),(450,box544),(270,box545),(2280,box546),(120,box547),(300,box548),(690,box549),(1680,box550),(870,box551)] [(330,box2)] 6510
private theorem checked78 : leaf78.checkCount tally 6 475020 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box552 : List (Fin 30) := [1,7,11,13,14,22,25]
private noncomputable def pos79 := box552 :: pos77
private noncomputable def neg79 := box552 :: neg74
private noncomputable def mask79 := fullMask 1 box552 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box552 ||| a) eq77
private noncomputable def box553 : List (Fin 30) := [5,8,15,17,19,21,24]
private noncomputable def box554 : List (Fin 30) := [2,7,12,18,19,23,27]
private noncomputable def box555 : List (Fin 30) := [2,6,9,15,21,23,29]
private noncomputable def box556 : List (Fin 30) := [4,6,12,15,20,21,27]
private noncomputable def box557 : List (Fin 30) := [3,5,10,16,21,24,27]
private noncomputable def box558 : List (Fin 30) := [5,9,12,15,19,23,24]
private noncomputable def box559 : List (Fin 30) := [5,6,9,15,18,24,27]
private noncomputable def box560 : List (Fin 30) := [2,6,12,15,22,24,27]
private noncomputable def box561 : List (Fin 30) := [2,6,13,18,20,23,27]
private noncomputable def box562 : List (Fin 30) := [2,5,13,18,21,24,27]
private noncomputable def box563 : List (Fin 30) := [3,6,12,16,18,21,28]
private noncomputable def box564 : List (Fin 30) := [5,10,12,16,20,21,24]
private noncomputable def box565 : List (Fin 30) := [2,6,12,14,19,24,28]
private noncomputable def box566 : List (Fin 30) := [6,9,13,15,19,21,24]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(3630,box11),(510,box553),(150,box554),(990,box555),(5790,box552),(1410,box556),(3960,box526),(420,box557),(120,box558),(2220,box559),(540,box560),(1650,box561),(30,box562),(570,box563),(570,box564),(90,box565),(120,box566)] [(2970,box2)] 4620
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box567 : List (Fin 30) := [2,7,11,14,16,18,23]
private noncomputable def pos81 := box567 :: pos79
private noncomputable def neg81 := box567 :: neg74
private noncomputable def mask81 := fullMask 1 box567 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box567 ||| a) eq79
private noncomputable def box568 : List (Fin 30) := [5,6,9,15,20,25,26]
private noncomputable def box569 : List (Fin 30) := [6,10,11,12,18,21,27]
private noncomputable def box570 : List (Fin 30) := [3,10,12,13,20,23,26]
private noncomputable def box571 : List (Fin 30) := [4,5,10,13,23,25,27]
private noncomputable def box572 : List (Fin 30) := [1,5,12,19,21,24,29]
private noncomputable def box573 : List (Fin 30) := [4,5,8,18,23,24,27]
private noncomputable def box574 : List (Fin 30) := [4,6,9,13,22,24,27]
private noncomputable def box575 : List (Fin 30) := [5,6,12,13,20,22,27]
private noncomputable def box576 : List (Fin 30) := [5,8,10,13,19,21,27]
private noncomputable def box577 : List (Fin 30) := [5,8,12,13,18,22,26]
private noncomputable def box578 : List (Fin 30) := [6,9,11,13,20,22,25]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(330,box261),(3540,box11),(30,box568),(570,box569),(4410,box567),(30,box570),(30,box571),(450,box572),(120,box573),(2490,box574),(3660,box526),(510,box575),(270,box576),(270,box577),(390,box578)] [] 3990
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box579 : List (Fin 30) := [1,5,12,16,17,20,24]
private noncomputable def pos83 := box579 :: pos81
private noncomputable def neg83 := box579 :: neg74
private noncomputable def mask83 : Nat := unionDigits% 30 1 1 seedMask [0,4,7,15,21,23,29] [1,6,8,14,18,22,24] [2,5,9,13,16,20,23] [4,7,9,12,13,18,22] [1,2,9,14,20,23,26] [1,7,11,13,14,22,25] [2,7,11,14,16,18,23] [1,5,12,16,17,20,24]
private theorem cached83 : fullMask 1 box579 ||| mask81 = mask83 := by decide +kernel
private theorem eq83 : fullUnion 1 pos83 = mask83 := (congrArg (fun a => fullMask 1 box579 ||| a) eq81).trans cached83
private noncomputable def box580 : List (Fin 30) := [4,8,9,14,16,23,28]
private noncomputable def box581 : List (Fin 30) := [4,8,9,14,18,23,27]
private noncomputable def box582 : List (Fin 30) := [2,6,9,11,23,25,29]
private noncomputable def box583 : List (Fin 30) := [2,6,9,14,19,27,28]
private noncomputable def box584 : List (Fin 30) := [2,10,11,14,22,23,27]
private noncomputable def box585 : List (Fin 30) := [2,7,11,13,23,26,27]
private noncomputable def box586 : List (Fin 30) := [6,7,11,13,14,27,28]
private noncomputable def box587 : List (Fin 30) := [2,6,8,14,21,27,28]
private noncomputable def box588 : List (Fin 30) := [2,8,11,13,21,23,28]
private noncomputable def box589 : List (Fin 30) := [6,9,11,13,15,23,27]
private noncomputable def box590 : List (Fin 30) := [6,7,9,13,20,22,27]
private noncomputable def box591 : List (Fin 30) := [2,7,9,13,21,25,28]
private noncomputable def box592 : List (Fin 30) := [3,9,11,13,20,22,27]
private noncomputable def box593 : List (Fin 30) := [6,8,10,14,16,22,27]
private noncomputable def box594 : List (Fin 30) := [4,6,11,14,21,23,26]
private noncomputable def box595 : List (Fin 30) := [3,6,9,14,21,25,27]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(2460,box11),(90,box580),(660,box581),(1110,box526),(3270,box579),(60,box582),(60,box583),(180,box584),(600,box585),(390,box586),(240,box587),(210,box588),(60,box589),(1110,box590),(420,box591),(30,box592),(210,box593),(660,box594),(30,box595)] [(1050,box2)] 2520
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box596 : List (Fin 30) := [0,4,9,12,19,25,29]
private noncomputable def pos85 := box596 :: pos83
private noncomputable def neg85 := box596 :: neg74
private noncomputable def mask85 := fullMask 1 box596 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box596 ||| a) eq83
private noncomputable def box597 : List (Fin 30) := [2,7,10,13,15,22,24]
private noncomputable def pos86 := box597 :: pos83
private noncomputable def neg86 := box597 :: neg85
private noncomputable def mask86 := fullMask 1 box597 ||| mask83
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box597 ||| a) eq83
private noncomputable def box598 : List (Fin 30) := [1,6,13,18,21,23,29]
private noncomputable def box599 : List (Fin 30) := [5,6,11,16,18,21,27]
private noncomputable def box600 : List (Fin 30) := [3,6,12,14,19,23,27]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(60,box598),(60,box11),(270,box597),(120,box599),(90,box596),(210,box526),(90,box600)] [] 210
private theorem checked87 : leaf87.checkCount tally 6 475020 mask83 pos83 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos83 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq83 checked87
private noncomputable def box601 : List (Fin 30) := [1,3,6,9,16,22,29]
private noncomputable def pos88 := box601 :: pos86
private noncomputable def neg88 := box601 :: neg85
private noncomputable def mask88 := fullMask 1 box601 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box601 ||| a) eq86
private noncomputable def box602 : List (Fin 30) := [5,10,12,14,18,21,25]
private noncomputable def box603 : List (Fin 30) := [2,8,13,15,19,23,27]
private noncomputable def box604 : List (Fin 30) := [2,6,11,15,23,24,27]
private noncomputable def box605 : List (Fin 30) := [2,8,12,15,19,24,27]
private noncomputable def box606 : List (Fin 30) := [5,11,13,14,19,22,24]
private noncomputable def box607 : List (Fin 30) := [2,6,13,17,19,24,27]
private noncomputable def box608 : List (Fin 30) := [7,11,12,13,18,21,25]
private noncomputable def box609 : List (Fin 30) := [6,7,13,15,19,21,25]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(210,box601),(210,box526),(150,box602),(60,box603),(90,box604),(30,box605),(60,box606),(30,box607),(30,box608),(30,box609)] [] 210
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box610 : List (Fin 30) := [3,5,8,14,17,20,22]
private noncomputable def pos90 := box610 :: pos88
private noncomputable def neg90 := box610 :: neg85
private noncomputable def mask90 := fullMask 1 box610 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box610 ||| a) eq88
private noncomputable def box611 : List (Fin 30) := [1,10,13,16,21,25,27]
private noncomputable def box612 : List (Fin 30) := [2,7,11,16,18,23,28]
private noncomputable def box613 : List (Fin 30) := [2,9,13,15,18,23,27]
private noncomputable def box614 : List (Fin 30) := [1,7,11,13,24,27,28]
private noncomputable def box615 : List (Fin 30) := [1,6,10,15,24,26,28]
private noncomputable def box616 : List (Fin 30) := [2,6,11,18,23,24,26]
private noncomputable def box617 : List (Fin 30) := [2,6,12,15,21,24,27]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(540,box610),(420,box596),(210,box611),(210,box612),(30,box613),(60,box614),(150,box615),(60,box616),(120,box617)] [] 420
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box618 : List (Fin 30) := [2,5,9,11,14,21,27]
private noncomputable def pos92 := box618 :: pos90
private noncomputable def neg92 := box618 :: neg85
private noncomputable def mask92 := fullMask 1 box618 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box618 ||| a) eq90
private noncomputable def box619 : List (Fin 30) := [5,7,13,16,20,23,24]
private noncomputable def box620 : List (Fin 30) := [1,8,13,18,20,23,28]
private noncomputable def box621 : List (Fin 30) := [1,6,14,18,22,23,28]
private noncomputable def box622 : List (Fin 30) := [1,7,13,17,22,23,28]
private noncomputable def box623 : List (Fin 30) := [6,8,12,17,18,22,24]
private noncomputable def box624 : List (Fin 30) := [7,8,12,16,18,22,24]
private noncomputable def box625 : List (Fin 30) := [4,6,12,16,17,24,26]
private noncomputable def box626 : List (Fin 30) := [3,6,13,16,20,22,26]
private noncomputable def box627 : List (Fin 30) := [3,7,13,15,18,23,26]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(150,box11),(210,box618),(60,box619),(30,box620),(30,box621),(60,box622),(90,box526),(30,box623),(60,box624),(60,box625),(60,box596),(30,box626),(30,box627)] [] 210
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box628 : List (Fin 30) := [3,5,9,12,14,19,25]
private noncomputable def pos94 := box628 :: pos92
private noncomputable def neg94 := box628 :: neg85
private noncomputable def mask94 := fullMask 1 box628 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box628 ||| a) eq92
private noncomputable def box629 : List (Fin 30) := [1,6,11,16,22,23,29]
private noncomputable def box630 : List (Fin 30) := [2,7,12,17,18,24,27]
private noncomputable def box631 : List (Fin 30) := [1,7,11,16,21,24,28]
private noncomputable def box632 : List (Fin 30) := [2,8,11,16,18,24,27]
private noncomputable def box633 : List (Fin 30) := [2,7,11,15,21,23,27]
private noncomputable def box634 : List (Fin 30) := [2,10,13,16,18,22,27]
private noncomputable def box635 : List (Fin 30) := [6,10,11,15,18,21,24]
private noncomputable def box636 : List (Fin 30) := [6,8,13,15,17,23,24]
private noncomputable def box637 : List (Fin 30) := [2,7,10,13,18,23,29]
private noncomputable def box638 : List (Fin 30) := [5,7,13,16,19,22,24]
private noncomputable def box639 : List (Fin 30) := [1,6,15,18,22,24,27]
private noncomputable def box640 : List (Fin 30) := [1,6,10,15,21,24,29]
private noncomputable def box641 : List (Fin 30) := [1,7,11,15,21,23,29]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(120,box629),(420,box628),(30,box630),(60,box631),(360,box526),(30,box632),(120,box633),(150,box634),(30,box635),(30,box636),(90,box637),(60,box638),(90,box639),(90,box640),(60,box596),(60,box641)] [] 420
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box642 : List (Fin 30) := [5,7,9,12,14,18,24]
private noncomputable def pos96 := box642 :: pos94
private noncomputable def neg96 := box642 :: neg85
private noncomputable def mask96 := fullMask 1 box642 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box642 ||| a) eq94
private noncomputable def box643 : List (Fin 30) := [1,6,13,17,22,23,28]
private noncomputable def box644 : List (Fin 30) := [2,4,13,18,20,23,28]
private noncomputable def box645 : List (Fin 30) := [2,6,13,17,21,22,27]
private noncomputable def box646 : List (Fin 30) := [2,8,11,16,21,23,26]
private noncomputable def box647 : List (Fin 30) := [2,6,12,15,20,22,28]
private noncomputable def box648 : List (Fin 30) := [1,4,11,16,22,27,28]
private noncomputable def box649 : List (Fin 30) := [4,6,10,15,19,23,26]
private noncomputable def box650 : List (Fin 30) := [1,6,13,16,23,26,27]
private noncomputable def box651 : List (Fin 30) := [4,6,8,15,21,23,27]
private noncomputable def box652 : List (Fin 30) := [4,6,11,13,18,23,27]
private noncomputable def box653 : List (Fin 30) := [1,11,13,19,21,22,27]
private noncomputable def box654 : List (Fin 30) := [1,10,14,16,21,23,27]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(3330,box11),(3360,box642),(570,box643),(60,box644),(1650,box526),(1380,box645),(1530,box646),(390,box647),(30,box626),(690,box648),(90,box649),(60,box650),(180,box651),(660,box652),(30,box596),(180,box653),(210,box654)] [] 3360
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box655 : List (Fin 30) := [1,4,8,13,18,23,28]
private noncomputable def pos98 := box655 :: pos96
private noncomputable def neg98 := box655 :: neg85
private noncomputable def mask98 := fullMask 1 box655 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box655 ||| a) eq96
private noncomputable def box656 : List (Fin 30) := [2,6,12,16,21,24,26]
private noncomputable def box657 : List (Fin 30) := [2,6,12,17,20,24,26]
private noncomputable def box658 : List (Fin 30) := [5,9,12,14,17,21,25]
private noncomputable def box659 : List (Fin 30) := [2,7,11,16,21,22,27]
private noncomputable def box660 : List (Fin 30) := [7,9,11,16,17,22,24]
private noncomputable def box661 : List (Fin 30) := [5,6,9,17,20,22,26]
private noncomputable def box662 : List (Fin 30) := [5,6,9,14,20,22,27]
private noncomputable def box663 : List (Fin 30) := [6,9,11,14,16,21,26]
private noncomputable def box664 : List (Fin 30) := [5,9,14,15,17,22,24]
private noncomputable def box665 : List (Fin 30) := [5,11,12,15,17,22,24]
private noncomputable def box666 : List (Fin 30) := [2,6,10,16,20,24,27]
private noncomputable def box667 : List (Fin 30) := [5,7,11,14,17,21,27]
private noncomputable def box668 : List (Fin 30) := [3,7,9,15,20,24,26]
private noncomputable def box669 : List (Fin 30) := [3,7,12,14,20,22,26]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(300,box11),(420,box655),(30,box656),(120,box657),(30,box658),(150,box659),(30,box660),(30,box661),(30,box662),(90,box663),(120,box596),(60,box664),(30,box665),(120,box666),(120,box667),(30,box668),(90,box669)] [] 420
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box670 : List (Fin 30) := [1,4,5,12,17,26,28]
private noncomputable def pos100 := box670 :: pos98
private noncomputable def neg100 := box670 :: neg85
private noncomputable def mask100 : Nat := unionDigits% 30 1 1 mask83 [2,7,10,13,15,22,24] [1,3,6,9,16,22,29] [3,5,8,14,17,20,22] [2,5,9,11,14,21,27] [3,5,9,12,14,19,25] [5,7,9,12,14,18,24] [1,4,8,13,18,23,28] [1,4,5,12,17,26,28]
private theorem cached100 : fullMask 1 box670 ||| mask98 = mask100 := by decide +kernel
private theorem eq100 : fullUnion 1 pos100 = mask100 := (congrArg (fun a => fullMask 1 box670 ||| a) eq98).trans cached100
private noncomputable def box671 : List (Fin 30) := [7,11,12,13,20,22,23]
private noncomputable def box672 : List (Fin 30) := [5,8,11,15,19,21,24]
private noncomputable def box673 : List (Fin 30) := [2,8,11,15,18,23,27]
private noncomputable def box674 : List (Fin 30) := [2,7,11,14,19,24,27]
private noncomputable def box675 : List (Fin 30) := [2,7,13,14,21,22,27]
private noncomputable def box676 : List (Fin 30) := [2,6,12,14,21,23,27]
private noncomputable def box677 : List (Fin 30) := [2,7,9,16,21,23,27]
private noncomputable def box678 : List (Fin 30) := [3,8,13,16,20,22,24]
private noncomputable def box679 : List (Fin 30) := [7,11,14,16,19,20,22]
private noncomputable def box680 : List (Fin 30) := [6,8,11,16,17,22,24]
private noncomputable def box681 : List (Fin 30) := [7,9,10,16,20,22,23]
private noncomputable def box682 : List (Fin 30) := [5,9,11,14,18,22,24]
private noncomputable def box683 : List (Fin 30) := [8,9,11,14,19,22,23]
private noncomputable def box684 : List (Fin 30) := [7,11,13,14,19,20,23]
private noncomputable def box685 : List (Fin 30) := [2,7,11,19,20,22,26]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(3990,box670),(660,box596),(3330,box11),(30,box671),(180,box672),(1020,box673),(180,box674),(450,box675),(180,box676),(1590,box677),(660,box678),(1590,box396),(120,box679),(420,box680),(660,box681),(960,box682),(120,box683),(390,box684),(570,box685)] [] 3990
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box686 : List (Fin 30) := [1,10,13,15,18,21,24]
private noncomputable def pos102 := box686 :: pos100
private noncomputable def neg102 := box686 :: neg85
private noncomputable def mask102 := fullMask 1 box686 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box686 ||| a) eq100
private noncomputable def box687 : List (Fin 30) := [5,6,8,14,17,25,27]
private noncomputable def box688 : List (Fin 30) := [3,6,10,14,17,22,28]
private noncomputable def box689 : List (Fin 30) := [3,7,12,14,17,23,26]
private noncomputable def box690 : List (Fin 30) := [3,7,11,14,17,22,27]
private noncomputable def box691 : List (Fin 30) := [2,5,13,16,19,23,27]
private noncomputable def box692 : List (Fin 30) := [2,6,11,16,20,22,27]
private noncomputable def box693 : List (Fin 30) := [2,6,11,13,19,23,28]
private noncomputable def box694 : List (Fin 30) := [3,6,8,11,16,25,29]
private noncomputable def box695 : List (Fin 30) := [3,6,8,14,21,23,27]
private noncomputable def box696 : List (Fin 30) := [4,7,9,15,17,23,26]
private noncomputable def box697 : List (Fin 30) := [5,7,9,13,18,23,26]
private noncomputable def box698 : List (Fin 30) := [2,5,7,16,21,25,28]
private noncomputable def box699 : List (Fin 30) := [6,7,11,14,16,20,27]
private noncomputable def box700 : List (Fin 30) := [3,6,7,15,20,23,28]
private noncomputable def box701 : List (Fin 30) := [3,6,10,14,19,24,26]
private noncomputable def box702 : List (Fin 30) := [5,6,11,14,16,24,26]
private noncomputable def box703 : List (Fin 30) := [2,7,9,13,20,26,27]
private noncomputable def box704 : List (Fin 30) := [2,5,7,14,18,26,29]
private noncomputable def box705 : List (Fin 30) := [3,6,8,14,16,26,28]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(90,box687),(4140,box596),(2490,box526),(270,box688),(930,box689),(960,box690),(840,box691),(2250,box692),(120,box693),(4440,box686),(660,box694),(1290,box695),(90,box696),(360,box697),(1350,box698),(570,box699),(300,box700),(120,box701),(270,box702),(240,box703),(30,box704),(300,box705)] [(1410,box2)] 4830
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box706 : List (Fin 30) := [3,5,6,13,20,24,26]
private noncomputable def pos104 := box706 :: pos102
private noncomputable def neg104 := box706 :: neg85
private noncomputable def mask104 := fullMask 1 box706 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box706 ||| a) eq102
private noncomputable def box707 : List (Fin 30) := [6,8,10,15,17,21,24]
private noncomputable def box708 : List (Fin 30) := [5,7,10,16,18,22,24]
private noncomputable def box709 : List (Fin 30) := [2,7,13,14,17,21,28]
private noncomputable def box710 : List (Fin 30) := [2,8,11,13,17,22,28]
private noncomputable def box711 : List (Fin 30) := [2,9,13,14,16,21,28]
private noncomputable def box712 : List (Fin 30) := [2,8,11,16,17,22,27]
private noncomputable def box713 : List (Fin 30) := [2,10,12,15,17,21,27]
private noncomputable def box714 : List (Fin 30) := [3,6,10,14,16,21,28]
private noncomputable def box715 : List (Fin 30) := [1,8,11,16,18,24,28]
private noncomputable def box716 : List (Fin 30) := [1,7,10,18,22,23,27]
private noncomputable def box717 : List (Fin 30) := [1,8,12,17,18,23,28]
private noncomputable def box718 : List (Fin 30) := [5,8,11,16,18,21,23]
private noncomputable def box719 : List (Fin 30) := [4,7,10,15,17,20,26]
private noncomputable def box720 : List (Fin 30) := [3,9,12,14,16,21,26]
private noncomputable def box721 : List (Fin 30) := [1,7,14,17,21,22,27]
private noncomputable def box722 : List (Fin 30) := [1,7,12,16,19,23,28]
private noncomputable def box723 : List (Fin 30) := [1,6,11,15,22,23,28]
private noncomputable def box724 : List (Fin 30) := [2,7,11,15,18,22,27]
private noncomputable def box725 : List (Fin 30) := [2,7,10,15,16,23,28]
private noncomputable def box726 : List (Fin 30) := [5,9,11,14,17,21,24]
private noncomputable def box727 : List (Fin 30) := [6,10,13,14,17,20,23]
private noncomputable def box728 : List (Fin 30) := [1,8,14,17,20,23,26]
private noncomputable def box729 : List (Fin 30) := [2,8,10,14,18,23,27]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(210,box707),(4110,box708),(64650,box596),(16410,box11),(2700,box709),(5970,box710),(14040,box711),(7200,box712),(6960,box713),(4200,box714),(58230,box706),(18360,box715),(960,box716),(5130,box717),(18570,box718),(16410,box719),(2220,box720),(32010,box721),(2100,box722),(18300,box723),(12510,box724),(10260,box725),(150,box726),(120,box727),(4200,box728),(21420,box729)] [] 81060
private theorem checked105 : leaf105.checkCount tally 6 475020 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box730 : List (Fin 30) := [1,8,13,17,20,23,25]
private noncomputable def box731 : List (Fin 30) := [1,8,13,14,20,21,28]
private noncomputable def box732 : List (Fin 30) := [2,8,9,14,20,21,27]
private noncomputable def box733 : List (Fin 30) := [0,6,10,15,23,26,28]
private noncomputable def box734 : List (Fin 30) := [5,6,10,16,17,22,24]
private noncomputable def box735 : List (Fin 30) := [4,6,12,14,18,21,24]
private noncomputable def box736 : List (Fin 30) := [1,3,6,15,22,26,29]
private noncomputable def box737 : List (Fin 30) := [2,5,11,15,18,23,27]
private noncomputable def box738 : List (Fin 30) := [2,5,11,13,19,24,27]
private noncomputable def box739 : List (Fin 30) := [3,7,10,13,15,20,28]
private noncomputable def box740 : List (Fin 30) := [3,7,10,15,17,20,26]
private noncomputable def box741 : List (Fin 30) := [1,7,11,17,19,22,27]
private noncomputable def box742 : List (Fin 30) := [3,7,8,11,16,23,28]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(60,box730),(60,box731),(60,box732),(60,box733),(30,box734),(90,box735),(60,box736),(120,box737),(30,box738),(150,box596),(30,box739),(90,box740),(30,box741),(30,box742)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask104 pos104 neg85 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq104 checked106
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 neg85 := SignCertificate.splitExcludes box706 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 neg85 := SignCertificate.splitExcludes box686 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 neg85 := SignCertificate.splitExcludes box670 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg85 := SignCertificate.splitExcludes box655 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg85 := SignCertificate.splitExcludes box642 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg85 := SignCertificate.splitExcludes box628 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg85 := SignCertificate.splitExcludes box618 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg85 := SignCertificate.splitExcludes box610 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg85 := SignCertificate.splitExcludes box601 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.splitExcludes box597 (by decide) ok88 ok87
private noncomputable def box743 : List (Fin 30) := [2,5,7,11,16,22,27]
private noncomputable def pos107 := box743 :: pos85
private noncomputable def neg107 := box743 :: neg74
private noncomputable def mask107 := fullMask 1 box743 ||| mask85
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box743 ||| a) eq85
private noncomputable def box744 : List (Fin 30) := [4,8,12,14,18,21,26]
private noncomputable def box745 : List (Fin 30) := [1,8,12,19,21,23,28]
private noncomputable def box746 : List (Fin 30) := [1,10,12,18,20,23,28]
private noncomputable def box747 : List (Fin 30) := [6,9,12,14,18,23,24]
private noncomputable def box748 : List (Fin 30) := [6,10,12,14,19,21,24]
private noncomputable def box749 : List (Fin 30) := [4,9,13,17,20,21,24]
private noncomputable def box750 : List (Fin 30) := [6,9,11,13,17,21,26]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(210,box11),(210,box743),(30,box744),(30,box745),(30,box746),(150,box526),(150,box747),(30,box748),(30,box749),(30,box750)] [] 210
private theorem checked108 : leaf108.checkCount tally 6 475020 mask85 pos85 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos85 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq85 checked108
private noncomputable def box751 : List (Fin 30) := [1,6,9,11,14,20,28]
private noncomputable def pos109 := box751 :: pos107
private noncomputable def neg109 := box751 :: neg74
private noncomputable def mask109 := fullMask 1 box751 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box751 ||| a) eq107
private noncomputable def box752 : List (Fin 30) := [2,6,12,17,21,24,26]
private noncomputable def box753 : List (Fin 30) := [3,5,12,13,22,24,27]
private noncomputable def box754 : List (Fin 30) := [4,5,8,16,21,24,27]
private noncomputable def box755 : List (Fin 30) := [2,4,16,18,21,24,27]
private noncomputable def box756 : List (Fin 30) := [2,8,13,16,18,23,27]
private noncomputable def box757 : List (Fin 30) := [3,7,13,17,18,24,25]
private noncomputable def box758 : List (Fin 30) := [4,5,13,18,21,23,25]
private noncomputable def box759 : List (Fin 30) := [4,6,12,16,18,22,26]
private noncomputable def box760 : List (Fin 30) := [4,7,13,15,22,23,24]
private noncomputable def box761 : List (Fin 30) := [2,7,13,16,22,23,26]
private noncomputable def box762 : List (Fin 30) := [2,7,12,17,21,22,27]
private noncomputable def box763 : List (Fin 30) := [5,7,12,17,19,22,24]
private noncomputable def box764 : List (Fin 30) := [4,5,10,17,21,23,26]
private noncomputable def box765 : List (Fin 30) := [5,7,11,15,18,22,25]
private noncomputable def box766 : List (Fin 30) := [4,8,11,15,18,22,25]
private noncomputable def box767 : List (Fin 30) := [4,5,12,14,18,24,27]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(330,box752),(1260,box11),(1680,box751),(300,box753),(300,box754),(60,box755),(810,box756),(120,box757),(30,box758),(150,box759),(60,box760),(360,box761),(120,box762),(420,box763),(420,box764),(420,box526),(120,box765),(150,box766),(90,box767)] [] 1680
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box768 : List (Fin 30) := [1,2,7,11,19,24,29]
private noncomputable def pos111 := box768 :: pos109
private noncomputable def neg111 := box768 :: neg74
private noncomputable def mask111 := fullMask 1 box768 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box768 ||| a) eq109
private noncomputable def box769 : List (Fin 30) := [5,6,11,14,16,23,27]
private noncomputable def box770 : List (Fin 30) := [5,9,13,15,16,21,25]
private noncomputable def box771 : List (Fin 30) := [5,10,12,13,16,21,26]
private noncomputable def box772 : List (Fin 30) := [3,9,10,15,17,22,27]
private noncomputable def box773 : List (Fin 30) := [3,6,10,15,18,23,27]
private noncomputable def box774 : List (Fin 30) := [6,10,12,15,18,22,23]
private noncomputable def box775 : List (Fin 30) := [5,10,11,14,18,20,25]
private noncomputable def box776 : List (Fin 30) := [3,9,12,14,20,22,25]
private noncomputable def box777 : List (Fin 30) := [3,9,13,16,18,21,25]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(210,box768),(90,box769),(210,box526),(60,box770),(30,box771),(30,box772),(60,box773),(60,box774),(30,box775),(90,box776),(30,box777)] [] 210
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box778 : List (Fin 30) := [4,5,7,9,14,20,27]
private noncomputable def pos113 := box778 :: pos111
private noncomputable def neg113 := box778 :: neg74
private noncomputable def mask113 := fullMask 1 box778 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box778 ||| a) eq111
private noncomputable def box779 : List (Fin 30) := [2,8,13,17,18,23,26]
private noncomputable def box780 : List (Fin 30) := [2,8,12,17,18,24,26]
private noncomputable def box781 : List (Fin 30) := [1,5,13,17,22,24,28]
private noncomputable def box782 : List (Fin 30) := [1,10,13,16,21,22,28]
private noncomputable def box783 : List (Fin 30) := [2,6,12,17,21,23,26]
private noncomputable def box784 : List (Fin 30) := [1,8,10,16,22,24,28]
private noncomputable def box785 : List (Fin 30) := [1,8,12,16,20,24,28]
private noncomputable def box786 : List (Fin 30) := [2,10,12,16,18,23,26]
private noncomputable def box787 : List (Fin 30) := [5,10,12,13,18,22,24]
private noncomputable def box788 : List (Fin 30) := [1,6,13,18,22,23,28]
private noncomputable def box789 : List (Fin 30) := [5,8,11,16,18,21,24]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(210,box11),(210,box778),(60,box779),(30,box780),(30,box781),(60,box782),(90,box783),(60,box784),(30,box785),(30,box786),(30,box787),(30,box788),(30,box789)] [] 210
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box790 : List (Fin 30) := [1,4,8,13,18,24,28]
private noncomputable def pos115 := box790 :: pos113
private noncomputable def neg115 := box790 :: neg74
private noncomputable def mask115 := fullMask 1 box790 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box790 ||| a) eq113
private noncomputable def box791 : List (Fin 30) := [5,7,11,14,16,22,26]
private noncomputable def box792 : List (Fin 30) := [6,7,11,12,20,21,26]
private noncomputable def box793 : List (Fin 30) := [2,6,11,17,21,23,26]
private noncomputable def box794 : List (Fin 30) := [2,7,11,17,20,23,26]
private noncomputable def box795 : List (Fin 30) := [6,7,9,14,20,22,25]
private noncomputable def box796 : List (Fin 30) := [2,6,11,16,20,23,27]
private noncomputable def box797 : List (Fin 30) := [5,9,12,14,20,22,23]
private noncomputable def box798 : List (Fin 30) := [6,7,10,12,17,22,27]
private noncomputable def box799 : List (Fin 30) := [2,7,12,17,21,22,26]
private noncomputable def box800 : List (Fin 30) := [5,8,9,14,17,21,27]
private noncomputable def box801 : List (Fin 30) := [5,6,12,16,17,21,26]
private noncomputable def box802 : List (Fin 30) := [6,9,12,16,17,22,23]
private noncomputable def box803 : List (Fin 30) := [5,6,9,14,20,21,27]
private noncomputable def box804 : List (Fin 30) := [6,7,12,14,16,20,27]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(840,box11),(840,box790),(270,box791),(60,box792),(30,box793),(30,box794),(30,box795),(420,box796),(180,box797),(60,box798),(360,box799),(240,box800),(60,box801),(60,box802),(90,box803),(30,box804)] [] 840
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box805 : List (Fin 30) := [2,7,11,14,18,21,24]
private noncomputable def pos117 := box805 :: pos115
private noncomputable def neg117 := box805 :: neg74
private noncomputable def mask117 := fullMask 1 box805 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box805 ||| a) eq115
private noncomputable def box806 : List (Fin 30) := [1,6,10,13,23,27,28]
private noncomputable def box807 : List (Fin 30) := [3,8,9,12,17,23,28]
private noncomputable def box808 : List (Fin 30) := [4,8,9,12,16,22,28]
private noncomputable def box809 : List (Fin 30) := [5,8,9,13,17,22,26]
private noncomputable def box810 : List (Fin 30) := [5,6,12,13,18,20,27]
private noncomputable def box811 : List (Fin 30) := [5,6,9,13,20,22,26]
private noncomputable def box812 : List (Fin 30) := [5,6,11,13,20,22,25]
private noncomputable def box813 : List (Fin 30) := [1,8,13,16,22,23,27]
private noncomputable def box814 : List (Fin 30) := [5,6,8,16,17,23,27]
private noncomputable def box815 : List (Fin 30) := [3,6,12,16,17,21,27]
private noncomputable def box816 : List (Fin 30) := [4,6,10,14,16,23,27]
private noncomputable def box817 : List (Fin 30) := [4,6,9,15,17,22,27]
private noncomputable def box818 : List (Fin 30) := [4,6,9,13,16,23,28]
private noncomputable def box819 : List (Fin 30) := [4,6,10,13,16,24,27]
private noncomputable def box820 : List (Fin 30) := [5,6,9,13,16,25,27]
private noncomputable def box821 : List (Fin 30) := [5,7,11,12,16,22,27]
private noncomputable def box822 : List (Fin 30) := [5,9,11,12,15,23,26]
private noncomputable def box823 : List (Fin 30) := [1,5,12,16,22,23,29]
private noncomputable def box824 : List (Fin 30) := [4,6,9,12,19,23,27]
private noncomputable def box825 : List (Fin 30) := [2,5,12,15,22,23,27]
private noncomputable def box826 : List (Fin 30) := [3,5,11,13,21,23,27]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(5640,box806),(46740,box11),(1470,box807),(840,box808),(53070,box805),(3540,box809),(3900,box810),(9690,box811),(4050,box812),(12000,box813),(36120,box526),(6750,box814),(3960,box815),(690,box816),(1920,box817),(9690,box818),(690,box819),(2970,box820),(9150,box821),(4410,box822),(7020,box823),(3810,box824),(690,box825),(1590,box826)] [] 53760
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box827 : List (Fin 30) := [1,6,9,17,20,23,26]
private noncomputable def pos119 := box827 :: pos117
private noncomputable def neg119 := box827 :: neg74
private noncomputable def mask119 : Nat := unionDigits% 30 1 1 mask83 [0,4,9,12,19,25,29] [2,5,7,11,16,22,27] [1,6,9,11,14,20,28] [1,2,7,11,19,24,29] [4,5,7,9,14,20,27] [1,4,8,13,18,24,28] [2,7,11,14,18,21,24] [1,6,9,17,20,23,26]
private theorem cached119 : fullMask 1 box827 ||| mask117 = mask119 := by decide +kernel
private theorem eq119 : fullUnion 1 pos119 = mask119 := (congrArg (fun a => fullMask 1 box827 ||| a) eq117).trans cached119
private noncomputable def box828 : List (Fin 30) := [4,7,12,13,16,20,27]
private noncomputable def box829 : List (Fin 30) := [5,7,11,13,16,19,27]
private noncomputable def box830 : List (Fin 30) := [2,5,8,12,21,24,29]
private noncomputable def box831 : List (Fin 30) := [3,8,9,13,18,22,27]
private noncomputable def box832 : List (Fin 30) := [5,8,12,14,16,21,24]
private noncomputable def box833 : List (Fin 30) := [2,5,12,14,18,24,28]
private noncomputable def box834 : List (Fin 30) := [1,7,11,14,21,24,28]
private noncomputable def box835 : List (Fin 30) := [4,7,11,13,14,22,28]
private noncomputable def box836 : List (Fin 30) := [2,8,12,13,21,22,27]
private noncomputable def box837 : List (Fin 30) := [4,6,11,14,16,21,27]
private noncomputable def box838 : List (Fin 30) := [2,5,10,13,22,25,27]
private noncomputable def box839 : List (Fin 30) := [2,7,11,13,21,23,27]
private noncomputable def box840 : List (Fin 30) := [2,7,12,16,18,22,27]
private noncomputable def box841 : List (Fin 30) := [3,7,10,13,17,22,27]
private noncomputable def box842 : List (Fin 30) := [5,9,11,13,16,22,24]
private noncomputable def box843 : List (Fin 30) := [2,5,8,15,21,24,28]
private noncomputable def box844 : List (Fin 30) := [1,4,11,18,22,24,28]
private noncomputable def box845 : List (Fin 30) := [4,8,10,13,17,22,25]
private noncomputable def box846 : List (Fin 30) := [4,6,8,13,16,23,28]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(10350,box11),(2610,box526),(1350,box828),(1200,box829),(1200,box830),(10290,box827),(330,box831),(3000,box832),(3090,box833),(840,box834),(2520,box835),(360,box836),(2100,box837),(630,box838),(1260,box839),(3510,box840),(870,box841),(930,box842),(1500,box843),(420,box844),(1980,box845),(570,box846)] [(1410,box2)] 11550
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box847 : List (Fin 30) := [1,10,12,16,18,23,27]
private noncomputable def box848 : List (Fin 30) := [2,8,14,16,19,21,25]
private noncomputable def box849 : List (Fin 30) := [2,4,7,15,23,24,28]
private noncomputable def box850 : List (Fin 30) := [2,4,7,14,20,24,29]
private noncomputable def box851 : List (Fin 30) := [5,8,9,12,15,19,27]
private noncomputable def box852 : List (Fin 30) := [3,6,10,15,17,23,25]
private noncomputable def box853 : List (Fin 30) := [2,6,9,14,20,22,28]
private noncomputable def box854 : List (Fin 30) := [1,5,14,15,22,23,28]
private noncomputable def box855 : List (Fin 30) := [1,5,9,12,23,26,28]
private noncomputable def box856 : List (Fin 30) := [1,5,12,19,22,23,27]
private noncomputable def box857 : List (Fin 30) := [4,6,10,13,16,21,26]
private noncomputable def box858 : List (Fin 30) := [3,6,11,14,17,21,26]
private noncomputable def box859 : List (Fin 30) := [4,7,8,13,18,21,26]
private noncomputable def box860 : List (Fin 30) := [4,8,12,14,17,18,25]
private noncomputable def box861 : List (Fin 30) := [2,5,8,13,22,25,27]
private noncomputable def box862 : List (Fin 30) := [2,5,8,13,17,24,29]
private noncomputable def box863 : List (Fin 30) := [2,6,8,12,16,24,29]
private noncomputable def box864 : List (Fin 30) := [2,6,8,13,23,24,27]
private noncomputable def box865 : List (Fin 30) := [5,7,9,13,17,22,24]
private noncomputable def box866 : List (Fin 30) := [1,7,11,16,21,24,27]
private noncomputable def box867 : List (Fin 30) := [1,2,9,16,22,27,29]
private noncomputable def box868 : List (Fin 30) := [4,8,11,13,17,20,24]
private noncomputable def box869 : List (Fin 30) := [2,4,11,14,20,23,28]
private noncomputable def box870 : List (Fin 30) := [5,7,11,14,18,20,23]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(11310,box847),(1890,box848),(240,box849),(900,box850),(1890,box851),(1740,box852),(24450,box11),(14670,box853),(180,box854),(4170,box855),(5370,box856),(7020,box857),(7410,box858),(5850,box859),(5010,box860),(9150,box526),(510,box861),(6300,box862),(810,box863),(1950,box864),(11730,box865),(11430,box866),(1140,box867),(240,box868),(5190,box869),(3450,box870)] [] 33600
private theorem checked121 : leaf121.checkCount tally 6 475020 mask119 pos119 neg74 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq119 checked121
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg74 := SignCertificate.splitExcludes box827 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg74 := SignCertificate.splitExcludes box805 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg74 := SignCertificate.splitExcludes box790 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg74 := SignCertificate.splitExcludes box778 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg74 := SignCertificate.splitExcludes box768 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg74 := SignCertificate.splitExcludes box751 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos85 neg74 := SignCertificate.splitExcludes box743 (by decide) ok109 ok108
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg74 := SignCertificate.splitExcludes box596 (by decide) ok107 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg74 := SignCertificate.splitExcludes box579 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg74 := SignCertificate.splitExcludes box567 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg74 := SignCertificate.splitExcludes box552 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos75 neg74 := SignCertificate.splitExcludes box533 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.splitExcludes box527 (by decide) ok77 ok76
private noncomputable def box871 : List (Fin 30) := [4,6,8,9,13,20,22]
private noncomputable def pos122 := box871 :: pos74
private noncomputable def neg122 := box871 :: seedNeg
private noncomputable def mask122 := fullMask 1 box871 ||| mask74
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box871 ||| a) eq74
private noncomputable def box872 : List (Fin 30) := [2,7,12,16,23,24,26]
private noncomputable def box873 : List (Fin 30) := [1,11,16,17,21,24,27]
private noncomputable def box874 : List (Fin 30) := [2,5,12,18,23,24,27]
private noncomputable def box875 : List (Fin 30) := [2,5,13,17,21,25,27]
private noncomputable def box876 : List (Fin 30) := [1,7,13,17,21,25,28]
private noncomputable def box877 : List (Fin 30) := [1,7,14,17,22,24,28]
private noncomputable def box878 : List (Fin 30) := [2,7,12,16,18,23,28]
private noncomputable def box879 : List (Fin 30) := [2,9,14,17,18,25,26]
private noncomputable def box880 : List (Fin 30) := [2,12,14,16,18,24,26]
private noncomputable def box881 : List (Fin 30) := [1,5,12,18,23,27,28]
private noncomputable def box882 : List (Fin 30) := [1,5,15,17,24,26,28]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(840,box11),(1080,box871),(150,box872),(300,box873),(30,box874),(180,box875),(120,box876),(30,box877),(300,box878),(150,box879),(30,box880),(330,box881),(60,box882)] [] 840
private theorem checked123 : leaf123.checkCount tally 6 475020 mask74 pos74 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos74 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq74 checked123
private noncomputable def box883 : List (Fin 30) := [4,5,7,11,16,17,24]
private noncomputable def pos124 := box883 :: pos122
private noncomputable def neg124 := box883 :: seedNeg
private noncomputable def mask124 := fullMask 1 box883 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box883 ||| a) eq122
private noncomputable def box884 : List (Fin 30) := [2,8,12,17,20,22,27]
private noncomputable def box885 : List (Fin 30) := [1,9,12,19,21,23,28]
private noncomputable def box886 : List (Fin 30) := [2,6,9,14,21,26,28]
private noncomputable def box887 : List (Fin 30) := [2,6,11,14,22,23,28]
private noncomputable def box888 : List (Fin 30) := [2,9,11,14,21,23,27]
private noncomputable def box889 : List (Fin 30) := [1,8,13,18,22,25,27]
private noncomputable def box890 : List (Fin 30) := [2,7,13,14,21,22,28]
private noncomputable def box891 : List (Fin 30) := [1,9,14,18,20,26,27]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(30,box884),(210,box11),(270,box883),(90,box885),(30,box886),(60,box887),(60,box888),(90,box889),(30,box890),(30,box891)] [] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box892 : List (Fin 30) := [2,5,8,11,16,21,26]
private noncomputable def pos126 := box892 :: pos124
private noncomputable def neg126 := box892 :: seedNeg
private noncomputable def mask126 := fullMask 1 box892 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box892 ||| a) eq124
private noncomputable def box893 : List (Fin 30) := [1,11,12,18,20,23,28]
private noncomputable def box894 : List (Fin 30) := [1,9,12,17,20,24,28]
private noncomputable def box895 : List (Fin 30) := [6,7,12,16,20,23,24]
private noncomputable def box896 : List (Fin 30) := [1,7,14,20,23,24,27]
private noncomputable def box897 : List (Fin 30) := [1,7,12,17,22,24,28]
private noncomputable def box898 : List (Fin 30) := [7,12,13,14,18,21,24]
private noncomputable def box899 : List (Fin 30) := [4,7,10,14,19,20,28]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(210,box11),(390,box892),(60,box893),(30,box894),(30,box895),(30,box896),(90,box897),(30,box898),(30,box899)] [] 210
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box900 : List (Fin 30) := [2,5,11,13,14,18,24]
private noncomputable def pos128 := box900 :: pos126
private noncomputable def neg128 := box900 :: seedNeg
private noncomputable def mask128 : Nat := unionDigits% 30 1 1 seedMask [0,4,7,15,21,23,29] [1,6,8,14,18,22,24] [2,5,9,13,16,20,23] [0,4,8,17,20,26,28] [4,6,8,9,13,20,22] [4,5,7,11,16,17,24] [2,5,8,11,16,21,26] [2,5,11,13,14,18,24]
private theorem cached128 : fullMask 1 box900 ||| mask126 = mask128 := by decide +kernel
private theorem eq128 : fullUnion 1 pos128 = mask128 := (congrArg (fun a => fullMask 1 box900 ||| a) eq126).trans cached128
private noncomputable def box901 : List (Fin 30) := [1,7,9,18,23,26,28]
private noncomputable def box902 : List (Fin 30) := [4,7,8,17,20,23,27]
private noncomputable def box903 : List (Fin 30) := [1,8,12,17,22,23,28]
private noncomputable def box904 : List (Fin 30) := [4,8,9,16,21,22,26]
private noncomputable def box905 : List (Fin 30) := [1,6,9,21,22,27,28]
private noncomputable def box906 : List (Fin 30) := [5,8,9,12,20,23,27]
private noncomputable def box907 : List (Fin 30) := [1,7,11,17,20,26,28]
private noncomputable def box908 : List (Fin 30) := [5,7,9,16,20,22,26]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(30,box901),(210,box11),(300,box900),(90,box902),(60,box903),(30,box904),(90,box905),(30,box906),(30,box907),(30,box908)] [] 210
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box909 : List (Fin 30) := [1,4,8,13,16,21,28]
private noncomputable def pos130 := box909 :: pos128
private noncomputable def neg130 := box909 :: seedNeg
private noncomputable def mask130 := fullMask 1 box909 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box909 ||| a) eq128
private noncomputable def box910 : List (Fin 30) := [2,6,12,18,20,23,27]
private noncomputable def box911 : List (Fin 30) := [2,6,14,18,19,23,27]
private noncomputable def box912 : List (Fin 30) := [5,6,11,16,17,24,26]
private noncomputable def box913 : List (Fin 30) := [4,7,11,14,18,23,26]
private noncomputable def box914 : List (Fin 30) := [5,7,11,14,20,22,25]
private noncomputable def box915 : List (Fin 30) := [5,7,11,14,18,22,26]
private noncomputable def box916 : List (Fin 30) := [6,7,10,14,17,23,26]
private noncomputable def box917 : List (Fin 30) := [4,7,9,12,20,24,27]
private noncomputable def box918 : List (Fin 30) := [2,8,9,16,22,24,27]
private noncomputable def box919 : List (Fin 30) := [2,9,11,16,20,24,26]
private noncomputable def box920 : List (Fin 30) := [5,9,11,14,20,23,24]
private noncomputable def box921 : List (Fin 30) := [5,6,9,14,22,24,26]
private noncomputable def box922 : List (Fin 30) := [6,9,12,16,17,22,24]
private noncomputable def box923 : List (Fin 30) := [2,9,12,16,20,23,26]
private noncomputable def box924 : List (Fin 30) := [2,7,12,17,21,23,26]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(630,box11),(630,box909),(300,box910),(30,box911),(60,box912),(90,box913),(30,box914),(210,box915),(60,box916),(120,box917),(90,box918),(30,box919),(60,box920),(60,box921),(90,box144),(120,box922),(60,box923),(30,box924)] [] 630
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box925 : List (Fin 30) := [4,6,9,12,14,18,22]
private noncomputable def pos132 := box925 :: pos130
private noncomputable def neg132 := box925 :: seedNeg
private noncomputable def mask132 := fullMask 1 box925 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box925 ||| a) eq130
private noncomputable def box926 : List (Fin 30) := [2,7,11,16,21,24,26]
private noncomputable def box927 : List (Fin 30) := [1,5,12,17,22,26,28]
private noncomputable def box928 : List (Fin 30) := [1,5,14,17,21,26,28]
private noncomputable def box929 : List (Fin 30) := [2,7,8,17,20,25,28]
private noncomputable def box930 : List (Fin 30) := [1,8,15,18,20,24,27]
private noncomputable def box931 : List (Fin 30) := [4,5,8,20,21,24,27]
private noncomputable def box932 : List (Fin 30) := [1,8,11,17,21,24,28]
private noncomputable def box933 : List (Fin 30) := [1,5,11,20,21,27,28]
private noncomputable def box934 : List (Fin 30) := [2,7,10,16,21,23,27]
private noncomputable def box935 : List (Fin 30) := [2,8,11,17,20,23,26]
private noncomputable def box936 : List (Fin 30) := [1,7,13,16,23,26,27]
private noncomputable def box937 : List (Fin 30) := [1,7,12,17,22,26,27]
private noncomputable def box938 : List (Fin 30) := [2,5,8,16,22,27,28]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(150,box926),(1680,box11),(2070,box925),(270,box927),(90,box928),(360,box929),(60,box930),(90,box931),(450,box344),(660,box932),(30,box933),(210,box934),(240,box935),(510,box936),(60,box937),(270,box938)] [] 1680
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box939 : List (Fin 30) := [1,4,6,13,20,22,28]
private noncomputable def pos134 := box939 :: pos132
private noncomputable def neg134 := box939 :: seedNeg
private noncomputable def mask134 := fullMask 1 box939 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box939 ||| a) eq132
private noncomputable def box940 : List (Fin 30) := [2,7,9,16,21,24,27]
private noncomputable def box941 : List (Fin 30) := [7,11,12,16,18,21,23]
private noncomputable def box942 : List (Fin 30) := [5,8,10,12,17,23,27]
private noncomputable def box943 : List (Fin 30) := [5,8,9,14,18,23,26]
private noncomputable def box944 : List (Fin 30) := [4,8,11,16,17,21,26]
private noncomputable def box945 : List (Fin 30) := [5,8,11,14,17,21,26]
private noncomputable def box946 : List (Fin 30) := [2,9,12,14,22,23,26]
private noncomputable def box947 : List (Fin 30) := [8,9,12,14,17,22,24]
private noncomputable def box948 : List (Fin 30) := [2,7,11,16,18,24,27]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(60,box940),(210,box939),(210,box11),(30,box941),(30,box942),(60,box943),(30,box944),(90,box945),(30,box946),(30,box947),(120,box948)] [] 210
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box949 : List (Fin 30) := [1,6,9,11,14,23,27]
private noncomputable def pos136 := box949 :: pos134
private noncomputable def neg136 := box949 :: seedNeg
private noncomputable def mask136 := fullMask 1 box949 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box949 ||| a) eq134
private noncomputable def box950 : List (Fin 30) := [6,8,11,13,17,21,26]
private noncomputable def box951 : List (Fin 30) := [2,7,12,19,21,22,26]
private noncomputable def box952 : List (Fin 30) := [5,8,13,16,17,20,25]
private noncomputable def box953 : List (Fin 30) := [4,7,8,18,20,21,28]
private noncomputable def box954 : List (Fin 30) := [4,7,12,16,17,21,26]
private noncomputable def box955 : List (Fin 30) := [2,5,13,18,21,22,28]
private noncomputable def box956 : List (Fin 30) := [3,5,8,17,20,24,28]
private noncomputable def box957 : List (Fin 30) := [2,8,15,16,19,22,26]
private noncomputable def box958 : List (Fin 30) := [2,7,13,17,19,23,26]
private noncomputable def box959 : List (Fin 30) := [2,7,11,18,19,24,26]
private noncomputable def box960 : List (Fin 30) := [5,7,13,16,20,21,24]
private noncomputable def box961 : List (Fin 30) := [4,8,13,16,18,22,24]
private noncomputable def box962 : List (Fin 30) := [5,7,8,15,18,22,28]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(1260,box11),(120,box950),(1410,box949),(150,box951),(180,box952),(60,box953),(420,box954),(570,box955),(450,box956),(90,box957),(30,box958),(270,box959),(30,box960),(330,box961),(30,box962)] [] 1260
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box963 : List (Fin 30) := [1,2,9,11,17,26,28]
private noncomputable def pos138 := box963 :: pos136
private noncomputable def neg138 := box963 :: seedNeg
private noncomputable def mask138 := fullMask 1 box963 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box963 ||| a) eq136
private noncomputable def box964 : List (Fin 30) := [5,10,12,15,20,21,23]
private noncomputable def box965 : List (Fin 30) := [4,7,14,16,18,23,24]
private noncomputable def box966 : List (Fin 30) := [5,6,8,14,22,23,27]
private noncomputable def box967 : List (Fin 30) := [4,7,12,16,20,22,24]
private noncomputable def box968 : List (Fin 30) := [4,7,11,13,18,21,27]
private noncomputable def box969 : List (Fin 30) := [4,7,12,14,18,20,27]
private noncomputable def box970 : List (Fin 30) := [6,7,12,14,20,22,24]
private noncomputable def box971 : List (Fin 30) := [6,8,13,16,18,22,23]
private noncomputable def box972 : List (Fin 30) := [5,8,13,14,20,21,24]
private noncomputable def box973 : List (Fin 30) := [4,6,11,14,20,21,27]
private noncomputable def box974 : List (Fin 30) := [5,6,13,18,21,22,24]
private noncomputable def box975 : List (Fin 30) := [5,6,8,15,20,23,27]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(420,box11),(30,box964),(420,box963),(90,box965),(120,box966),(120,box967),(150,box968),(30,box969),(30,box970),(90,box971),(120,box972),(30,box973),(60,box974),(90,box975)] [] 420
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box976 : List (Fin 30) := [1,7,11,13,17,21,26]
private noncomputable def pos140 := box976 :: pos138
private noncomputable def neg140 := box976 :: seedNeg
private noncomputable def mask140 := fullMask 1 box976 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box976 ||| a) eq138
private noncomputable def box977 : List (Fin 30) := [2,6,12,16,20,23,27]
private noncomputable def box978 : List (Fin 30) := [2,6,9,14,22,24,28]
private noncomputable def box979 : List (Fin 30) := [2,5,9,16,22,24,28]
private noncomputable def box980 : List (Fin 30) := [4,5,9,16,20,23,27]
private noncomputable def box981 : List (Fin 30) := [2,6,9,18,20,23,28]
private noncomputable def box982 : List (Fin 30) := [4,6,8,12,20,24,28]
private noncomputable def box983 : List (Fin 30) := [4,6,8,15,18,23,28]
private noncomputable def box984 : List (Fin 30) := [3,6,13,14,18,22,27]
private noncomputable def box985 : List (Fin 30) := [5,8,12,14,18,22,24]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(30,box977),(210,box11),(270,box976),(30,box978),(60,box979),(90,box980),(30,box981),(60,box982),(30,box983),(30,box984),(60,box985)] [] 210
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box986 : List (Fin 30) := [2,5,7,11,14,22,28]
private noncomputable def pos142 := box986 :: pos140
private noncomputable def neg142 := box986 :: seedNeg
private noncomputable def mask142 := fullMask 1 box986 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box986 ||| a) eq140
private noncomputable def box987 : List (Fin 30) := [1,6,14,17,21,26,27]
private noncomputable def box988 : List (Fin 30) := [1,8,13,19,21,25,26]
private noncomputable def box989 : List (Fin 30) := [1,8,12,18,21,24,27]
private noncomputable def box990 : List (Fin 30) := [1,6,13,18,23,24,27]
private noncomputable def box991 : List (Fin 30) := [1,9,12,18,21,23,27]
private noncomputable def box992 : List (Fin 30) := [4,6,9,16,18,24,26]
private noncomputable def box993 : List (Fin 30) := [1,9,14,17,21,24,26]
private noncomputable def box994 : List (Fin 30) := [5,9,10,13,17,21,26]
private noncomputable def box995 : List (Fin 30) := [6,9,12,13,16,20,26]
private noncomputable def box996 : List (Fin 30) := [4,6,13,17,19,20,26]
private noncomputable def box997 : List (Fin 30) := [4,8,12,15,17,20,26]
private noncomputable def box998 : List (Fin 30) := [4,8,12,16,18,21,24]
private noncomputable def box999 : List (Fin 30) := [4,6,9,13,19,23,27]
private noncomputable def box1000 : List (Fin 30) := [6,8,9,13,17,23,26]
private noncomputable def box1001 : List (Fin 30) := [1,9,15,17,20,23,27]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(2310,box11),(2310,box986),(60,box987),(150,box988),(360,box989),(660,box990),(330,box991),(90,box992),(330,box993),(210,box994),(30,box995),(360,box996),(510,box997),(870,box998),(480,box999),(420,box1000),(420,box1001)] [] 2310
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box1002 : List (Fin 30) := [0,2,6,10,15,28,29]
private noncomputable def pos144 := box1002 :: pos142
private noncomputable def neg144 := box1002 :: seedNeg
private noncomputable def mask144 : Nat := unionDigits% 30 1 1 mask128 [1,4,8,13,16,21,28] [4,6,9,12,14,18,22] [1,4,6,13,20,22,28] [1,6,9,11,14,23,27] [1,2,9,11,17,26,28] [1,7,11,13,17,21,26] [2,5,7,11,14,22,28] [0,2,6,10,15,28,29]
private theorem cached144 : fullMask 1 box1002 ||| mask142 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box1002 ||| a) eq142).trans cached144
private noncomputable def box1003 : List (Fin 30) := [4,9,11,14,18,22,24]
private noncomputable def box1004 : List (Fin 30) := [4,8,12,14,20,21,24]
private noncomputable def box1005 : List (Fin 30) := [3,5,9,17,19,23,27]
private noncomputable def box1006 : List (Fin 30) := [1,10,13,18,21,23,26]
private noncomputable def box1007 : List (Fin 30) := [1,8,13,17,22,23,27]
private noncomputable def box1008 : List (Fin 30) := [5,8,11,14,16,20,26]
private noncomputable def box1009 : List (Fin 30) := [5,7,9,13,20,23,25]
private noncomputable def box1010 : List (Fin 30) := [5,7,12,14,19,20,25]
private noncomputable def box1011 : List (Fin 30) := [4,7,12,16,18,20,25]
private noncomputable def box1012 : List (Fin 30) := [3,5,11,16,19,22,27]
private noncomputable def box1013 : List (Fin 30) := [3,9,12,16,19,21,24]
private noncomputable def box1014 : List (Fin 30) := [4,5,12,16,19,22,26]
private noncomputable def box1015 : List (Fin 30) := [1,9,13,17,21,24,26]
private noncomputable def box1016 : List (Fin 30) := [3,8,11,14,19,22,25]
private noncomputable def box1017 : List (Fin 30) := [1,8,11,18,21,24,27]
private noncomputable def box1018 : List (Fin 30) := [1,7,11,18,22,24,27]
private noncomputable def box1019 : List (Fin 30) := [4,7,9,13,19,23,26]
private noncomputable def box1020 : List (Fin 30) := [3,5,13,14,21,23,26]
private noncomputable def box1021 : List (Fin 30) := [4,7,9,14,18,23,26]
private noncomputable def leaf145 : SignCertificate.Tree 30 := .leaf [(1260,box1002),(30,box1003),(240,box1004),(330,box1005),(60,box1006),(300,box1007),(150,box1008),(150,box1009),(60,box1010),(660,box1011),(90,box689),(210,box1012),(90,box1013),(150,box1014),(540,box1015),(390,box1016),(180,box1017),(180,box1018),(30,box1019),(60,box415),(150,box1020),(90,box1021)] [] 1260
private theorem checked145 : leaf145.checkCount tally 6 475020 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 29 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box1022 : List (Fin 30) := [0,1,8,18,23,25,28]
private noncomputable def pos146 := box1022 :: pos144
private noncomputable def neg146 := box1022 :: seedNeg
private noncomputable def mask146 := fullMask 1 box1022 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box1022 ||| a) eq144
private noncomputable def box1023 : List (Fin 30) := [4,7,9,15,17,21,27]
private noncomputable def box1024 : List (Fin 30) := [2,8,11,16,20,22,26]
private noncomputable def box1025 : List (Fin 30) := [2,6,12,14,19,24,27]
private noncomputable def box1026 : List (Fin 30) := [3,6,11,15,16,20,29]
private noncomputable def box1027 : List (Fin 30) := [3,7,12,13,20,22,26]
private noncomputable def box1028 : List (Fin 30) := [3,7,10,14,16,20,29]
private noncomputable def box1029 : List (Fin 30) := [4,7,11,14,17,21,26]
private noncomputable def box1030 : List (Fin 30) := [5,6,10,14,17,21,27]
private noncomputable def box1031 : List (Fin 30) := [5,9,10,13,17,20,26]
private noncomputable def box1032 : List (Fin 30) := [5,9,12,15,16,21,24]
private noncomputable def box1033 : List (Fin 30) := [5,9,11,15,17,20,24]
private noncomputable def box1034 : List (Fin 30) := [4,6,12,16,20,22,24]
private noncomputable def box1035 : List (Fin 30) := [6,7,10,13,16,21,27]
private noncomputable def box1036 : List (Fin 30) := [4,6,12,13,17,22,27]
private noncomputable def box1037 : List (Fin 30) := [2,5,9,13,19,24,29]
private noncomputable def box1038 : List (Fin 30) := [3,6,11,15,18,21,27]
private noncomputable def box1039 : List (Fin 30) := [3,6,13,16,17,21,27]
private noncomputable def box1040 : List (Fin 30) := [2,9,12,14,18,22,27]
private noncomputable def box1041 : List (Fin 30) := [4,9,11,15,16,20,26]
private noncomputable def box1042 : List (Fin 30) := [4,7,12,14,16,22,26]
private noncomputable def box1043 : List (Fin 30) := [5,9,11,13,15,20,27]
private noncomputable def box1044 : List (Fin 30) := [2,6,10,16,20,23,27]
private noncomputable def box1045 : List (Fin 30) := [5,7,11,14,16,20,27]
private noncomputable def leaf147 : SignCertificate.Tree 30 := .leaf [(5250,box1022),(120,box1023),(780,box1024),(840,box1025),(270,box1026),(990,box1027),(240,box1028),(1740,box1029),(540,box1030),(90,box1031),(720,box1032),(360,box1033),(1200,box1034),(2610,box11),(990,box1035),(1320,box1036),(2130,box1037),(60,box1038),(1080,box1039),(720,box1040),(630,box1041),(240,box1042),(480,box1043),(780,box1044),(930,box1045)] [(1830,box2),(780,box3)] 5250
private theorem checked147 : leaf147.checkCount tally 6 475020 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 29 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box1046 : List (Fin 30) := [5,8,9,11,13,17,24]
private noncomputable def pos148 := box1046 :: pos146
private noncomputable def neg148 := box1046 :: seedNeg
private noncomputable def mask148 := fullMask 1 box1046 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box1046 ||| a) eq146
private noncomputable def box1047 : List (Fin 30) := [1,6,14,18,20,23,28]
private noncomputable def box1048 : List (Fin 30) := [1,7,14,17,21,23,27]
private noncomputable def box1049 : List (Fin 30) := [4,6,8,14,21,22,27]
private noncomputable def box1050 : List (Fin 30) := [2,7,13,15,20,22,26]
private noncomputable def box1051 : List (Fin 30) := [4,6,12,14,18,21,26]
private noncomputable def box1052 : List (Fin 30) := [2,6,11,16,21,23,26]
private noncomputable def box1053 : List (Fin 30) := [2,7,12,14,21,23,26]
private noncomputable def box1054 : List (Fin 30) := [1,4,12,18,22,25,28]
private noncomputable def box1055 : List (Fin 30) := [2,4,12,16,21,23,28]
private noncomputable def box1056 : List (Fin 30) := [2,7,12,16,20,21,27]
private noncomputable def box1057 : List (Fin 30) := [2,6,12,16,19,22,27]
private noncomputable def box1058 : List (Fin 30) := [2,4,14,18,20,23,27]
private noncomputable def box1059 : List (Fin 30) := [4,6,7,16,19,24,27]
private noncomputable def box1060 : List (Fin 30) := [1,4,13,18,21,25,28]
private noncomputable def box1061 : List (Fin 30) := [2,6,7,16,21,26,28]
private noncomputable def box1062 : List (Fin 30) := [4,6,7,15,19,23,28]
private noncomputable def box1063 : List (Fin 30) := [4,7,12,14,16,20,27]
private noncomputable def box1064 : List (Fin 30) := [2,5,7,16,22,26,28]
private noncomputable def box1065 : List (Fin 30) := [4,7,9,14,20,21,26]
private noncomputable def leaf149 : SignCertificate.Tree 30 := .leaf [(3360,box11),(3030,box1046),(780,box1047),(1170,box1048),(330,box1049),(270,box1050),(60,box1051),(330,box1052),(300,box1053),(1350,box1054),(390,box1055),(60,box1056),(1080,box1057),(270,box1058),(330,box1059),(60,box1060),(330,box1061),(120,box1062),(120,box1063),(330,box1064),(330,box1065)] [] 3360
private theorem checked149 : leaf149.checkCount tally 6 475020 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 29 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box1066 : List (Fin 30) := [1,5,8,14,21,24,27]
private noncomputable def pos150 := box1066 :: pos148
private noncomputable def neg150 := box1066 :: seedNeg
private noncomputable def mask150 := fullMask 1 box1066 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box1066 ||| a) eq148
private noncomputable def box1067 : List (Fin 30) := [2,7,10,15,20,22,27]
private noncomputable def box1068 : List (Fin 30) := [7,11,12,16,17,20,22]
private noncomputable def box1069 : List (Fin 30) := [4,7,12,13,20,23,24]
private noncomputable def box1070 : List (Fin 30) := [4,7,9,13,18,23,26]
private noncomputable def box1071 : List (Fin 30) := [2,8,12,13,18,22,28]
private noncomputable def box1072 : List (Fin 30) := [3,9,11,13,18,21,26]
private noncomputable def box1073 : List (Fin 30) := [4,6,9,12,17,23,28]
private noncomputable def box1074 : List (Fin 30) := [5,7,12,13,17,20,26]
private noncomputable def box1075 : List (Fin 30) := [6,10,12,14,17,20,23]
private noncomputable def box1076 : List (Fin 30) := [4,11,13,16,17,20,23]
private noncomputable def box1077 : List (Fin 30) := [2,6,11,15,18,22,28]
private noncomputable def box1078 : List (Fin 30) := [2,9,11,15,18,20,28]
private noncomputable def box1079 : List (Fin 30) := [1,9,12,17,22,23,26]
private noncomputable def box1080 : List (Fin 30) := [2,9,11,13,16,24,28]
private noncomputable def box1081 : List (Fin 30) := [2,7,11,16,20,22,26]
private noncomputable def leaf151 : SignCertificate.Tree 30 := .leaf [(90,box1067),(3360,box11),(150,box1068),(30,box1069),(3270,box1066),(1290,box1070),(390,box1071),(180,box1072),(1170,box1073),(720,box1074),(90,box1075),(690,box1076),(1470,box1077),(270,box1078),(90,box1079),(60,box1080),(1080,box1081)] [] 3360
private theorem checked151 : leaf151.checkCount tally 6 475020 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 29 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1082 : List (Fin 30) := [2,6,9,12,21,23,26]
private noncomputable def pos152 := box1082 :: pos150
private noncomputable def neg152 := box1082 :: seedNeg
private noncomputable def mask152 := fullMask 1 box1082 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1082 ||| a) eq150
private noncomputable def box1083 : List (Fin 30) := [1,5,12,16,20,25,28]
private noncomputable def box1084 : List (Fin 30) := [1,5,12,14,22,26,28]
private noncomputable def box1085 : List (Fin 30) := [1,8,13,17,18,22,28]
private noncomputable def box1086 : List (Fin 30) := [5,8,11,14,16,21,24]
private noncomputable def box1087 : List (Fin 30) := [4,5,8,14,18,24,27]
private noncomputable def box1088 : List (Fin 30) := [4,7,11,13,18,22,24]
private noncomputable def box1089 : List (Fin 30) := [4,8,11,14,18,20,24]
private noncomputable def box1090 : List (Fin 30) := [4,8,11,13,17,22,24]
private noncomputable def box1091 : List (Fin 30) := [2,6,11,15,18,22,27]
private noncomputable def box1092 : List (Fin 30) := [4,7,9,13,17,20,27]
private noncomputable def box1093 : List (Fin 30) := [1,7,11,16,20,23,28]
private noncomputable def box1094 : List (Fin 30) := [2,7,13,15,17,21,27]
private noncomputable def box1095 : List (Fin 30) := [4,7,8,14,17,21,27]
private noncomputable def box1096 : List (Fin 30) := [5,7,12,13,17,21,24]
private noncomputable def box1097 : List (Fin 30) := [1,5,14,16,20,24,28]
private noncomputable def box1098 : List (Fin 30) := [5,6,12,13,17,20,26]
private noncomputable def box1099 : List (Fin 30) := [5,7,8,13,17,23,26]
private noncomputable def leaf153 : SignCertificate.Tree 30 := .leaf [(210,box1083),(780,box1084),(4200,box11),(2820,box1082),(1080,box1085),(480,box1086),(900,box1087),(540,box1088),(390,box1089),(450,box1090),(1350,box1091),(1380,box1092),(1020,box1093),(30,box1094),(540,box1095),(330,box1096),(1110,box1097),(30,box1098),(360,box1099)] [] 4200
private theorem checked153 : leaf153.checkCount tally 6 475020 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 29 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1100 : List (Fin 30) := [1,8,11,13,20,23,28]
private noncomputable def box1101 : List (Fin 30) := [1,8,11,12,19,25,28]
private noncomputable def box1102 : List (Fin 30) := [2,7,10,11,17,25,28]
private noncomputable def box1103 : List (Fin 30) := [3,5,6,11,21,26,28]
private noncomputable def box1104 : List (Fin 30) := [4,5,6,15,19,24,27]
private noncomputable def box1105 : List (Fin 30) := [0,10,14,18,21,24,26]
private noncomputable def box1106 : List (Fin 30) := [2,4,14,16,18,23,26]
private noncomputable def box1107 : List (Fin 30) := [2,4,13,17,18,23,26]
private noncomputable def box1108 : List (Fin 30) := [8,9,11,12,18,19,22]
private noncomputable def box1109 : List (Fin 30) := [8,9,11,13,17,19,21]
private noncomputable def box1110 : List (Fin 30) := [7,8,12,13,15,21,22]
private noncomputable def box1111 : List (Fin 30) := [2,5,9,17,20,22,27]
private noncomputable def box1112 : List (Fin 30) := [2,6,9,12,19,20,29]
private noncomputable def box1113 : List (Fin 30) := [3,6,9,13,17,21,27]
private noncomputable def box1114 : List (Fin 30) := [5,7,9,14,16,21,24]
private noncomputable def box1115 : List (Fin 30) := [5,7,8,13,14,22,27]
private noncomputable def box1116 : List (Fin 30) := [5,7,8,11,16,24,26]
private noncomputable def box1117 : List (Fin 30) := [2,7,8,12,14,24,29]
private noncomputable def box1118 : List (Fin 30) := [0,7,8,12,24,27,29]
private noncomputable def box1119 : List (Fin 30) := [1,4,12,20,22,23,26]
private noncomputable def box1120 : List (Fin 30) := [1,6,12,16,18,22,28]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(3240,box1100),(690,box1101),(2460,box1102),(210,box1103),(2610,box1104),(1560,box1105),(2550,box1106),(1920,box1107),(210,box1108),(1350,box1109),(210,box1110),(2010,box1111),(660,box1112),(3240,box1113),(7680,box11),(3030,box1114),(1500,box1115),(1140,box1116),(900,box1117),(1260,box1118),(2790,box1119),(3780,box1120)] [] 10500
private theorem checked154 : leaf154.checkCount tally 6 475020 mask152 pos152 seedNeg := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos152 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq152 checked154
private theorem ok152 : SignCertificate.Excludes 29 6 pos150 seedNeg := SignCertificate.splitExcludes box1082 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 29 6 pos148 seedNeg := SignCertificate.splitExcludes box1066 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 29 6 pos146 seedNeg := SignCertificate.splitExcludes box1046 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 29 6 pos144 seedNeg := SignCertificate.splitExcludes box1022 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 seedNeg := SignCertificate.splitExcludes box1002 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 seedNeg := SignCertificate.splitExcludes box986 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 seedNeg := SignCertificate.splitExcludes box976 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 seedNeg := SignCertificate.splitExcludes box963 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 seedNeg := SignCertificate.splitExcludes box949 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 seedNeg := SignCertificate.splitExcludes box939 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 seedNeg := SignCertificate.splitExcludes box925 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.splitExcludes box909 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box900 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box892 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box883 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos74 seedNeg := SignCertificate.splitExcludes box871 (by decide) ok124 ok123
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 seedNeg := SignCertificate.splitExcludes box526 (by decide) ok122 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 seedNeg := SignCertificate.splitExcludes box520 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box512 (by decide) ok72 ok71
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box12 (by decide) ok70 ok1

theorem region28 : SignCertificate.Excludes 29 6 [[2,5,8,13,16,20,23],[1,5,8,12,16,22,27],[0,6,13,16,20,25,27],[0,8,12,16,18,23,27],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,3,10,15,19,25,29]] := ok0

end MMSConjecture.N30K7
