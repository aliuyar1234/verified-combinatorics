import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00019

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [3,5,7,11,15,21,25]
private noncomputable def box1 : List (Fin 30) := [2,4,8,12,16,21,26]
private noncomputable def box2 : List (Fin 30) := [1,2,5,10,19,24,28]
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
private noncomputable def box17 : List (Fin 30) := [0,6,10,14,20,24,28]
private noncomputable def box18 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box17,box18]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [0,7,12,15,19,25,26] [3,4,7,10,14,20,25] [1,4,6,10,15,22,28] [1,4,7,14,17,21,26] [1,2,5,10,19,24,28] [2,4,8,12,16,21,26] [3,5,7,11,15,21,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box19 : List (Fin 30) := [0,4,7,15,23,25,28]
private noncomputable def pos0 := box19 :: seedPos
private noncomputable def neg0 := box19 :: seedNeg
private noncomputable def mask0 := fullMask 1 box19 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 30) := [1,9,11,13,16,19,22]
private noncomputable def pos1 := box20 :: seedPos
private noncomputable def neg1 := box20 :: neg0
private noncomputable def mask1 := fullMask 1 box20 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 30) := [3,6,8,17,18,25,29]
private noncomputable def box22 : List (Fin 30) := [2,5,8,17,21,26,29]
private noncomputable def box23 : List (Fin 30) := [3,6,10,17,19,26,27]
private noncomputable def box24 : List (Fin 30) := [3,5,12,18,21,24,27]
private noncomputable def box25 : List (Fin 30) := [3,5,8,14,21,26,29]
private noncomputable def box26 : List (Fin 30) := [2,6,8,14,21,26,29]
private noncomputable def box27 : List (Fin 30) := [4,6,10,14,21,24,27]
private noncomputable def box28 : List (Fin 30) := [5,6,8,12,19,26,29]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(210,box19),(330,box20),(60,box21),(60,box22),(60,box23),(60,box24),(30,box25),(30,box26),(30,box27),(30,box28)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box29 : List (Fin 30) := [0,5,10,14,17,22,29]
private noncomputable def pos3 := box29 :: pos1
private noncomputable def neg3 := box29 :: neg0
private noncomputable def mask3 := fullMask 1 box29 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box29 ||| a) eq1
private noncomputable def box30 : List (Fin 30) := [2,6,11,13,19,20,25]
private noncomputable def pos4 := box30 :: pos1
private noncomputable def neg4 := box30 :: neg3
private noncomputable def mask4 := fullMask 1 box30 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box30 ||| a) eq1
private noncomputable def box31 : List (Fin 30) := [4,7,9,16,19,24,27]
private noncomputable def box32 : List (Fin 30) := [3,7,9,17,18,22,29]
private noncomputable def box33 : List (Fin 30) := [5,7,9,16,18,24,27]
private noncomputable def box34 : List (Fin 30) := [3,8,10,17,18,24,27]
private noncomputable def box35 : List (Fin 30) := [3,9,11,15,18,23,27]
private noncomputable def box36 : List (Fin 30) := [3,8,9,15,20,25,27]
private noncomputable def box37 : List (Fin 30) := [3,8,9,12,17,26,29]
private noncomputable def box38 : List (Fin 30) := [3,7,9,12,20,24,29]
private noncomputable def box39 : List (Fin 30) := [3,8,9,12,21,26,28]
private noncomputable def leaf5 : SignCertificate.Tree 30 := .leaf [(1200,box19),(1110,box29),(2040,box30),(60,box31),(30,box32),(300,box33),(150,box34),(90,box35),(630,box18),(30,box36),(30,box37),(90,box38),(60,box39)] [(420,box6)] 1260
private theorem checked5 : leaf5.checkCount tally 6 475020 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 29 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box40 : List (Fin 30) := [2,4,9,12,16,20,27]
private noncomputable def pos6 := box40 :: pos4
private noncomputable def neg6 := box40 :: neg3
private noncomputable def mask6 := fullMask 1 box40 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box40 ||| a) eq4
private noncomputable def box41 : List (Fin 30) := [3,10,13,17,19,24,25]
private noncomputable def box42 : List (Fin 30) := [3,8,13,17,21,24,25]
private noncomputable def box43 : List (Fin 30) := [6,8,12,13,19,23,26]
private noncomputable def box44 : List (Fin 30) := [3,8,11,17,21,23,26]
private noncomputable def box45 : List (Fin 30) := [3,8,13,15,19,25,26]
private noncomputable def box46 : List (Fin 30) := [3,8,13,16,19,23,26]
private noncomputable def box47 : List (Fin 30) := [3,7,11,19,21,23,26]
private noncomputable def box48 : List (Fin 30) := [6,8,11,16,19,21,26]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(120,box19),(210,box29),(210,box40),(30,box41),(30,box42),(30,box43),(60,box17),(30,box18),(30,box44),(30,box45),(30,box46),(60,box47),(30,box48)] [] 210
private theorem checked7 : leaf7.checkCount tally 6 475020 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box49 : List (Fin 30) := [2,4,9,12,18,23,25]
private noncomputable def pos8 := box49 :: pos6
private noncomputable def neg8 := box49 :: neg3
private noncomputable def mask8 := fullMask 1 box49 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box49 ||| a) eq6
private noncomputable def box50 : List (Fin 30) := [3,7,13,16,19,21,28]
private noncomputable def box51 : List (Fin 30) := [6,7,11,15,19,21,27]
private noncomputable def box52 : List (Fin 30) := [3,6,8,16,19,26,28]
private noncomputable def box53 : List (Fin 30) := [3,7,8,15,21,24,28]
private noncomputable def box54 : List (Fin 30) := [3,7,8,17,21,26,27]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(210,box29),(270,box49),(60,box50),(120,box18),(60,box51),(30,box52),(30,box53),(90,box17),(30,box54)] [] 210
private theorem checked9 : leaf9.checkCount tally 6 475020 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box55 : List (Fin 30) := [2,3,6,9,13,22,29]
private noncomputable def pos10 := box55 :: pos8
private noncomputable def neg10 := box55 :: neg3
private noncomputable def mask10 := fullMask 1 box55 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box55 ||| a) eq8
private noncomputable def box56 : List (Fin 30) := [5,12,14,16,17,20,26]
private noncomputable def box57 : List (Fin 30) := [5,10,14,17,19,21,24]
private noncomputable def box58 : List (Fin 30) := [1,9,11,20,21,26,27]
private noncomputable def box59 : List (Fin 30) := [5,8,11,17,19,20,27]
private noncomputable def box60 : List (Fin 30) := [5,10,14,15,18,20,26]
private noncomputable def box61 : List (Fin 30) := [1,11,16,20,21,25,26]
private noncomputable def box62 : List (Fin 30) := [4,9,12,17,18,21,26]
private noncomputable def box63 : List (Fin 30) := [4,7,15,18,19,21,26]
private noncomputable def box64 : List (Fin 30) := [4,10,11,17,19,21,26]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(300,box19),(420,box55),(360,box18),(30,box56),(150,box57),(30,box58),(30,box59),(120,box17),(120,box60),(30,box61),(30,box62),(30,box63),(150,box64)] [] 420
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box65 : List (Fin 30) := [3,8,9,13,16,20,21]
private noncomputable def pos12 := box65 :: pos10
private noncomputable def neg12 := box65 :: neg3
private noncomputable def mask12 := fullMask 1 box65 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box65 ||| a) eq10
private noncomputable def box66 : List (Fin 30) := [4,6,12,17,19,24,26]
private noncomputable def box67 : List (Fin 30) := [2,7,10,12,19,26,29]
private noncomputable def box68 : List (Fin 30) := [2,7,11,18,19,26,27]
private noncomputable def box69 : List (Fin 30) := [2,6,11,15,23,26,27]
private noncomputable def box70 : List (Fin 30) := [2,5,12,16,19,26,28]
private noncomputable def box71 : List (Fin 30) := [2,6,11,17,21,25,27]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(150,box19),(210,box65),(60,box18),(180,box29),(60,box66),(30,box67),(30,box68),(60,box69),(30,box17),(30,box70),(60,box71)] [] 210
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box72 : List (Fin 30) := [1,3,4,12,19,25,28]
private noncomputable def pos14 := box72 :: pos12
private noncomputable def neg14 := box72 :: neg3
private noncomputable def mask14 := fullMask 1 box72 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box72 ||| a) eq12
private noncomputable def box73 : List (Fin 30) := [2,7,14,16,20,23,27]
private noncomputable def box74 : List (Fin 30) := [7,9,11,15,17,21,26]
private noncomputable def box75 : List (Fin 30) := [4,8,9,15,21,24,26]
private noncomputable def box76 : List (Fin 30) := [7,9,11,16,19,23,24]
private noncomputable def box77 : List (Fin 30) := [8,9,13,15,20,21,24]
private noncomputable def box78 : List (Fin 30) := [2,9,13,16,20,24,26]
private noncomputable def box79 : List (Fin 30) := [7,9,10,16,18,21,26]
private noncomputable def box80 : List (Fin 30) := [6,9,13,15,19,22,24]
private noncomputable def box81 : List (Fin 30) := [5,7,9,13,20,24,27]
private noncomputable def box82 : List (Fin 30) := [2,7,11,16,21,24,27]
private noncomputable def box83 : List (Fin 30) := [5,7,9,17,20,23,26]
private noncomputable def box84 : List (Fin 30) := [6,8,11,16,18,21,26]
private noncomputable def box85 : List (Fin 30) := [5,8,11,15,20,21,26]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(180,box73),(1830,box72),(660,box18),(1440,box29),(360,box74),(30,box75),(60,box76),(330,box77),(30,box78),(30,box79),(390,box80),(30,box81),(600,box82),(210,box83),(240,box84),(210,box85)] [(330,box11)] 1470
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box86 : List (Fin 30) := [2,3,7,11,18,25,27]
private noncomputable def pos16 := box86 :: pos14
private noncomputable def neg16 := box86 :: neg3
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,9,11,13,16,19,22] [2,6,11,13,19,20,25] [2,4,9,12,16,20,27] [2,4,9,12,18,23,25] [2,3,6,9,13,22,29] [3,8,9,13,16,20,21] [1,3,4,12,19,25,28] [2,3,7,11,18,25,27]
private theorem cached16 : fullMask 1 box86 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box86 ||| a) eq14).trans cached16
private noncomputable def box87 : List (Fin 30) := [4,9,13,16,20,23,24]
private noncomputable def box88 : List (Fin 30) := [4,9,13,15,18,21,26]
private noncomputable def box89 : List (Fin 30) := [4,8,9,16,21,23,26]
private noncomputable def box90 : List (Fin 30) := [6,9,13,16,19,21,24]
private noncomputable def box91 : List (Fin 30) := [4,8,12,16,19,21,26]
private noncomputable def box92 : List (Fin 30) := [6,8,12,13,18,23,26]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(210,box86),(210,box29),(60,box18),(150,box17),(30,box87),(60,box88),(90,box89),(30,box90),(30,box91),(30,box92)] [] 210
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box93 : List (Fin 30) := [4,6,9,11,14,19,24]
private noncomputable def pos18 := box93 :: pos16
private noncomputable def neg18 := box93 :: neg3
private noncomputable def mask18 := fullMask 1 box93 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box93 ||| a) eq16
private noncomputable def box94 : List (Fin 30) := [2,7,12,15,20,25,27]
private noncomputable def box95 : List (Fin 30) := [2,3,13,17,21,25,29]
private noncomputable def box96 : List (Fin 30) := [1,3,13,18,21,26,29]
private noncomputable def box97 : List (Fin 30) := [2,3,13,20,22,26,28]
private noncomputable def box98 : List (Fin 30) := [2,7,8,19,21,24,28]
private noncomputable def box99 : List (Fin 30) := [3,8,13,17,20,21,26]
private noncomputable def box100 : List (Fin 30) := [2,6,10,17,21,25,27]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(30,box94),(240,box93),(30,box95),(120,box29),(60,box96),(30,box17),(150,box18),(90,box97),(60,box19),(30,box98),(30,box99),(30,box100)] [] 210
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box101 : List (Fin 30) := [3,7,9,12,16,19,26]
private noncomputable def pos20 := box101 :: pos18
private noncomputable def neg20 := box101 :: neg3
private noncomputable def mask20 := fullMask 1 box101 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box101 ||| a) eq18
private noncomputable def box102 : List (Fin 30) := [2,6,11,17,21,24,27]
private noncomputable def box103 : List (Fin 30) := [2,6,13,16,20,24,27]
private noncomputable def box104 : List (Fin 30) := [2,10,12,18,21,24,25]
private noncomputable def box105 : List (Fin 30) := [2,6,12,15,20,23,28]
private noncomputable def box106 : List (Fin 30) := [4,10,12,16,19,21,25]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(150,box19),(210,box29),(240,box101),(90,box102),(60,box103),(30,box104),(30,box105),(30,box17),(30,box18),(30,box106)] [] 210
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box107 : List (Fin 30) := [1,3,6,12,15,26,28]
private noncomputable def pos22 := box107 :: pos20
private noncomputable def neg22 := box107 :: neg3
private noncomputable def mask22 := fullMask 1 box107 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box107 ||| a) eq20
private noncomputable def box108 : List (Fin 30) := [4,9,11,16,19,22,25]
private noncomputable def box109 : List (Fin 30) := [2,7,9,18,20,25,27]
private noncomputable def box110 : List (Fin 30) := [2,8,13,18,21,24,25]
private noncomputable def box111 : List (Fin 30) := [6,8,11,16,19,21,25]
private noncomputable def box112 : List (Fin 30) := [4,10,12,19,20,21,24]
private noncomputable def box113 : List (Fin 30) := [4,8,11,16,20,21,26]
private noncomputable def box114 : List (Fin 30) := [4,7,11,17,19,24,25]
private noncomputable def box115 : List (Fin 30) := [5,9,13,16,19,21,24]
private noncomputable def box116 : List (Fin 30) := [6,9,13,17,20,21,23]
private noncomputable def box117 : List (Fin 30) := [4,7,13,17,21,23,24]
private noncomputable def box118 : List (Fin 30) := [2,7,11,15,20,24,27]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(240,box107),(210,box29),(90,box18),(60,box108),(90,box109),(60,box110),(30,box111),(30,box112),(30,box113),(30,box114),(30,box115),(30,box116),(30,box117),(30,box118)] [(60,box6),(30,box11)] 210
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box119 : List (Fin 30) := [1,4,7,15,18,22,27]
private noncomputable def pos24 := box119 :: pos22
private noncomputable def neg24 := box119 :: neg3
private noncomputable def mask24 := fullMask 1 box119 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box119 ||| a) eq22
private noncomputable def box120 : List (Fin 30) := [3,9,12,17,19,21,26]
private noncomputable def box121 : List (Fin 30) := [3,6,11,15,21,25,26]
private noncomputable def box122 : List (Fin 30) := [6,11,12,16,17,20,25]
private noncomputable def box123 : List (Fin 30) := [2,6,9,12,20,25,29]
private noncomputable def box124 : List (Fin 30) := [2,7,11,13,19,25,28]
private noncomputable def box125 : List (Fin 30) := [2,6,11,13,18,24,29]
private noncomputable def box126 : List (Fin 30) := [3,9,12,13,21,24,26]
private noncomputable def box127 : List (Fin 30) := [3,9,11,15,19,23,26]
private noncomputable def box128 : List (Fin 30) := [3,8,11,16,21,24,25]
private noncomputable def box129 : List (Fin 30) := [3,8,13,16,20,21,26]
private noncomputable def box130 : List (Fin 30) := [2,8,9,11,20,25,29]
private noncomputable def box131 : List (Fin 30) := [7,9,11,13,19,21,26]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(570,box119),(150,box17),(270,box29),(60,box120),(60,box121),(90,box122),(90,box123),(120,box124),(30,box125),(180,box126),(30,box127),(30,box128),(60,box129),(30,box130),(30,box131)] [] 420
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box132 : List (Fin 30) := [3,6,9,13,19,21,24]
private noncomputable def pos26 := box132 :: pos24
private noncomputable def neg26 := box132 :: neg3
private noncomputable def mask26 := fullMask 1 box132 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box132 ||| a) eq24
private noncomputable def box133 : List (Fin 30) := [7,10,11,14,18,20,26]
private noncomputable def box134 : List (Fin 30) := [8,9,11,14,18,20,26]
private noncomputable def box135 : List (Fin 30) := [2,4,11,14,19,25,29]
private noncomputable def box136 : List (Fin 30) := [5,10,11,15,18,20,26]
private noncomputable def box137 : List (Fin 30) := [4,9,10,11,20,26,27]
private noncomputable def box138 : List (Fin 30) := [2,8,11,16,18,22,28]
private noncomputable def box139 : List (Fin 30) := [2,9,12,18,20,22,26]
private noncomputable def box140 : List (Fin 30) := [2,4,11,17,20,25,28]
private noncomputable def box141 : List (Fin 30) := [2,7,8,12,19,26,29]
private noncomputable def box142 : List (Fin 30) := [2,6,11,15,20,26,27]
private noncomputable def box143 : List (Fin 30) := [4,10,12,14,16,20,28]
private noncomputable def box144 : List (Fin 30) := [2,5,12,16,20,26,27]
private noncomputable def box145 : List (Fin 30) := [4,9,12,15,16,24,26]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(30,box133),(150,box134),(120,box135),(1050,box19),(1350,box29),(1050,box18),(1680,box132),(120,box136),(30,box137),(270,box138),(60,box139),(330,box140),(210,box141),(390,box142),(30,box143),(210,box144),(120,box145)] [] 1680
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box146 : List (Fin 30) := [1,2,7,13,21,24,28]
private noncomputable def pos28 := box146 :: pos26
private noncomputable def neg28 := box146 :: neg3
private noncomputable def mask28 := fullMask 1 box146 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box146 ||| a) eq26
private noncomputable def box147 : List (Fin 30) := [5,9,10,15,18,20,27]
private noncomputable def box148 : List (Fin 30) := [6,9,10,16,19,20,26]
private noncomputable def box149 : List (Fin 30) := [4,6,9,14,19,25,27]
private noncomputable def box150 : List (Fin 30) := [4,5,8,12,18,25,29]
private noncomputable def box151 : List (Fin 30) := [3,9,12,17,19,20,27]
private noncomputable def box152 : List (Fin 30) := [4,6,11,15,20,23,26]
private noncomputable def box153 : List (Fin 30) := [4,8,11,15,17,23,26]
private noncomputable def box154 : List (Fin 30) := [3,8,11,14,17,20,29]
private noncomputable def box155 : List (Fin 30) := [3,6,12,15,19,23,27]
private noncomputable def box156 : List (Fin 30) := [4,8,12,15,19,22,25]
private noncomputable def box157 : List (Fin 30) := [3,6,11,16,20,25,26]
private noncomputable def box158 : List (Fin 30) := [3,9,11,16,18,23,26]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(60,box18),(150,box29),(210,box146),(30,box147),(30,box148),(60,box149),(30,box150),(30,box151),(30,box152),(30,box153),(30,box154),(30,box155),(60,box156),(60,box157),(60,box158)] [] 210
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box159 : List (Fin 30) := [2,4,6,15,20,24,26]
private noncomputable def pos30 := box159 :: pos28
private noncomputable def neg30 := box159 :: neg3
private noncomputable def mask30 := fullMask 1 box159 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box159 ||| a) eq28
private noncomputable def box160 : List (Fin 30) := [3,9,11,13,19,21,28]
private noncomputable def box161 : List (Fin 30) := [6,8,11,13,19,23,25]
private noncomputable def box162 : List (Fin 30) := [3,6,9,12,20,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(30,box19),(210,box29),(180,box18),(240,box159),(150,box160),(60,box161),(30,box162)] [] 210
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box163 : List (Fin 30) := [1,6,12,16,19,21,24]
private noncomputable def pos32 := box163 :: pos30
private noncomputable def neg32 := box163 :: neg3
private noncomputable def mask32 : Nat := unionDigits% 30 1 1 mask16 [4,6,9,11,14,19,24] [3,7,9,12,16,19,26] [1,3,6,12,15,26,28] [1,4,7,15,18,22,27] [3,6,9,13,19,21,24] [1,2,7,13,21,24,28] [2,4,6,15,20,24,26] [1,6,12,16,19,21,24]
private theorem cached32 : fullMask 1 box163 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box163 ||| a) eq30).trans cached32
private noncomputable def box164 : List (Fin 30) := [2,5,9,17,20,24,28]
private noncomputable def box165 : List (Fin 30) := [3,8,11,15,17,22,27]
private noncomputable def box166 : List (Fin 30) := [4,9,11,14,18,20,27]
private noncomputable def box167 : List (Fin 30) := [2,5,9,13,17,26,29]
private noncomputable def box168 : List (Fin 30) := [3,7,11,13,20,23,27]
private noncomputable def box169 : List (Fin 30) := [3,5,9,13,20,25,28]
private noncomputable def box170 : List (Fin 30) := [2,8,10,13,18,25,28]
private noncomputable def box171 : List (Fin 30) := [3,8,10,11,17,27,28]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(30,box164),(150,box19),(150,box29),(300,box163),(60,box165),(60,box166),(60,box167),(60,box168),(60,box169),(30,box170),(30,box171)] [(90,box11)] 210
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box172 : List (Fin 30) := [1,9,11,13,18,20,26]
private noncomputable def pos34 := box172 :: pos32
private noncomputable def neg34 := box172 :: neg3
private noncomputable def mask34 := fullMask 1 box172 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box172 ||| a) eq32
private noncomputable def box173 : List (Fin 30) := [4,7,12,16,17,20,27]
private noncomputable def box174 : List (Fin 30) := [2,3,11,15,21,24,29]
private noncomputable def box175 : List (Fin 30) := [4,6,12,16,19,24,25]
private noncomputable def box176 : List (Fin 30) := [3,6,12,16,19,24,26]
private noncomputable def box177 : List (Fin 30) := [3,5,12,16,18,24,27]
private noncomputable def box178 : List (Fin 30) := [3,6,12,15,19,22,27]
private noncomputable def box179 : List (Fin 30) := [3,7,8,14,19,21,29]
private noncomputable def box180 : List (Fin 30) := [3,5,8,14,21,24,28]
private noncomputable def box181 : List (Fin 30) := [2,6,8,17,21,23,28]
private noncomputable def box182 : List (Fin 30) := [3,6,14,15,17,21,28]
private noncomputable def box183 : List (Fin 30) := [6,8,13,15,17,21,24]
private noncomputable def box184 : List (Fin 30) := [2,7,10,15,20,24,27]
private noncomputable def box185 : List (Fin 30) := [2,6,12,16,20,23,27]
private noncomputable def box186 : List (Fin 30) := [2,5,8,12,19,25,29]
private noncomputable def box187 : List (Fin 30) := [2,8,10,16,19,23,27]
private noncomputable def box188 : List (Fin 30) := [3,7,8,12,16,24,29]
private noncomputable def box189 : List (Fin 30) := [3,7,8,16,20,24,27]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(4170,box29),(4080,box19),(180,box173),(180,box174),(6570,box172),(1620,box175),(360,box176),(150,box177),(1920,box178),(150,box179),(330,box180),(990,box181),(480,box182),(60,box183),(210,box184),(450,box185),(1230,box186),(810,box187),(150,box188),(2160,box189)] [(1050,box6)] 5880
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box190 : List (Fin 30) := [1,3,8,13,16,23,29]
private noncomputable def pos36 := box190 :: pos34
private noncomputable def neg36 := box190 :: neg3
private noncomputable def mask36 := fullMask 1 box190 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box190 ||| a) eq34
private noncomputable def box191 : List (Fin 30) := [2,4,10,18,21,25,27]
private noncomputable def box192 : List (Fin 30) := [5,7,11,17,18,22,24]
private noncomputable def box193 : List (Fin 30) := [4,7,11,17,21,22,24]
private noncomputable def box194 : List (Fin 30) := [4,7,12,17,19,20,26]
private noncomputable def box195 : List (Fin 30) := [5,9,11,15,17,20,25]
private noncomputable def box196 : List (Fin 30) := [2,8,12,15,19,22,27]
private noncomputable def box197 : List (Fin 30) := [1,8,12,18,21,22,27]
private noncomputable def box198 : List (Fin 30) := [2,5,12,17,19,22,28]
private noncomputable def box199 : List (Fin 30) := [5,9,11,12,17,22,26]
private noncomputable def box200 : List (Fin 30) := [4,7,12,14,18,20,27]
private noncomputable def box201 : List (Fin 30) := [6,7,10,14,18,21,26]
private noncomputable def box202 : List (Fin 30) := [1,7,11,15,21,25,27]
private noncomputable def box203 : List (Fin 30) := [4,7,10,13,18,22,27]
private noncomputable def box204 : List (Fin 30) := [4,6,11,15,18,21,27]
private noncomputable def box205 : List (Fin 30) := [3,7,11,17,19,22,26]
private noncomputable def box206 : List (Fin 30) := [3,7,12,16,19,22,26]
private noncomputable def box207 : List (Fin 30) := [2,5,11,18,21,25,26]
private noncomputable def box208 : List (Fin 30) := [2,9,14,17,19,21,26]
private noncomputable def box209 : List (Fin 30) := [5,9,10,14,19,21,25]
private noncomputable def box210 : List (Fin 30) := [2,5,9,18,20,25,27]
private noncomputable def box211 : List (Fin 30) := [2,8,9,16,19,22,28]
private noncomputable def box212 : List (Fin 30) := [2,6,9,17,19,25,27]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(17280,box191),(286500,box190),(97680,box19),(176160,box17),(12660,box18),(19260,box29),(21630,box192),(16890,box193),(70530,box194),(16380,box195),(101790,box196),(4500,box197),(30690,box198),(71250,box199),(8970,box200),(36780,box201),(14760,box202),(19260,box203),(75150,box204),(13890,box205),(5370,box206),(75810,box207),(27570,box208),(37020,box209),(33720,box210),(1230,box211),(17670,box212)] [] 305760
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box213 : List (Fin 30) := [2,4,9,12,19,24,28]
private noncomputable def pos38 := box213 :: pos36
private noncomputable def neg38 := box213 :: neg3
private noncomputable def mask38 := fullMask 1 box213 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box213 ||| a) eq36
private noncomputable def box214 : List (Fin 30) := [2,7,10,17,19,25,26]
private noncomputable def box215 : List (Fin 30) := [3,8,12,15,18,21,26]
private noncomputable def box216 : List (Fin 30) := [1,6,8,11,20,26,29]
private noncomputable def box217 : List (Fin 30) := [3,8,11,14,18,22,26]
private noncomputable def box218 : List (Fin 30) := [3,7,11,15,20,23,25]
private noncomputable def box219 : List (Fin 30) := [3,6,8,13,20,25,27]
private noncomputable def box220 : List (Fin 30) := [1,7,11,16,20,24,27]
private noncomputable def box221 : List (Fin 30) := [1,6,9,16,21,26,27]
private noncomputable def box222 : List (Fin 30) := [1,6,13,16,21,23,27]
private noncomputable def box223 : List (Fin 30) := [5,7,11,15,18,20,25]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(30,box214),(30,box19),(90,box215),(30,box216),(30,box217),(180,box29),(180,box213),(60,box218),(30,box219),(30,box18),(30,box220),(30,box221),(90,box222),(60,box223)] [] 210
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box224 : List (Fin 30) := [1,8,12,16,18,22,27]
private noncomputable def box225 : List (Fin 30) := [1,8,12,15,18,23,27]
private noncomputable def box226 : List (Fin 30) := [2,8,11,16,18,23,25]
private noncomputable def box227 : List (Fin 30) := [1,5,6,16,22,24,29]
private noncomputable def box228 : List (Fin 30) := [3,6,10,12,18,19,29]
private noncomputable def box229 : List (Fin 30) := [4,5,9,15,17,22,27]
private noncomputable def box230 : List (Fin 30) := [3,5,12,14,17,25,26]
private noncomputable def box231 : List (Fin 30) := [1,3,13,16,21,26,27]
private noncomputable def box232 : List (Fin 30) := [2,3,12,14,20,26,28]
private noncomputable def box233 : List (Fin 30) := [2,5,9,14,19,21,29]
private noncomputable def box234 : List (Fin 30) := [2,7,9,14,21,22,27]
private noncomputable def box235 : List (Fin 30) := [2,6,9,18,21,22,26]
private noncomputable def box236 : List (Fin 30) := [3,7,12,16,18,22,24]
private noncomputable def box237 : List (Fin 30) := [4,9,12,13,17,21,24]
private noncomputable def box238 : List (Fin 30) := [6,8,11,13,17,19,24]
private noncomputable def box239 : List (Fin 30) := [3,9,11,15,17,22,24]
private noncomputable def box240 : List (Fin 30) := [5,9,11,13,17,19,24]
private noncomputable def box241 : List (Fin 30) := [1,5,7,11,20,26,29]
private noncomputable def box242 : List (Fin 30) := [4,8,10,14,18,19,26]
private noncomputable def box243 : List (Fin 30) := [4,8,11,14,16,20,25]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(2970,box224),(2250,box225),(6270,box226),(1020,box227),(7140,box228),(3540,box17),(1860,box229),(11520,box19),(120,box230),(7170,box231),(3000,box232),(2250,box233),(3810,box234),(2730,box235),(480,box236),(2100,box237),(3630,box238),(150,box239),(5160,box240),(5040,box29),(2610,box241),(2430,box242),(150,box243)] [] 18060
private theorem checked40 : leaf40.checkCount tally 6 475020 mask38 pos38 neg3 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq38 checked40
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg3 := SignCertificate.splitExcludes box213 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg3 := SignCertificate.splitExcludes box190 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg3 := SignCertificate.splitExcludes box172 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg3 := SignCertificate.splitExcludes box163 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg3 := SignCertificate.splitExcludes box159 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg3 := SignCertificate.splitExcludes box146 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg3 := SignCertificate.splitExcludes box132 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg3 := SignCertificate.splitExcludes box119 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg3 := SignCertificate.splitExcludes box107 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg3 := SignCertificate.splitExcludes box101 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg3 := SignCertificate.splitExcludes box93 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg3 := SignCertificate.splitExcludes box86 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg3 := SignCertificate.splitExcludes box72 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg3 := SignCertificate.splitExcludes box65 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg3 := SignCertificate.splitExcludes box55 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 neg3 := SignCertificate.splitExcludes box49 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos4 neg3 := SignCertificate.splitExcludes box40 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.splitExcludes box30 (by decide) ok6 ok5
private noncomputable def box244 : List (Fin 30) := [3,7,9,13,15,18,21]
private noncomputable def pos41 := box244 :: pos3
private noncomputable def neg41 := box244 :: neg0
private noncomputable def mask41 := fullMask 1 box244 ||| mask3
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box244 ||| a) eq3
private noncomputable def box245 : List (Fin 30) := [2,6,11,17,22,24,27]
private noncomputable def box246 : List (Fin 30) := [2,5,16,17,20,26,27]
private noncomputable def box247 : List (Fin 30) := [2,5,11,12,23,26,29]
private noncomputable def box248 : List (Fin 30) := [1,5,10,17,22,26,29]
private noncomputable def box249 : List (Fin 30) := [2,5,12,18,21,26,27]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(150,box19),(270,box244),(30,box245),(30,box246),(180,box17),(60,box247),(60,box18),(30,box248),(90,box249)] [] 210
private theorem checked42 : leaf42.checkCount tally 6 475020 mask3 pos3 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos3 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq3 checked42
private noncomputable def box250 : List (Fin 30) := [5,6,9,11,13,17,21]
private noncomputable def pos43 := box250 :: pos41
private noncomputable def neg43 := box250 :: neg0
private noncomputable def mask43 := fullMask 1 box250 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box250 ||| a) eq41
private noncomputable def box251 : List (Fin 30) := [1,3,18,21,22,26,29]
private noncomputable def box252 : List (Fin 30) := [2,3,15,19,20,26,29]
private noncomputable def box253 : List (Fin 30) := [2,3,14,20,21,25,29]
private noncomputable def box254 : List (Fin 30) := [2,3,12,17,22,26,29]
private noncomputable def box255 : List (Fin 30) := [2,10,14,17,21,22,26]
private noncomputable def box256 : List (Fin 30) := [2,4,10,14,22,26,29]
private noncomputable def box257 : List (Fin 30) := [3,10,14,17,19,20,27]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(180,box19),(180,box18),(240,box250),(30,box251),(90,box252),(30,box253),(30,box254),(30,box255),(30,box256),(60,box17),(30,box257)] [(30,box11)] 210
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box258 : List (Fin 30) := [2,5,9,11,15,22,25]
private noncomputable def pos45 := box258 :: pos43
private noncomputable def neg45 := box258 :: neg0
private noncomputable def mask45 := fullMask 1 box258 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box258 ||| a) eq43
private noncomputable def box259 : List (Fin 30) := [3,8,14,17,18,21,27]
private noncomputable def box260 : List (Fin 30) := [4,8,13,17,18,20,27]
private noncomputable def box261 : List (Fin 30) := [3,7,12,14,18,21,29]
private noncomputable def box262 : List (Fin 30) := [1,4,12,18,21,26,29]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(30,box259),(90,box19),(270,box258),(150,box17),(60,box260),(120,box18),(120,box261),(60,box262)] [] 210
private theorem checked46 : leaf46.checkCount tally 6 475020 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box263 : List (Fin 30) := [1,4,7,12,19,25,26]
private noncomputable def pos47 := box263 :: pos45
private noncomputable def neg47 := box263 :: neg0
private noncomputable def mask47 := fullMask 1 box263 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box263 ||| a) eq45
private noncomputable def box264 : List (Fin 30) := [3,5,11,15,20,22,29]
private noncomputable def box265 : List (Fin 30) := [3,12,14,15,18,22,26]
private noncomputable def box266 : List (Fin 30) := [3,8,12,15,17,22,28]
private noncomputable def box267 : List (Fin 30) := [3,9,13,15,17,21,28]
private noncomputable def box268 : List (Fin 30) := [6,9,11,17,21,22,24]
private noncomputable def box269 : List (Fin 30) := [2,7,11,14,21,22,29]
private noncomputable def box270 : List (Fin 30) := [2,8,10,15,20,22,29]
private noncomputable def box271 : List (Fin 30) := [3,9,11,14,17,21,29]
private noncomputable def box272 : List (Fin 30) := [5,11,14,15,17,22,25]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(360,box263),(210,box18),(180,box17),(30,box264),(30,box265),(30,box266),(30,box267),(30,box268),(30,box269),(30,box270),(90,box271),(30,box272)] [(180,box6)] 210
private theorem checked48 : leaf48.checkCount tally 6 475020 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box273 : List (Fin 30) := [2,3,5,7,19,22,29]
private noncomputable def pos49 := box273 :: pos47
private noncomputable def neg49 := box273 :: neg0
private noncomputable def mask49 := fullMask 1 box273 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box273 ||| a) eq47
private noncomputable def box274 : List (Fin 30) := [4,8,12,15,20,21,26]
private noncomputable def box275 : List (Fin 30) := [1,8,11,12,25,26,29]
private noncomputable def box276 : List (Fin 30) := [5,10,11,14,16,22,27]
private noncomputable def box277 : List (Fin 30) := [2,10,13,15,17,26,27]
private noncomputable def box278 : List (Fin 30) := [1,10,15,16,21,24,27]
private noncomputable def box279 : List (Fin 30) := [1,13,16,19,21,24,26]
private noncomputable def box280 : List (Fin 30) := [6,11,13,14,18,21,25]
private noncomputable def box281 : List (Fin 30) := [4,8,10,13,21,25,26]
private noncomputable def box282 : List (Fin 30) := [4,9,11,15,17,24,26]
private noncomputable def box283 : List (Fin 30) := [4,10,13,16,17,21,26]
private noncomputable def box284 : List (Fin 30) := [3,12,13,15,17,24,26]
private noncomputable def box285 : List (Fin 30) := [9,10,12,15,17,21,25]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(120,box19),(2070,box273),(390,box274),(30,box275),(30,box276),(30,box277),(60,box278),(30,box279),(1980,box18),(120,box280),(1980,box17),(390,box281),(900,box282),(300,box283),(30,box284),(540,box285)] [] 2100
private theorem checked50 : leaf50.checkCount tally 6 475020 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box286 : List (Fin 30) := [1,3,5,7,15,26,29]
private noncomputable def pos51 := box286 :: pos49
private noncomputable def neg51 := box286 :: neg0
private noncomputable def mask51 : Nat := unionDigits% 30 1 1 seedMask [1,9,11,13,16,19,22] [0,5,10,14,17,22,29] [3,7,9,13,15,18,21] [5,6,9,11,13,17,21] [2,5,9,11,15,22,25] [1,4,7,12,19,25,26] [2,3,5,7,19,22,29] [1,3,5,7,15,26,29]
private theorem cached51 : fullMask 1 box286 ||| mask49 = mask51 := by decide +kernel
private theorem eq51 : fullUnion 1 pos51 = mask51 := (congrArg (fun a => fullMask 1 box286 ||| a) eq49).trans cached51
private noncomputable def box287 : List (Fin 30) := [5,11,13,14,19,21,25]
private noncomputable def box288 : List (Fin 30) := [4,8,10,13,20,21,28]
private noncomputable def box289 : List (Fin 30) := [4,8,11,17,20,22,25]
private noncomputable def box290 : List (Fin 30) := [2,7,13,15,20,22,28]
private noncomputable def box291 : List (Fin 30) := [2,11,13,18,19,21,27]
private noncomputable def box292 : List (Fin 30) := [2,11,12,16,19,22,27]
private noncomputable def box293 : List (Fin 30) := [2,10,11,17,18,22,28]
private noncomputable def box294 : List (Fin 30) := [2,9,12,17,19,22,27]
private noncomputable def box295 : List (Fin 30) := [2,11,12,14,19,22,28]
private noncomputable def box296 : List (Fin 30) := [4,10,13,17,19,22,24]
private noncomputable def box297 : List (Fin 30) := [2,8,11,13,19,25,28]
private noncomputable def box298 : List (Fin 30) := [2,10,13,17,21,24,25]
private noncomputable def box299 : List (Fin 30) := [4,9,12,16,20,21,25]
private noncomputable def box300 : List (Fin 30) := [2,9,13,18,21,22,26]
private noncomputable def box301 : List (Fin 30) := [4,9,11,17,18,23,25]
private noncomputable def box302 : List (Fin 30) := [6,8,11,14,19,23,25]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(1110,box286),(600,box18),(690,box17),(90,box287),(30,box288),(90,box289),(90,box290),(60,box291),(30,box292),(120,box293),(360,box294),(60,box295),(270,box296),(60,box297),(90,box298),(420,box299),(90,box300),(180,box301),(270,box302)] [(150,box6),(60,box29)] 1050
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box303 : List (Fin 30) := [1,5,11,14,19,20,25]
private noncomputable def pos53 := box303 :: pos51
private noncomputable def neg53 := box303 :: neg0
private noncomputable def mask53 := fullMask 1 box303 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box303 ||| a) eq51
private noncomputable def box304 : List (Fin 30) := [3,8,10,13,18,22,29]
private noncomputable def box305 : List (Fin 30) := [3,6,9,13,17,26,29]
private noncomputable def box306 : List (Fin 30) := [3,8,10,17,19,24,26]
private noncomputable def box307 : List (Fin 30) := [6,9,10,13,17,22,27]
private noncomputable def box308 : List (Fin 30) := [3,9,10,11,17,26,29]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(210,box19),(420,box303),(150,box18),(60,box304),(90,box305),(30,box306),(60,box307),(30,box308),(30,box17)] [(180,box6)] 210
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box309 : List (Fin 30) := [0,10,13,18,19,22,25]
private noncomputable def pos55 := box309 :: pos53
private noncomputable def neg55 := box309 :: neg0
private noncomputable def mask55 := fullMask 1 box309 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box309 ||| a) eq53
private noncomputable def box310 : List (Fin 30) := [2,3,9,11,14,21,29]
private noncomputable def pos56 := box310 :: pos53
private noncomputable def neg56 := box310 :: neg55
private noncomputable def mask56 := fullMask 1 box310 ||| mask53
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box310 ||| a) eq53
private noncomputable def box311 : List (Fin 30) := [5,8,10,17,18,20,27]
private noncomputable def box312 : List (Fin 30) := [4,6,10,16,20,24,26]
private noncomputable def box313 : List (Fin 30) := [4,6,13,15,19,23,26]
private noncomputable def box314 : List (Fin 30) := [5,7,13,16,17,22,26]
private noncomputable def box315 : List (Fin 30) := [5,6,12,17,19,22,26]
private noncomputable def box316 : List (Fin 30) := [5,7,10,13,20,22,27]
private noncomputable def box317 : List (Fin 30) := [5,8,12,17,18,20,26]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(150,box19),(210,box310),(150,box18),(60,box309),(30,box311),(30,box312),(30,box313),(30,box314),(90,box315),(60,box17),(30,box316),(30,box317)] [] 210
private theorem checked57 : leaf57.checkCount tally 6 475020 mask53 pos53 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos53 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq53 checked57
private noncomputable def box318 : List (Fin 30) := [3,5,8,11,12,20,27]
private noncomputable def pos58 := box318 :: pos56
private noncomputable def neg58 := box318 :: neg55
private noncomputable def mask58 := fullMask 1 box318 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box318 ||| a) eq56
private noncomputable def box319 : List (Fin 30) := [2,9,15,16,20,22,26]
private noncomputable def box320 : List (Fin 30) := [2,6,9,17,20,24,28]
private noncomputable def box321 : List (Fin 30) := [2,8,14,17,19,23,26]
private noncomputable def box322 : List (Fin 30) := [1,7,14,17,18,24,29]
private noncomputable def box323 : List (Fin 30) := [2,6,11,16,17,24,29]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(150,box19),(270,box318),(150,box309),(60,box319),(30,box320),(60,box17),(60,box321),(60,box322),(60,box323)] [] 210
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box324 : List (Fin 30) := [0,1,7,14,22,27,29]
private noncomputable def pos60 := box324 :: pos58
private noncomputable def neg60 := box324 :: neg55
private noncomputable def mask60 := fullMask 1 box324 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box324 ||| a) eq58
private noncomputable def box325 : List (Fin 30) := [3,8,11,12,16,19,25]
private noncomputable def pos61 := box325 :: pos58
private noncomputable def neg61 := box325 :: neg60
private noncomputable def mask61 := fullMask 1 box325 ||| mask58
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box325 ||| a) eq58
private noncomputable def box326 : List (Fin 30) := [2,6,13,18,21,24,26]
private noncomputable def box327 : List (Fin 30) := [2,6,15,18,20,24,26]
private noncomputable def box328 : List (Fin 30) := [2,5,10,16,21,24,28]
private noncomputable def box329 : List (Fin 30) := [5,6,13,16,20,21,26]
private noncomputable def box330 : List (Fin 30) := [5,7,12,15,18,21,26]
private noncomputable def box331 : List (Fin 30) := [2,8,10,18,21,24,26]
private noncomputable def box332 : List (Fin 30) := [2,9,14,15,20,23,26]
private noncomputable def box333 : List (Fin 30) := [5,6,10,16,19,23,26]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(210,box324),(330,box325),(30,box326),(30,box327),(60,box328),(90,box19),(60,box17),(30,box329),(60,box330),(30,box331),(60,box332),(60,box333)] [(150,box6)] 210
private theorem checked62 : leaf62.checkCount tally 6 475020 mask58 pos58 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos58 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq58 checked62
private noncomputable def box334 : List (Fin 30) := [2,5,9,11,16,21,28]
private noncomputable def pos63 := box334 :: pos61
private noncomputable def neg63 := box334 :: neg60
private noncomputable def mask63 := fullMask 1 box334 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box334 ||| a) eq61
private noncomputable def box335 : List (Fin 30) := [2,6,10,19,20,23,27]
private noncomputable def box336 : List (Fin 30) := [4,8,13,14,18,24,25]
private noncomputable def box337 : List (Fin 30) := [4,8,13,17,18,20,26]
private noncomputable def box338 : List (Fin 30) := [6,8,12,16,19,20,25]
private noncomputable def box339 : List (Fin 30) := [4,7,12,17,20,23,24]
private noncomputable def box340 : List (Fin 30) := [3,7,12,15,19,23,26]
private noncomputable def box341 : List (Fin 30) := [3,7,12,14,20,24,26]
private noncomputable def box342 : List (Fin 30) := [4,6,11,13,18,24,27]
private noncomputable def box343 : List (Fin 30) := [4,6,14,15,20,23,25]
private noncomputable def box344 : List (Fin 30) := [4,8,14,15,19,23,24]
private noncomputable def box345 : List (Fin 30) := [4,6,9,16,20,24,26]
private noncomputable def box346 : List (Fin 30) := [3,6,12,17,19,23,26]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(60,box335),(1680,box324),(2550,box334),(870,box309),(330,box336),(540,box337),(330,box338),(150,box339),(420,box340),(150,box341),(150,box342),(120,box17),(360,box343),(180,box344),(180,box345),(600,box346)] [(570,box11)] 1890
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box347 : List (Fin 30) := [6,9,10,13,16,17,21]
private noncomputable def pos65 := box347 :: pos63
private noncomputable def neg65 := box347 :: neg60
private noncomputable def mask65 := fullMask 1 box347 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box347 ||| a) eq63
private noncomputable def box348 : List (Fin 30) := [3,5,11,18,20,24,26]
private noncomputable def box349 : List (Fin 30) := [3,4,11,15,19,25,28]
private noncomputable def box350 : List (Fin 30) := [3,4,9,18,19,25,28]
private noncomputable def box351 : List (Fin 30) := [2,4,12,13,19,26,29]
private noncomputable def box352 : List (Fin 30) := [2,4,12,17,19,23,29]
private noncomputable def box353 : List (Fin 30) := [3,4,12,16,19,24,28]
private noncomputable def box354 : List (Fin 30) := [2,4,10,15,20,26,28]
private noncomputable def box355 : List (Fin 30) := [2,11,12,18,19,23,25]
private noncomputable def box356 : List (Fin 30) := [2,5,12,15,19,24,28]
private noncomputable def box357 : List (Fin 30) := [2,5,11,18,19,25,27]
private noncomputable def box358 : List (Fin 30) := [3,7,8,12,19,24,29]
private noncomputable def box359 : List (Fin 30) := [3,8,12,15,20,23,25]
private noncomputable def box360 : List (Fin 30) := [4,8,11,12,18,23,27]
private noncomputable def box361 : List (Fin 30) := [2,6,12,17,20,24,26]
private noncomputable def box362 : List (Fin 30) := [3,8,12,14,19,23,26]
private noncomputable def box363 : List (Fin 30) := [2,8,12,17,20,22,26]
private noncomputable def box364 : List (Fin 30) := [2,4,11,12,24,25,29]
private noncomputable def box365 : List (Fin 30) := [2,4,10,14,20,25,29]
private noncomputable def box366 : List (Fin 30) := [2,3,12,18,21,25,28]
private noncomputable def box367 : List (Fin 30) := [2,4,12,18,21,24,27]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(4440,box324),(3510,box348),(5610,box347),(3480,box19),(330,box349),(60,box350),(60,box351),(390,box352),(300,box353),(30,box354),(150,box355),(1440,box356),(720,box357),(270,box358),(390,box359),(480,box360),(60,box361),(780,box362),(1230,box363),(60,box364),(450,box365),(30,box366),(30,box367)] [] 5670
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box368 : List (Fin 30) := [4,5,8,12,18,23,24]
private noncomputable def pos67 := box368 :: pos65
private noncomputable def neg67 := box368 :: neg60
private noncomputable def mask67 := fullMask 1 box368 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box368 ||| a) eq65
private noncomputable def box369 : List (Fin 30) := [2,8,9,15,17,25,28]
private noncomputable def box370 : List (Fin 30) := [3,6,16,17,19,21,26]
private noncomputable def box371 : List (Fin 30) := [6,9,12,16,17,20,25]
private noncomputable def box372 : List (Fin 30) := [6,9,13,15,17,20,25]
private noncomputable def box373 : List (Fin 30) := [3,9,11,15,20,21,26]
private noncomputable def box374 : List (Fin 30) := [3,9,11,16,19,21,26]
private noncomputable def box375 : List (Fin 30) := [3,10,13,16,17,21,26]
private noncomputable def box376 : List (Fin 30) := [2,6,11,16,17,24,28]
private noncomputable def box377 : List (Fin 30) := [2,10,13,15,19,20,28]
private noncomputable def box378 : List (Fin 30) := [2,6,10,13,19,25,28]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(210,box324),(210,box368),(30,box369),(30,box370),(30,box371),(30,box372),(90,box373),(60,box374),(30,box375),(60,box376),(60,box377),(60,box378)] [] 210
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box379 : List (Fin 30) := [3,6,10,13,18,20,26]
private noncomputable def pos69 := box379 :: pos67
private noncomputable def neg69 := box379 :: neg60
private noncomputable def mask69 : Nat := unionDigits% 30 1 1 mask51 [1,5,11,14,19,20,25] [2,3,9,11,14,21,29] [3,5,8,11,12,20,27] [3,8,11,12,16,19,25] [2,5,9,11,16,21,28] [6,9,10,13,16,17,21] [4,5,8,12,18,23,24] [3,6,10,13,18,20,26]
private theorem cached69 : fullMask 1 box379 ||| mask67 = mask69 := by decide +kernel
private theorem eq69 : fullUnion 1 pos69 = mask69 := (congrArg (fun a => fullMask 1 box379 ||| a) eq67).trans cached69
private noncomputable def box380 : List (Fin 30) := [4,7,9,12,17,24,28]
private noncomputable def box381 : List (Fin 30) := [4,8,12,15,17,23,25]
private noncomputable def box382 : List (Fin 30) := [2,5,11,16,19,23,28]
private noncomputable def box383 : List (Fin 30) := [5,8,11,15,18,21,25]
private noncomputable def box384 : List (Fin 30) := [4,9,12,16,19,21,24]
private noncomputable def box385 : List (Fin 30) := [2,4,9,16,21,24,28]
private noncomputable def box386 : List (Fin 30) := [2,10,11,17,21,22,25]
private noncomputable def box387 : List (Fin 30) := [2,8,9,15,17,24,28]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(210,box324),(210,box379),(30,box380),(120,box381),(90,box382),(60,box383),(60,box384),(60,box385),(30,box386),(30,box387)] [] 210
private theorem checked70 : leaf70.checkCount tally 6 475020 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box388 : List (Fin 30) := [2,6,8,11,13,25,28]
private noncomputable def pos71 := box388 :: pos69
private noncomputable def neg71 := box388 :: neg60
private noncomputable def mask71 := fullMask 1 box388 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box388 ||| a) eq69
private noncomputable def box389 : List (Fin 30) := [5,8,10,14,17,19,28]
private noncomputable def box390 : List (Fin 30) := [4,9,10,18,19,20,26]
private noncomputable def box391 : List (Fin 30) := [3,10,13,16,17,21,25]
private noncomputable def box392 : List (Fin 30) := [3,8,14,16,17,21,26]
private noncomputable def box393 : List (Fin 30) := [5,6,9,15,19,23,26]
private noncomputable def box394 : List (Fin 30) := [3,6,12,15,19,23,26]
private noncomputable def box395 : List (Fin 30) := [4,6,12,15,17,23,26]
private noncomputable def box396 : List (Fin 30) := [4,6,12,16,19,21,26]
private noncomputable def box397 : List (Fin 30) := [3,9,12,17,19,21,24]
private noncomputable def box398 : List (Fin 30) := [4,9,12,15,18,21,24]
private noncomputable def box399 : List (Fin 30) := [3,5,13,15,20,23,26]
private noncomputable def box400 : List (Fin 30) := [3,5,12,15,18,23,27]
private noncomputable def box401 : List (Fin 30) := [2,5,9,15,20,23,28]
private noncomputable def box402 : List (Fin 30) := [3,5,11,16,20,23,26]
private noncomputable def box403 : List (Fin 30) := [3,5,9,16,18,23,28]
private noncomputable def box404 : List (Fin 30) := [1,5,10,17,19,23,29]
private noncomputable def box405 : List (Fin 30) := [4,8,14,16,19,20,24]
private noncomputable def box406 : List (Fin 30) := [2,5,13,17,19,24,26]
private noncomputable def box407 : List (Fin 30) := [5,6,10,16,18,22,26]
private noncomputable def box408 : List (Fin 30) := [2,7,10,16,20,23,26]
private noncomputable def box409 : List (Fin 30) := [2,5,10,15,17,25,28]
private noncomputable def box410 : List (Fin 30) := [2,4,10,17,19,26,27]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(107640,box324),(6090,box389),(21000,box390),(23070,box391),(2520,box392),(150,box393),(990,box394),(7200,box395),(11430,box396),(86760,box388),(30480,box397),(59130,box398),(7170,box399),(12420,box400),(5760,box401),(39870,box402),(10110,box403),(18990,box404),(26280,box405),(3180,box406),(12540,box407),(18990,box408),(10350,box409),(1590,box410),(6450,box309),(4980,box18),(7560,box17)] [] 126630
private theorem checked72 : leaf72.checkCount tally 6 475020 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box411 : List (Fin 30) := [2,8,11,16,19,21,25]
private noncomputable def pos73 := box411 :: pos71
private noncomputable def neg73 := box411 :: neg60
private noncomputable def mask73 := fullMask 1 box411 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box411 ||| a) eq71
private noncomputable def box412 : List (Fin 30) := [4,6,10,15,20,22,25]
private noncomputable def box413 : List (Fin 30) := [3,5,10,12,18,25,28]
private noncomputable def box414 : List (Fin 30) := [4,8,10,13,17,20,28]
private noncomputable def box415 : List (Fin 30) := [4,8,11,16,18,21,24]
private noncomputable def box416 : List (Fin 30) := [4,5,9,12,20,23,28]
private noncomputable def box417 : List (Fin 30) := [4,7,9,15,17,23,26]
private noncomputable def box418 : List (Fin 30) := [1,4,9,15,23,24,28]
private noncomputable def box419 : List (Fin 30) := [2,5,9,15,20,24,27]
private noncomputable def box420 : List (Fin 30) := [2,6,10,13,18,24,28]
private noncomputable def box421 : List (Fin 30) := [3,6,12,13,17,24,27]
private noncomputable def box422 : List (Fin 30) := [3,5,12,17,18,23,26]
private noncomputable def box423 : List (Fin 30) := [3,8,12,15,17,21,26]
private noncomputable def box424 : List (Fin 30) := [1,4,9,13,19,26,29]
private noncomputable def box425 : List (Fin 30) := [3,5,9,13,19,24,28]
private noncomputable def box426 : List (Fin 30) := [3,6,9,12,17,23,29]
private noncomputable def box427 : List (Fin 30) := [4,9,13,15,18,21,23]
private noncomputable def box428 : List (Fin 30) := [4,7,12,16,18,21,24]
private noncomputable def box429 : List (Fin 30) := [5,6,10,13,17,21,28]
private noncomputable def box430 : List (Fin 30) := [3,5,11,13,17,24,28]
private noncomputable def box431 : List (Fin 30) := [3,9,12,16,18,21,24]
private noncomputable def box432 : List (Fin 30) := [5,10,12,15,18,19,24]
private noncomputable def box433 : List (Fin 30) := [5,9,11,16,17,20,24]
private noncomputable def box434 : List (Fin 30) := [5,7,10,13,17,23,26]
private noncomputable def box435 : List (Fin 30) := [3,6,12,15,18,23,26]
private noncomputable def box436 : List (Fin 30) := [4,6,10,13,16,23,28]
private noncomputable def box437 : List (Fin 30) := [3,5,11,16,19,23,26]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(39210,box324),(9300,box412),(9300,box17),(6150,box413),(33060,box411),(8100,box414),(990,box415),(6960,box416),(5880,box417),(330,box418),(5190,box419),(10260,box420),(4110,box421),(8130,box422),(6360,box423),(8970,box424),(3420,box425),(330,box426),(6510,box427),(270,box428),(60,box429),(2730,box430),(1260,box431),(990,box432),(9660,box433),(3150,box434),(13950,box435),(1200,box436),(2070,box437)] [] 48510
private theorem checked74 : leaf74.checkCount tally 6 475020 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box438 : List (Fin 30) := [1,5,10,16,17,23,27]
private noncomputable def box439 : List (Fin 30) := [1,5,10,14,18,23,27]
private noncomputable def box440 : List (Fin 30) := [1,5,10,13,17,25,27]
private noncomputable def box441 : List (Fin 30) := [1,5,10,12,20,22,28]
private noncomputable def box442 : List (Fin 30) := [2,5,13,14,17,21,27]
private noncomputable def box443 : List (Fin 30) := [3,8,13,15,16,21,24]
private noncomputable def box444 : List (Fin 30) := [3,8,14,15,18,20,22]
private noncomputable def box445 : List (Fin 30) := [3,9,10,14,16,22,25]
private noncomputable def box446 : List (Fin 30) := [3,9,10,16,18,19,26]
private noncomputable def box447 : List (Fin 30) := [3,7,12,15,18,20,25]
private noncomputable def box448 : List (Fin 30) := [0,4,6,9,23,26,29]
private noncomputable def box449 : List (Fin 30) := [0,2,4,13,23,28,29]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(300,box438),(420,box439),(210,box440),(240,box441),(60,box442),(120,box443),(330,box444),(30,box445),(450,box446),(600,box447),(390,box448),(450,box449)] [] 840
private theorem checked75 : leaf75.checkCount tally 6 475020 mask73 pos73 neg60 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq73 checked75
private theorem ok73 : SignCertificate.Excludes 29 6 pos71 neg60 := SignCertificate.splitExcludes box411 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 29 6 pos69 neg60 := SignCertificate.splitExcludes box388 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg60 := SignCertificate.splitExcludes box379 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg60 := SignCertificate.splitExcludes box368 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg60 := SignCertificate.splitExcludes box347 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg60 := SignCertificate.splitExcludes box334 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.splitExcludes box325 (by decide) ok63 ok62
private noncomputable def box450 : List (Fin 30) := [1,5,6,10,14,24,29]
private noncomputable def pos76 := box450 :: pos60
private noncomputable def neg76 := box450 :: neg55
private noncomputable def mask76 := fullMask 1 box450 ||| mask60
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box450 ||| a) eq60
private noncomputable def box451 : List (Fin 30) := [4,7,12,18,19,21,25]
private noncomputable def box452 : List (Fin 30) := [3,6,13,16,20,22,26]
private noncomputable def box453 : List (Fin 30) := [4,8,9,13,20,21,28]
private noncomputable def box454 : List (Fin 30) := [3,10,12,13,17,21,28]
private noncomputable def box455 : List (Fin 30) := [2,9,11,15,20,21,28]
private noncomputable def box456 : List (Fin 30) := [4,7,11,16,19,20,27]
private noncomputable def box457 : List (Fin 30) := [3,9,11,17,19,20,27]
private noncomputable def box458 : List (Fin 30) := [2,9,12,16,21,22,26]
private noncomputable def box459 : List (Fin 30) := [2,8,12,17,21,22,26]
private noncomputable def box460 : List (Fin 30) := [3,8,13,16,18,21,26]
private noncomputable def box461 : List (Fin 30) := [2,7,13,15,18,22,28]
private noncomputable def box462 : List (Fin 30) := [2,7,13,17,19,22,27]
private noncomputable def box463 : List (Fin 30) := [4,11,12,15,17,20,26]
private noncomputable def box464 : List (Fin 30) := [2,9,13,17,19,20,28]
private noncomputable def box465 : List (Fin 30) := [3,8,12,14,19,20,28]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(34410,box450),(480,box451),(23850,box19),(990,box452),(9060,box309),(9540,box18),(3630,box453),(120,box454),(750,box455),(420,box456),(18030,box457),(10740,box458),(5970,box459),(11700,box460),(2250,box461),(5400,box462),(5010,box463),(240,box464),(2550,box465)] [(1020,box29),(1020,box6)] 33390
private theorem checked77 : leaf77.checkCount tally 6 475020 mask60 pos60 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos60 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq60 checked77
private noncomputable def box466 : List (Fin 30) := [3,5,11,14,17,19,22]
private noncomputable def pos78 := box466 :: pos76
private noncomputable def neg78 := box466 :: neg55
private noncomputable def mask78 := fullMask 1 box466 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box466 ||| a) eq76
private noncomputable def box467 : List (Fin 30) := [2,7,9,12,21,24,29]
private noncomputable def box468 : List (Fin 30) := [2,7,10,18,21,24,26]
private noncomputable def box469 : List (Fin 30) := [1,9,13,18,21,25,26]
private noncomputable def box470 : List (Fin 30) := [1,6,9,16,21,25,29]
private noncomputable def box471 : List (Fin 30) := [2,6,9,13,19,25,29]
private noncomputable def box472 : List (Fin 30) := [2,6,10,13,17,26,29]
private noncomputable def box473 : List (Fin 30) := [4,8,10,13,19,21,27]
private noncomputable def box474 : List (Fin 30) := [2,9,10,13,16,25,29]
private noncomputable def box475 : List (Fin 30) := [2,6,9,12,20,26,29]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(150,box19),(210,box466),(30,box467),(30,box468),(30,box469),(30,box470),(60,box17),(150,box18),(60,box471),(30,box472),(60,box473),(30,box474),(30,box475)] [] 210
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box476 : List (Fin 30) := [1,2,9,16,19,23,27]
private noncomputable def pos80 := box476 :: pos78
private noncomputable def neg80 := box476 :: neg55
private noncomputable def mask80 := fullMask 1 box476 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box476 ||| a) eq78
private noncomputable def box477 : List (Fin 30) := [5,7,11,13,17,24,26]
private noncomputable def box478 : List (Fin 30) := [3,8,11,13,16,22,29]
private noncomputable def box479 : List (Fin 30) := [5,8,12,15,17,21,25]
private noncomputable def box480 : List (Fin 30) := [4,6,12,17,20,22,25]
private noncomputable def box481 : List (Fin 30) := [5,8,11,13,18,21,26]
private noncomputable def box482 : List (Fin 30) := [4,6,10,13,18,21,29]
private noncomputable def box483 : List (Fin 30) := [3,8,12,15,18,22,26]
private noncomputable def box484 : List (Fin 30) := [4,8,11,14,17,22,26]
private noncomputable def box485 : List (Fin 30) := [3,5,12,14,19,22,29]
private noncomputable def box486 : List (Fin 30) := [3,7,10,12,19,22,29]
private noncomputable def box487 : List (Fin 30) := [3,7,11,14,17,21,29]
private noncomputable def box488 : List (Fin 30) := [5,7,12,15,17,21,26]
private noncomputable def box489 : List (Fin 30) := [3,5,11,12,18,25,29]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(210,box476),(120,box17),(90,box19),(30,box477),(30,box478),(30,box479),(30,box480),(60,box481),(60,box482),(60,box483),(30,box484),(30,box485),(30,box486),(30,box487),(30,box488),(30,box489)] [] 210
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box490 : List (Fin 30) := [2,6,11,13,17,19,24]
private noncomputable def pos82 := box490 :: pos80
private noncomputable def neg82 := box490 :: neg55
private noncomputable def mask82 : Nat := unionDigits% 30 1 1 mask51 [1,5,11,14,19,20,25] [2,3,9,11,14,21,29] [3,5,8,11,12,20,27] [0,1,7,14,22,27,29] [1,5,6,10,14,24,29] [3,5,11,14,17,19,22] [1,2,9,16,19,23,27] [2,6,11,13,17,19,24]
private theorem cached82 : fullMask 1 box490 ||| mask80 = mask82 := by decide +kernel
private theorem eq82 : fullUnion 1 pos82 = mask82 := (congrArg (fun a => fullMask 1 box490 ||| a) eq80).trans cached82
private noncomputable def box491 : List (Fin 30) := [1,5,9,16,20,27,29]
private noncomputable def box492 : List (Fin 30) := [1,5,10,14,21,27,29]
private noncomputable def box493 : List (Fin 30) := [4,8,10,15,19,22,25]
private noncomputable def box494 : List (Fin 30) := [3,7,10,16,21,22,26]
private noncomputable def box495 : List (Fin 30) := [1,8,12,17,21,22,28]
private noncomputable def box496 : List (Fin 30) := [4,8,9,11,18,22,29]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(330,box490),(180,box19),(30,box18),(90,box491),(90,box492),(30,box493),(90,box494),(30,box495),(30,box496)] [] 210
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box497 : List (Fin 30) := [1,2,8,12,16,26,29]
private noncomputable def pos84 := box497 :: pos82
private noncomputable def neg84 := box497 :: neg55
private noncomputable def mask84 := fullMask 1 box497 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box497 ||| a) eq82
private noncomputable def box498 : List (Fin 30) := [3,6,10,15,18,22,28]
private noncomputable def box499 : List (Fin 30) := [5,9,12,14,18,20,25]
private noncomputable def box500 : List (Fin 30) := [4,9,12,14,18,21,25]
private noncomputable def box501 : List (Fin 30) := [4,9,11,17,20,21,24]
private noncomputable def box502 : List (Fin 30) := [3,6,11,17,18,22,27]
private noncomputable def box503 : List (Fin 30) := [3,7,11,13,20,22,27]
private noncomputable def box504 : List (Fin 30) := [3,7,9,15,20,22,27]
private noncomputable def box505 : List (Fin 30) := [5,7,13,15,19,22,24]
private noncomputable def box506 : List (Fin 30) := [5,9,13,16,19,21,23]
private noncomputable def box507 : List (Fin 30) := [3,5,11,17,21,22,27]
private noncomputable def box508 : List (Fin 30) := [4,5,10,14,18,23,28]
private noncomputable def box509 : List (Fin 30) := [3,5,11,15,21,23,27]
private noncomputable def box510 : List (Fin 30) := [5,9,11,15,18,20,25]
private noncomputable def box511 : List (Fin 30) := [5,7,10,14,17,21,27]
private noncomputable def box512 : List (Fin 30) := [3,7,11,15,19,21,27]
private noncomputable def box513 : List (Fin 30) := [5,7,10,18,19,21,25]
private noncomputable def box514 : List (Fin 30) := [3,7,10,14,20,24,26]
private noncomputable def box515 : List (Fin 30) := [4,6,9,14,19,23,27]
private noncomputable def box516 : List (Fin 30) := [3,6,10,14,19,24,27]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(240,box498),(600,box499),(720,box500),(2760,box19),(5730,box497),(1110,box501),(1740,box502),(510,box503),(210,box504),(1230,box505),(2250,box17),(1290,box309),(1410,box506),(510,box507),(210,box508),(420,box509),(480,box510),(420,box511),(690,box512),(180,box513),(300,box514),(660,box515),(570,box516)] [(570,box6),(270,box324)] 5460
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box517 : List (Fin 30) := [3,7,10,11,13,18,26]
private noncomputable def pos86 := box517 :: pos84
private noncomputable def neg86 := box517 :: neg55
private noncomputable def mask86 := fullMask 1 box517 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box517 ||| a) eq84
private noncomputable def box518 : List (Fin 30) := [2,5,14,17,21,22,27]
private noncomputable def box519 : List (Fin 30) := [6,9,11,15,17,21,24]
private noncomputable def box520 : List (Fin 30) := [1,5,12,16,20,24,29]
private noncomputable def box521 : List (Fin 30) := [2,6,12,17,20,21,28]
private noncomputable def box522 : List (Fin 30) := [2,6,11,16,19,21,29]
private noncomputable def box523 : List (Fin 30) := [1,5,9,18,20,25,29]
private noncomputable def box524 : List (Fin 30) := [2,9,14,18,20,21,25]
private noncomputable def box525 : List (Fin 30) := [2,6,9,16,17,24,29]
private noncomputable def box526 : List (Fin 30) := [1,9,16,17,19,22,27]
private noncomputable def box527 : List (Fin 30) := [1,6,14,16,20,22,29]
private noncomputable def box528 : List (Fin 30) := [1,5,15,17,21,25,27]
private noncomputable def box529 : List (Fin 30) := [2,9,12,17,21,22,25]
private noncomputable def box530 : List (Fin 30) := [2,5,9,19,21,24,27]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(210,box518),(90,box519),(990,box517),(150,box18),(60,box309),(690,box19),(150,box520),(30,box521),(30,box522),(90,box523),(30,box524),(150,box525),(90,box526),(420,box527),(120,box17),(60,box528),(60,box529),(330,box530)] [(150,box6)] 840
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box531 : List (Fin 30) := [1,6,10,14,17,22,26]
private noncomputable def pos88 := box531 :: pos86
private noncomputable def neg88 := box531 :: neg55
private noncomputable def mask88 := fullMask 1 box531 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box531 ||| a) eq86
private noncomputable def box532 : List (Fin 30) := [3,4,9,12,21,25,29]
private noncomputable def box533 : List (Fin 30) := [4,7,10,16,18,20,27]
private noncomputable def box534 : List (Fin 30) := [2,4,8,18,20,24,29]
private noncomputable def box535 : List (Fin 30) := [2,4,9,17,20,25,28]
private noncomputable def box536 : List (Fin 30) := [3,8,13,19,20,21,24]
private noncomputable def box537 : List (Fin 30) := [5,7,9,12,18,20,29]
private noncomputable def box538 : List (Fin 30) := [2,5,9,13,20,24,29]
private noncomputable def box539 : List (Fin 30) := [2,7,11,15,18,21,29]
private noncomputable def box540 : List (Fin 30) := [2,8,12,16,19,21,27]
private noncomputable def box541 : List (Fin 30) := [3,10,12,15,19,21,25]
private noncomputable def box542 : List (Fin 30) := [3,8,11,13,16,21,29]
private noncomputable def box543 : List (Fin 30) := [2,8,11,12,18,24,28]
private noncomputable def box544 : List (Fin 30) := [4,9,11,13,18,19,28]
private noncomputable def box545 : List (Fin 30) := [3,5,10,11,19,25,29]
private noncomputable def box546 : List (Fin 30) := [3,5,11,16,18,24,27]
private noncomputable def box547 : List (Fin 30) := [3,5,11,17,20,21,28]
private noncomputable def box548 : List (Fin 30) := [3,5,8,16,19,24,28]
private noncomputable def box549 : List (Fin 30) := [3,5,9,13,19,25,28]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(120,box532),(930,box19),(540,box18),(1470,box531),(60,box533),(60,box534),(90,box535),(180,box536),(150,box537),(870,box538),(30,box539),(360,box540),(240,box541),(180,box542),(300,box512),(60,box543),(210,box544),(60,box545),(210,box546),(60,box547),(90,box548),(30,box549)] [] 1470
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box550 : List (Fin 30) := [1,7,9,12,15,19,29]
private noncomputable def pos90 := box550 :: pos88
private noncomputable def neg90 := box550 :: neg55
private noncomputable def mask90 := fullMask 1 box550 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box550 ||| a) eq88
private noncomputable def box551 : List (Fin 30) := [2,5,9,16,22,24,27]
private noncomputable def box552 : List (Fin 30) := [4,8,10,13,18,22,26]
private noncomputable def box553 : List (Fin 30) := [3,8,11,16,18,21,26]
private noncomputable def box554 : List (Fin 30) := [3,6,11,16,20,22,26]
private noncomputable def box555 : List (Fin 30) := [2,8,11,14,17,25,27]
private noncomputable def box556 : List (Fin 30) := [2,6,10,17,21,24,26]
private noncomputable def box557 : List (Fin 30) := [2,4,13,17,20,24,27]
private noncomputable def box558 : List (Fin 30) := [2,6,11,17,18,24,27]
private noncomputable def box559 : List (Fin 30) := [2,6,12,14,21,23,27]
private noncomputable def box560 : List (Fin 30) := [4,5,10,14,21,25,26]
private noncomputable def box561 : List (Fin 30) := [4,5,11,13,20,23,27]
private noncomputable def box562 : List (Fin 30) := [2,5,13,17,20,24,26]
private noncomputable def box563 : List (Fin 30) := [3,5,12,14,21,25,26]
private noncomputable def box564 : List (Fin 30) := [3,5,8,14,22,25,27]
private noncomputable def box565 : List (Fin 30) := [5,6,10,14,17,22,27]
private noncomputable def box566 : List (Fin 30) := [2,5,14,17,20,22,27]
private noncomputable def box567 : List (Fin 30) := [3,5,11,18,19,22,27]
private noncomputable def box568 : List (Fin 30) := [2,5,8,17,22,25,27]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(60,box551),(3570,box550),(540,box18),(1140,box17),(2430,box19),(330,box552),(1020,box309),(1080,box553),(1020,box554),(630,box555),(570,box556),(540,box557),(60,box558),(360,box559),(30,box560),(240,box561),(1200,box562),(900,box563),(30,box564),(420,box565),(60,box566),(540,box567),(90,box568)] [(1560,box6)] 3570
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box569 : List (Fin 30) := [1,5,7,13,18,22,29]
private noncomputable def pos92 := box569 :: pos90
private noncomputable def neg92 := box569 :: neg55
private noncomputable def mask92 := fullMask 1 box569 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box569 ||| a) eq90
private noncomputable def box570 : List (Fin 30) := [4,9,11,14,17,20,26]
private noncomputable def box571 : List (Fin 30) := [3,7,12,17,19,21,25]
private noncomputable def box572 : List (Fin 30) := [3,9,11,15,17,24,25]
private noncomputable def box573 : List (Fin 30) := [2,9,10,15,17,24,27]
private noncomputable def box574 : List (Fin 30) := [3,8,11,12,21,23,26]
private noncomputable def box575 : List (Fin 30) := [2,6,11,15,21,24,26]
private noncomputable def box576 : List (Fin 30) := [3,6,9,12,21,24,27]
private noncomputable def box577 : List (Fin 30) := [2,6,9,16,21,23,27]
private noncomputable def box578 : List (Fin 30) := [3,6,9,16,20,23,26]
private noncomputable def box579 : List (Fin 30) := [2,4,10,16,19,25,28]
private noncomputable def box580 : List (Fin 30) := [3,6,11,15,17,23,27]
private noncomputable def box581 : List (Fin 30) := [2,3,12,15,21,26,28]
private noncomputable def box582 : List (Fin 30) := [3,8,12,16,17,21,26]
private noncomputable def box583 : List (Fin 30) := [3,8,12,14,19,22,25]
private noncomputable def box584 : List (Fin 30) := [2,4,11,15,21,25,27]
private noncomputable def box585 : List (Fin 30) := [3,6,9,15,19,23,27]
private noncomputable def box586 : List (Fin 30) := [4,9,11,12,19,21,26]
private noncomputable def box587 : List (Fin 30) := [2,9,11,17,19,23,25]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(6600,box18),(9870,box17),(2010,box19),(6660,box570),(18480,box569),(2460,box571),(2160,box572),(3480,box573),(2100,box574),(2520,box575),(450,box576),(1110,box577),(2280,box578),(5130,box579),(180,box580),(1470,box581),(3360,box582),(1950,box583),(4590,box584),(2070,box585),(90,box586),(180,box587)] [] 18480
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box588 : List (Fin 30) := [1,8,13,16,17,20,24]
private noncomputable def pos94 := box588 :: pos92
private noncomputable def neg94 := box588 :: neg55
private noncomputable def mask94 := fullMask 1 box588 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box588 ||| a) eq92
private noncomputable def box589 : List (Fin 30) := [4,6,10,12,18,23,27]
private noncomputable def box590 : List (Fin 30) := [4,6,9,12,19,23,27]
private noncomputable def box591 : List (Fin 30) := [2,6,11,12,21,25,27]
private noncomputable def box592 : List (Fin 30) := [2,5,7,14,19,26,29]
private noncomputable def box593 : List (Fin 30) := [3,5,12,14,18,22,28]
private noncomputable def box594 : List (Fin 30) := [3,5,10,15,18,21,29]
private noncomputable def box595 : List (Fin 30) := [2,9,12,14,19,22,26]
private noncomputable def box596 : List (Fin 30) := [3,9,11,12,18,22,27]
private noncomputable def box597 : List (Fin 30) := [3,6,9,14,21,22,27]
private noncomputable def box598 : List (Fin 30) := [2,6,11,18,21,22,26]
private noncomputable def box599 : List (Fin 30) := [2,5,10,11,19,26,29]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(420,box588),(300,box19),(30,box589),(90,box590),(30,box591),(120,box592),(30,box593),(120,box594),(60,box595),(180,box596),(120,box17),(90,box597),(60,box598),(150,box599)] [] 420
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box600 : List (Fin 30) := [5,9,11,13,16,19,22]
private noncomputable def pos96 := box600 :: pos94
private noncomputable def neg96 := box600 :: neg55
private noncomputable def mask96 := fullMask 1 box600 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box600 ||| a) eq94
private noncomputable def box601 : List (Fin 30) := [1,4,7,17,21,26,29]
private noncomputable def box602 : List (Fin 30) := [2,6,8,17,19,24,27]
private noncomputable def box603 : List (Fin 30) := [2,6,11,14,18,24,27]
private noncomputable def box604 : List (Fin 30) := [1,3,12,14,21,26,29]
private noncomputable def box605 : List (Fin 30) := [4,7,10,13,17,20,27]
private noncomputable def box606 : List (Fin 30) := [2,3,10,14,20,25,29]
private noncomputable def box607 : List (Fin 30) := [2,6,9,12,18,24,29]
private noncomputable def box608 : List (Fin 30) := [3,8,10,15,18,21,26]
private noncomputable def box609 : List (Fin 30) := [1,3,8,18,22,25,29]
private noncomputable def box610 : List (Fin 30) := [3,6,10,17,19,21,26]
private noncomputable def box611 : List (Fin 30) := [2,5,10,17,18,24,27]
private noncomputable def box612 : List (Fin 30) := [2,8,12,15,20,21,26]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(60,box18),(30,box601),(150,box19),(60,box602),(180,box600),(30,box603),(60,box17),(90,box604),(30,box605),(30,box606),(30,box607),(30,box608),(30,box609),(30,box610),(30,box611),(30,box612)] [] 210
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box613 : List (Fin 30) := [1,8,10,15,22,23,26]
private noncomputable def box614 : List (Fin 30) := [1,8,10,14,17,23,29]
private noncomputable def box615 : List (Fin 30) := [1,8,10,13,19,23,28]
private noncomputable def box616 : List (Fin 30) := [2,7,11,14,22,23,24]
private noncomputable def box617 : List (Fin 30) := [1,5,6,16,22,25,28]
private noncomputable def box618 : List (Fin 30) := [3,4,6,10,21,27,28]
private noncomputable def box619 : List (Fin 30) := [0,5,11,14,21,25,29]
private noncomputable def box620 : List (Fin 30) := [0,7,10,15,20,26,28]
private noncomputable def box621 : List (Fin 30) := [5,8,12,14,15,19,26]
private noncomputable def box622 : List (Fin 30) := [6,7,9,13,15,21,26]
private noncomputable def box623 : List (Fin 30) := [2,4,12,16,20,24,25]
private noncomputable def box624 : List (Fin 30) := [3,4,12,16,18,22,26]
private noncomputable def box625 : List (Fin 30) := [3,4,8,16,19,25,26]
private noncomputable def box626 : List (Fin 30) := [3,4,11,16,19,22,26]
private noncomputable def box627 : List (Fin 30) := [2,5,8,17,18,21,29]
private noncomputable def box628 : List (Fin 30) := [2,7,9,11,18,22,29]
private noncomputable def box629 : List (Fin 30) := [2,4,9,13,18,23,29]
private noncomputable def box630 : List (Fin 30) := [3,5,11,13,17,22,27]
private noncomputable def box631 : List (Fin 30) := [1,5,7,13,19,27,29]
private noncomputable def box632 : List (Fin 30) := [1,9,12,14,19,22,27]
private noncomputable def box633 : List (Fin 30) := [2,9,12,15,19,21,24]
private noncomputable def box634 : List (Fin 30) := [3,5,9,15,18,21,27]
private noncomputable def box635 : List (Fin 30) := [3,7,9,15,19,21,25]
private noncomputable def box636 : List (Fin 30) := [1,9,14,15,18,21,27]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(3810,box613),(47820,box614),(19800,box615),(2130,box616),(44580,box617),(4830,box618),(17130,box619),(19920,box620),(67950,box17),(5160,box621),(39720,box622),(69210,box623),(7920,box624),(21480,box625),(22200,box626),(6930,box627),(29580,box628),(31440,box629),(41940,box630),(24180,box631),(52080,box18),(4920,box632),(17790,box633),(17160,box634),(41550,box635),(11970,box636)] [] 157080
private theorem checked98 : leaf98.checkCount tally 6 475020 mask96 pos96 neg55 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq96 checked98
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg55 := SignCertificate.splitExcludes box600 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg55 := SignCertificate.splitExcludes box588 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg55 := SignCertificate.splitExcludes box569 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg55 := SignCertificate.splitExcludes box550 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg55 := SignCertificate.splitExcludes box531 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg55 := SignCertificate.splitExcludes box517 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg55 := SignCertificate.splitExcludes box497 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg55 := SignCertificate.splitExcludes box490 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg55 := SignCertificate.splitExcludes box476 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg55 := SignCertificate.splitExcludes box466 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos60 neg55 := SignCertificate.splitExcludes box450 (by decide) ok78 ok77
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg55 := SignCertificate.splitExcludes box324 (by decide) ok76 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg55 := SignCertificate.splitExcludes box318 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.splitExcludes box310 (by decide) ok58 ok57
private noncomputable def box637 : List (Fin 30) := [1,2,4,13,17,26,29]
private noncomputable def pos99 := box637 :: pos55
private noncomputable def neg99 := box637 :: neg0
private noncomputable def mask99 := fullMask 1 box637 ||| mask55
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box637 ||| a) eq55
private noncomputable def box638 : List (Fin 30) := [5,9,12,15,19,22,24]
private noncomputable def box639 : List (Fin 30) := [8,9,11,15,20,21,24]
private noncomputable def box640 : List (Fin 30) := [6,10,11,16,17,21,25]
private noncomputable def box641 : List (Fin 30) := [5,8,11,12,18,22,27]
private noncomputable def box642 : List (Fin 30) := [3,7,11,14,19,21,28]
private noncomputable def box643 : List (Fin 30) := [3,7,9,14,20,22,28]
private noncomputable def box644 : List (Fin 30) := [3,6,10,14,21,23,27]
private noncomputable def box645 : List (Fin 30) := [3,7,10,14,19,23,27]
private noncomputable def box646 : List (Fin 30) := [3,6,9,17,20,23,27]
private noncomputable def box647 : List (Fin 30) := [3,7,11,17,21,24,25]
private noncomputable def box648 : List (Fin 30) := [3,7,11,16,22,24,25]
private noncomputable def box649 : List (Fin 30) := [6,8,11,14,18,22,25]
private noncomputable def box650 : List (Fin 30) := [3,8,12,17,21,22,25]
private noncomputable def box651 : List (Fin 30) := [5,8,12,15,18,21,25]
private noncomputable def box652 : List (Fin 30) := [5,7,9,12,21,23,27]
private noncomputable def box653 : List (Fin 30) := [5,8,11,16,19,21,25]
private noncomputable def box654 : List (Fin 30) := [5,7,12,16,20,21,25]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(2940,box637),(900,box638),(240,box19),(180,box639),(330,box640),(240,box641),(240,box642),(960,box643),(1500,box17),(330,box644),(1200,box18),(780,box645),(210,box646),(150,box647),(210,box648),(570,box649),(60,box650),(180,box651),(180,box652),(1020,box653),(180,box654)] [] 2940
private theorem checked100 : leaf100.checkCount tally 6 475020 mask55 pos55 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos55 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq55 checked100
private noncomputable def box655 : List (Fin 30) := [2,5,8,11,13,17,29]
private noncomputable def pos101 := box655 :: pos99
private noncomputable def neg101 := box655 :: neg0
private noncomputable def mask101 := fullMask 1 box655 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box655 ||| a) eq99
private noncomputable def box656 : List (Fin 30) := [3,10,14,17,20,22,24]
private noncomputable def box657 : List (Fin 30) := [3,10,12,15,19,21,26]
private noncomputable def box658 : List (Fin 30) := [3,6,13,16,21,22,26]
private noncomputable def box659 : List (Fin 30) := [3,9,15,16,20,21,25]
private noncomputable def box660 : List (Fin 30) := [3,9,10,18,19,22,26]
private noncomputable def box661 : List (Fin 30) := [1,7,12,18,21,25,27]
private noncomputable def box662 : List (Fin 30) := [4,6,10,18,20,22,26]
private noncomputable def box663 : List (Fin 30) := [1,7,13,18,21,24,27]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(150,box19),(210,box655),(30,box656),(30,box657),(60,box17),(150,box18),(90,box658),(30,box659),(30,box660),(30,box661),(60,box662),(30,box663)] [] 210
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box664 : List (Fin 30) := [1,3,7,11,16,23,29]
private noncomputable def pos103 := box664 :: pos101
private noncomputable def neg103 := box664 :: neg0
private noncomputable def mask103 := fullMask 1 box664 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box664 ||| a) eq101
private noncomputable def box665 : List (Fin 30) := [2,5,13,15,18,25,28]
private noncomputable def box666 : List (Fin 30) := [2,5,11,15,19,25,28]
private noncomputable def box667 : List (Fin 30) := [4,9,12,14,17,21,26]
private noncomputable def box668 : List (Fin 30) := [5,9,13,14,17,21,25]
private noncomputable def box669 : List (Fin 30) := [4,8,12,15,19,21,25]
private noncomputable def box670 : List (Fin 30) := [5,6,11,15,19,22,26]
private noncomputable def box671 : List (Fin 30) := [4,8,12,13,18,22,26]
private noncomputable def box672 : List (Fin 30) := [2,6,13,16,21,22,27]
private noncomputable def box673 : List (Fin 30) := [2,5,9,17,22,26,27]
private noncomputable def box674 : List (Fin 30) := [4,10,13,15,19,20,25]
private noncomputable def box675 : List (Fin 30) := [2,9,10,17,20,22,27]
private noncomputable def box676 : List (Fin 30) := [5,9,12,16,18,19,26]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(420,box664),(90,box18),(330,box17),(60,box665),(30,box666),(60,box667),(30,box668),(270,box669),(30,box670),(60,box671),(60,box672),(210,box673),(30,box674),(60,box675),(60,box676)] [] 420
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box677 : List (Fin 30) := [1,2,6,13,21,24,29]
private noncomputable def pos105 := box677 :: pos103
private noncomputable def neg105 := box677 :: neg0
private noncomputable def mask105 := fullMask 1 box677 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box677 ||| a) eq103
private noncomputable def box678 : List (Fin 30) := [4,9,10,13,19,22,26]
private noncomputable def box679 : List (Fin 30) := [5,9,10,16,18,19,27]
private noncomputable def box680 : List (Fin 30) := [5,10,12,14,18,20,25]
private noncomputable def box681 : List (Fin 30) := [5,9,10,15,18,20,26]
private noncomputable def box682 : List (Fin 30) := [3,8,11,15,18,22,26]
private noncomputable def box683 : List (Fin 30) := [3,7,11,16,19,22,26]
private noncomputable def box684 : List (Fin 30) := [3,7,10,14,17,22,28]
private noncomputable def box685 : List (Fin 30) := [3,8,11,14,17,22,27]
private noncomputable def box686 : List (Fin 30) := [5,9,12,14,17,20,26]
private noncomputable def box687 : List (Fin 30) := [4,8,10,12,17,22,28]
private noncomputable def box688 : List (Fin 30) := [3,9,11,15,19,20,27]
private noncomputable def box689 : List (Fin 30) := [4,8,11,15,17,19,28]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(300,box19),(120,box18),(30,box678),(420,box677),(90,box679),(120,box680),(90,box681),(90,box682),(90,box683),(30,box684),(120,box685),(120,box686),(60,box687),(90,box688),(30,box689)] [] 420
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box690 : List (Fin 30) := [3,6,9,13,16,19,24]
private noncomputable def pos107 := box690 :: pos105
private noncomputable def neg107 := box690 :: neg0
private noncomputable def mask107 := fullMask 1 box690 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box690 ||| a) eq105
private noncomputable def box691 : List (Fin 30) := [2,5,11,12,20,25,29]
private noncomputable def box692 : List (Fin 30) := [2,5,10,12,21,25,29]
private noncomputable def box693 : List (Fin 30) := [1,4,11,14,22,27,29]
private noncomputable def box694 : List (Fin 30) := [1,4,9,20,22,25,29]
private noncomputable def box695 : List (Fin 30) := [1,5,8,19,22,25,29]
private noncomputable def box696 : List (Fin 30) := [2,5,8,14,20,26,29]
private noncomputable def box697 : List (Fin 30) := [1,5,10,15,21,26,29]
private noncomputable def box698 : List (Fin 30) := [2,9,11,16,21,22,26]
private noncomputable def box699 : List (Fin 30) := [2,8,11,14,18,22,28]
private noncomputable def box700 : List (Fin 30) := [4,8,11,12,21,22,26]
private noncomputable def box701 : List (Fin 30) := [1,5,12,19,22,26,27]
private noncomputable def box702 : List (Fin 30) := [1,4,12,18,21,26,28]
private noncomputable def box703 : List (Fin 30) := [2,7,11,14,19,22,28]
private noncomputable def box704 : List (Fin 30) := [2,8,10,16,20,22,27]
private noncomputable def box705 : List (Fin 30) := [1,8,11,17,20,22,29]
private noncomputable def box706 : List (Fin 30) := [2,6,11,18,20,22,27]
private noncomputable def box707 : List (Fin 30) := [1,5,11,19,20,24,29]
private noncomputable def box708 : List (Fin 30) := [2,5,12,14,21,26,27]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(990,box18),(2370,box690),(120,box691),(90,box692),(180,box693),(90,box694),(60,box695),(900,box19),(30,box696),(990,box697),(180,box698),(510,box699),(60,box700),(60,box701),(180,box702),(300,box703),(60,box704),(180,box705),(210,box706),(150,box707),(390,box708)] [] 1890
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box709 : List (Fin 30) := [1,3,8,18,20,22,26]
private noncomputable def pos109 := box709 :: pos107
private noncomputable def neg109 := box709 :: neg0
private noncomputable def mask109 : Nat := unionDigits% 30 1 1 mask51 [1,5,11,14,19,20,25] [0,10,13,18,19,22,25] [1,2,4,13,17,26,29] [2,5,8,11,13,17,29] [1,3,7,11,16,23,29] [1,2,6,13,21,24,29] [3,6,9,13,16,19,24] [1,3,8,18,20,22,26]
private theorem cached109 : fullMask 1 box709 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box709 ||| a) eq107).trans cached109
private noncomputable def box710 : List (Fin 30) := [2,8,11,13,17,24,28]
private noncomputable def box711 : List (Fin 30) := [5,7,12,13,16,21,27]
private noncomputable def box712 : List (Fin 30) := [4,9,12,14,15,19,29]
private noncomputable def box713 : List (Fin 30) := [2,7,10,12,18,24,29]
private noncomputable def box714 : List (Fin 30) := [4,6,9,12,19,25,27]
private noncomputable def box715 : List (Fin 30) := [2,6,12,15,19,23,27]
private noncomputable def box716 : List (Fin 30) := [4,10,11,16,17,21,25]
private noncomputable def box717 : List (Fin 30) := [5,8,11,15,19,21,24]
private noncomputable def box718 : List (Fin 30) := [5,9,10,13,16,21,27]
private noncomputable def box719 : List (Fin 30) := [2,6,11,14,17,23,29]
private noncomputable def box720 : List (Fin 30) := [2,6,10,14,17,24,29]
private noncomputable def box721 : List (Fin 30) := [5,9,11,12,15,21,28]
private noncomputable def box722 : List (Fin 30) := [5,9,11,13,15,19,29]
private noncomputable def box723 : List (Fin 30) := [4,9,11,13,18,23,25]
private noncomputable def box724 : List (Fin 30) := [2,4,10,13,21,25,29]
private noncomputable def box725 : List (Fin 30) := [4,5,11,13,19,24,27]
private noncomputable def box726 : List (Fin 30) := [2,5,10,14,19,25,28]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(1590,box18),(1020,box17),(3060,box19),(5670,box709),(780,box710),(2550,box711),(330,box712),(60,box713),(540,box714),(390,box715),(1170,box716),(270,box717),(330,box718),(1350,box719),(2370,box720),(210,box721),(1440,box722),(180,box723),(120,box724),(270,box725),(600,box726)] [] 5670
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box727 : List (Fin 30) := [2,4,9,17,19,21,24]
private noncomputable def pos111 := box727 :: pos109
private noncomputable def neg111 := box727 :: neg0
private noncomputable def mask111 := fullMask 1 box727 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box727 ||| a) eq109
private noncomputable def box728 : List (Fin 30) := [1,6,8,14,21,26,29]
private noncomputable def box729 : List (Fin 30) := [3,6,11,13,18,22,28]
private noncomputable def box730 : List (Fin 30) := [3,6,12,13,16,22,29]
private noncomputable def box731 : List (Fin 30) := [6,9,11,13,15,20,27]
private noncomputable def box732 : List (Fin 30) := [3,8,11,13,17,22,27]
private noncomputable def box733 : List (Fin 30) := [1,8,11,13,18,25,29]
private noncomputable def box734 : List (Fin 30) := [3,5,11,13,15,26,29]
private noncomputable def box735 : List (Fin 30) := [1,7,10,15,22,26,27]
private noncomputable def box736 : List (Fin 30) := [1,7,10,14,18,26,29]
private noncomputable def box737 : List (Fin 30) := [5,7,10,13,18,22,26]
private noncomputable def box738 : List (Fin 30) := [5,8,11,13,16,22,26]
private noncomputable def box739 : List (Fin 30) := [3,7,11,14,20,22,26]
private noncomputable def box740 : List (Fin 30) := [5,7,10,12,15,21,29]
private noncomputable def box741 : List (Fin 30) := [1,8,12,15,20,22,29]
private noncomputable def box742 : List (Fin 30) := [3,7,10,13,19,22,27]
private noncomputable def box743 : List (Fin 30) := [1,5,11,15,20,25,29]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(30,box728),(630,box727),(210,box19),(390,box17),(420,box18),(30,box729),(150,box730),(30,box731),(60,box732),(30,box733),(210,box734),(60,box735),(90,box736),(60,box737),(60,box738),(120,box739),(30,box740),(30,box741),(60,box742),(60,box743)] [(60,box309)] 630
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box744 : List (Fin 30) := [3,7,9,11,16,19,26]
private noncomputable def pos113 := box744 :: pos111
private noncomputable def neg113 := box744 :: neg0
private noncomputable def mask113 := fullMask 1 box744 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box744 ||| a) eq111
private noncomputable def box745 : List (Fin 30) := [2,5,9,13,18,25,29]
private noncomputable def box746 : List (Fin 30) := [2,5,8,17,20,23,29]
private noncomputable def box747 : List (Fin 30) := [1,5,13,18,22,24,27]
private noncomputable def box748 : List (Fin 30) := [1,5,14,18,21,22,29]
private noncomputable def box749 : List (Fin 30) := [2,9,12,15,18,21,27]
private noncomputable def box750 : List (Fin 30) := [2,10,14,15,21,22,25]
private noncomputable def box751 : List (Fin 30) := [4,10,13,15,20,21,23]
private noncomputable def box752 : List (Fin 30) := [1,6,13,16,20,22,29]
private noncomputable def box753 : List (Fin 30) := [2,6,12,13,18,22,29]
private noncomputable def box754 : List (Fin 30) := [1,5,12,15,20,24,29]
private noncomputable def box755 : List (Fin 30) := [4,8,12,15,17,21,25]
private noncomputable def box756 : List (Fin 30) := [2,6,14,17,20,21,27]
private noncomputable def box757 : List (Fin 30) := [2,5,12,14,21,24,27]
private noncomputable def box758 : List (Fin 30) := [1,5,12,13,21,25,29]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(240,box745),(120,box746),(1140,box747),(150,box748),(3930,box744),(720,box18),(2250,box19),(1110,box17),(180,box749),(780,box750),(60,box751),(360,box752),(720,box753),(750,box754),(60,box755),(960,box756),(150,box757),(600,box758)] [(780,box6)] 3150
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box759 : List (Fin 30) := [1,2,8,16,19,25,29]
private noncomputable def pos115 := box759 :: pos113
private noncomputable def neg115 := box759 :: neg0
private noncomputable def mask115 := fullMask 1 box759 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box759 ||| a) eq113
private noncomputable def box760 : List (Fin 30) := [4,6,11,13,17,22,27]
private noncomputable def box761 : List (Fin 30) := [5,8,12,15,18,21,23]
private noncomputable def box762 : List (Fin 30) := [3,7,11,15,18,22,26]
private noncomputable def box763 : List (Fin 30) := [3,7,12,14,17,23,26]
private noncomputable def box764 : List (Fin 30) := [3,5,11,13,21,23,27]
private noncomputable def box765 : List (Fin 30) := [4,7,11,13,18,20,27]
private noncomputable def box766 : List (Fin 30) := [4,9,10,12,17,21,27]
private noncomputable def box767 : List (Fin 30) := [5,7,9,13,18,23,26]
private noncomputable def box768 : List (Fin 30) := [5,8,10,13,17,21,26]
private noncomputable def box769 : List (Fin 30) := [5,9,12,13,17,22,24]
private noncomputable def box770 : List (Fin 30) := [5,7,10,14,17,21,26]
private noncomputable def box771 : List (Fin 30) := [4,9,12,15,17,21,24]
private noncomputable def box772 : List (Fin 30) := [4,6,11,13,20,22,26]
private noncomputable def box773 : List (Fin 30) := [4,6,9,13,19,22,27]
private noncomputable def box774 : List (Fin 30) := [3,5,12,14,20,22,27]
private noncomputable def box775 : List (Fin 30) := [4,7,11,12,18,21,27]
private noncomputable def box776 : List (Fin 30) := [3,6,10,13,18,22,28]
private noncomputable def box777 : List (Fin 30) := [3,6,12,16,18,22,26]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(240,box19),(840,box759),(570,box17),(120,box760),(150,box761),(330,box762),(90,box763),(90,box18),(210,box764),(90,box765),(60,box766),(60,box767),(150,box768),(90,box769),(30,box770),(180,box771),(30,box772),(60,box773),(150,box774),(60,box775),(30,box776),(30,box777)] [(60,box6)] 840
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box778 : List (Fin 30) := [2,8,11,16,19,20,24]
private noncomputable def pos117 := box778 :: pos115
private noncomputable def neg117 := box778 :: neg0
private noncomputable def mask117 := fullMask 1 box778 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box778 ||| a) eq115
private noncomputable def box779 : List (Fin 30) := [5,7,9,15,17,21,26]
private noncomputable def box780 : List (Fin 30) := [5,8,10,12,17,21,26]
private noncomputable def box781 : List (Fin 30) := [3,5,12,14,18,22,27]
private noncomputable def box782 : List (Fin 30) := [3,6,12,13,17,22,27]
private noncomputable def box783 : List (Fin 30) := [1,5,10,14,18,26,29]
private noncomputable def box784 : List (Fin 30) := [1,4,9,14,21,26,29]
private noncomputable def box785 : List (Fin 30) := [2,7,9,14,18,21,29]
private noncomputable def box786 : List (Fin 30) := [1,6,10,16,21,22,29]
private noncomputable def box787 : List (Fin 30) := [1,5,9,15,20,25,29]
private noncomputable def box788 : List (Fin 30) := [1,6,9,13,21,26,28]
private noncomputable def box789 : List (Fin 30) := [3,5,9,15,18,21,29]
private noncomputable def box790 : List (Fin 30) := [1,9,12,17,19,22,27]
private noncomputable def box791 : List (Fin 30) := [1,6,9,11,21,26,29]
private noncomputable def box792 : List (Fin 30) := [3,7,9,13,19,22,27]
private noncomputable def box793 : List (Fin 30) := [4,9,10,13,18,21,25]
private noncomputable def box794 : List (Fin 30) := [3,9,11,14,17,21,26]
private noncomputable def box795 : List (Fin 30) := [2,5,9,12,21,23,29]
private noncomputable def box796 : List (Fin 30) := [2,9,12,14,17,21,27]
private noncomputable def box797 : List (Fin 30) := [5,9,10,13,18,21,24]
private noncomputable def box798 : List (Fin 30) := [4,6,10,13,17,21,27]
private noncomputable def box799 : List (Fin 30) := [3,6,10,14,21,22,26]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(90,box17),(1080,box778),(60,box779),(60,box780),(1020,box19),(150,box18),(120,box781),(750,box782),(660,box783),(90,box784),(60,box785),(150,box786),(120,box787),(150,box788),(60,box789),(60,box790),(30,box791),(120,box792),(120,box793),(150,box794),(90,box795),(30,box796),(90,box797),(30,box798),(60,box799)] [] 1260
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box800 : List (Fin 30) := [1,9,11,14,17,22,28]
private noncomputable def box801 : List (Fin 30) := [1,9,11,13,17,21,29]
private noncomputable def box802 : List (Fin 30) := [1,8,9,13,18,24,28]
private noncomputable def box803 : List (Fin 30) := [3,5,7,13,21,23,27]
private noncomputable def box804 : List (Fin 30) := [2,6,7,11,16,26,29]
private noncomputable def box805 : List (Fin 30) := [2,6,7,11,22,26,27]
private noncomputable def box806 : List (Fin 30) := [2,6,7,13,18,23,29]
private noncomputable def box807 : List (Fin 30) := [2,3,9,18,20,24,28]
private noncomputable def box808 : List (Fin 30) := [4,11,13,15,17,20,22]
private noncomputable def box809 : List (Fin 30) := [5,11,12,13,19,20,22]
private noncomputable def box810 : List (Fin 30) := [1,3,8,17,22,25,29]
private noncomputable def box811 : List (Fin 30) := [1,4,8,16,20,25,29]
private noncomputable def box812 : List (Fin 30) := [1,4,12,15,21,22,29]
private noncomputable def box813 : List (Fin 30) := [2,5,6,13,19,25,29]
private noncomputable def box814 : List (Fin 30) := [2,5,9,14,18,24,27]
private noncomputable def box815 : List (Fin 30) := [3,6,10,15,19,21,26]
private noncomputable def box816 : List (Fin 30) := [2,5,10,14,20,25,26]
private noncomputable def box817 : List (Fin 30) := [4,8,10,12,17,22,25]
private noncomputable def box818 : List (Fin 30) := [4,6,12,14,17,22,24]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(1170,box800),(1500,box801),(420,box802),(900,box803),(390,box804),(120,box805),(90,box806),(2430,box18),(840,box807),(270,box808),(540,box809),(240,box810),(1290,box811),(210,box812),(1410,box19),(1110,box813),(1380,box814),(990,box17),(2850,box815),(900,box816),(450,box817),(1200,box818)] [] 4830
private theorem checked119 : leaf119.checkCount tally 6 475020 mask117 pos117 neg0 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq117 checked119
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg0 := SignCertificate.splitExcludes box778 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg0 := SignCertificate.splitExcludes box759 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg0 := SignCertificate.splitExcludes box744 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg0 := SignCertificate.splitExcludes box727 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg0 := SignCertificate.splitExcludes box709 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg0 := SignCertificate.splitExcludes box690 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg0 := SignCertificate.splitExcludes box677 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg0 := SignCertificate.splitExcludes box664 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg0 := SignCertificate.splitExcludes box655 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos55 neg0 := SignCertificate.splitExcludes box637 (by decide) ok101 ok100
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg0 := SignCertificate.splitExcludes box309 (by decide) ok99 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg0 := SignCertificate.splitExcludes box303 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg0 := SignCertificate.splitExcludes box286 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos47 neg0 := SignCertificate.splitExcludes box273 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg0 := SignCertificate.splitExcludes box263 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg0 := SignCertificate.splitExcludes box258 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg0 := SignCertificate.splitExcludes box250 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box244 (by decide) ok43 ok42
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box29 (by decide) ok41 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box20 (by decide) ok3 ok2
private noncomputable def box819 : List (Fin 30) := [1,6,9,13,16,21,23]
private noncomputable def pos120 := box819 :: pos0
private noncomputable def neg120 := box819 :: seedNeg
private noncomputable def mask120 := fullMask 1 box819 ||| mask0
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box819 ||| a) eq0
private noncomputable def box820 : List (Fin 30) := [3,5,10,12,19,27,29]
private noncomputable def box821 : List (Fin 30) := [2,4,10,17,20,26,29]
private noncomputable def box822 : List (Fin 30) := [3,4,10,16,19,26,29]
private noncomputable def box823 : List (Fin 30) := [2,5,11,21,22,26,27]
private noncomputable def box824 : List (Fin 30) := [3,5,11,15,19,25,28]
private noncomputable def box825 : List (Fin 30) := [3,5,8,15,19,26,29]
private noncomputable def box826 : List (Fin 30) := [2,4,12,15,22,25,29]
private noncomputable def box827 : List (Fin 30) := [3,4,12,13,21,26,29]
private noncomputable def box828 : List (Fin 30) := [4,5,11,15,20,26,27]
private noncomputable def box829 : List (Fin 30) := [2,4,12,19,21,27,28]
private noncomputable def box830 : List (Fin 30) := [3,4,11,18,20,27,28]
private noncomputable def box831 : List (Fin 30) := [4,5,8,19,20,26,28]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(300,box17),(990,box819),(90,box820),(330,box18),(90,box821),(90,box822),(30,box823),(150,box824),(180,box825),(120,box826),(60,box827),(90,box828),(30,box829),(60,box830),(90,box831)] [] 630
private theorem checked121 : leaf121.checkCount tally 6 475020 mask0 pos0 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos0 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq0 checked121
private noncomputable def box832 : List (Fin 30) := [1,4,7,15,19,23,25]
private noncomputable def pos122 := box832 :: pos120
private noncomputable def neg122 := box832 :: seedNeg
private noncomputable def mask122 := fullMask 1 box832 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box832 ||| a) eq120
private noncomputable def box833 : List (Fin 30) := [5,9,12,13,18,21,27]
private noncomputable def box834 : List (Fin 30) := [4,8,11,13,17,22,28]
private noncomputable def box835 : List (Fin 30) := [3,5,11,13,17,27,29]
private noncomputable def box836 : List (Fin 30) := [3,9,11,12,18,22,29]
private noncomputable def box837 : List (Fin 30) := [3,9,13,16,17,22,27]
private noncomputable def box838 : List (Fin 30) := [2,8,9,17,20,22,29]
private noncomputable def box839 : List (Fin 30) := [2,5,9,13,22,26,29]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(420,box17),(750,box832),(30,box833),(90,box834),(180,box835),(150,box836),(90,box837),(240,box18),(60,box838),(30,box839)] [(240,box19)] 420
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box840 : List (Fin 30) := [1,3,5,12,16,21,29]
private noncomputable def pos124 := box840 :: pos122
private noncomputable def neg124 := box840 :: seedNeg
private noncomputable def mask124 := fullMask 1 box840 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box840 ||| a) eq122
private noncomputable def box841 : List (Fin 30) := [4,7,11,14,19,25,26]
private noncomputable def box842 : List (Fin 30) := [2,7,11,15,21,25,27]
private noncomputable def box843 : List (Fin 30) := [4,8,10,17,19,22,26]
private noncomputable def box844 : List (Fin 30) := [2,7,13,15,19,23,28]
private noncomputable def box845 : List (Fin 30) := [6,9,11,15,18,22,25]
private noncomputable def box846 : List (Fin 30) := [4,7,9,13,20,25,27]
private noncomputable def box847 : List (Fin 30) := [4,7,9,15,19,24,27]
private noncomputable def box848 : List (Fin 30) := [2,8,11,17,22,25,26]
private noncomputable def box849 : List (Fin 30) := [2,9,13,17,20,23,26]
private noncomputable def box850 : List (Fin 30) := [4,9,11,14,18,23,26]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(90,box18),(210,box840),(30,box841),(30,box842),(150,box17),(60,box843),(60,box844),(60,box845),(30,box846),(60,box847),(60,box848),(30,box849),(30,box850)] [] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box851 : List (Fin 30) := [3,4,9,13,17,19,22]
private noncomputable def pos126 := box851 :: pos124
private noncomputable def neg126 := box851 :: seedNeg
private noncomputable def mask126 := fullMask 1 box851 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box851 ||| a) eq124
private noncomputable def box852 : List (Fin 30) := [1,7,10,18,23,26,28]
private noncomputable def box853 : List (Fin 30) := [1,7,9,17,21,26,29]
private noncomputable def box854 : List (Fin 30) := [2,5,10,20,24,26,27]
private noncomputable def box855 : List (Fin 30) := [2,6,7,16,24,26,29]
private noncomputable def box856 : List (Fin 30) := [2,5,11,14,18,26,29]
private noncomputable def box857 : List (Fin 30) := [2,7,11,12,19,25,29]
private noncomputable def box858 : List (Fin 30) := [5,8,10,12,23,25,26]
private noncomputable def box859 : List (Fin 30) := [1,5,11,16,22,26,29]
private noncomputable def box860 : List (Fin 30) := [1,5,12,16,21,26,29]
private noncomputable def box861 : List (Fin 30) := [2,7,11,14,23,25,27]
private noncomputable def box862 : List (Fin 30) := [2,6,8,14,23,25,29]
private noncomputable def box863 : List (Fin 30) := [2,7,8,15,19,26,29]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(120,box852),(60,box853),(2370,box851),(1770,box17),(1110,box18),(60,box854),(90,box855),(90,box856),(210,box857),(60,box858),(210,box859),(510,box860),(720,box861),(30,box862),(690,box863)] [] 1890
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box851 (by decide) region19 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box840 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box832 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box819 (by decide) ok122 ok121
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box19 (by decide) ok120 ok1

theorem region20 : SignCertificate.Excludes 29 6 [[3,5,7,11,15,21,25],[2,4,8,12,16,21,26],[1,2,5,10,19,24,28],[1,4,7,14,17,21,26],[1,4,6,10,15,22,28],[3,4,7,10,14,20,25],[0,7,12,15,19,25,26],[1,5,9,11,15,20,25],[1,2,5,7,17,21,29],[3,5,7,10,14,17,21],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,6,10,14,20,24,28],[0,8,12,16,18,23,27]] := ok0

end MMSConjecture.N30K7
