import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00014
import MMSConjecture.Certificates.N30K7.Part00015
import MMSConjecture.Certificates.N30K7.Part00016
import MMSConjecture.Certificates.N30K7.Part00017

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [2,4,8,10,18,21,23]
private noncomputable def box1 : List (Fin 30) := [2,4,6,11,14,20,28]
private noncomputable def box2 : List (Fin 30) := [3,4,6,10,15,21,25]
private noncomputable def box3 : List (Fin 30) := [1,3,6,11,16,23,28]
private noncomputable def box4 : List (Fin 30) := [0,6,9,13,16,25,28]
private noncomputable def box5 : List (Fin 30) := [1,5,9,11,15,20,25]
private noncomputable def box6 : List (Fin 30) := [1,2,5,7,17,21,29]
private noncomputable def box7 : List (Fin 30) := [3,5,7,10,14,17,21]
private noncomputable def box8 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box9 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box10 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box11 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box12 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box13 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box14 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 30) := [0,7,12,15,19,25,26]
private noncomputable def box16 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [0,6,9,13,16,25,28] [1,3,6,11,16,23,28] [3,4,6,10,15,21,25] [2,4,6,11,14,20,28] [2,4,8,10,18,21,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box17 : List (Fin 30) := [0,6,10,12,18,22,29]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 30) := [1,4,9,13,19,22,25]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 30) := [3,7,10,15,17,26,28]
private noncomputable def box20 : List (Fin 30) := [3,7,8,16,21,25,28]
private noncomputable def box21 : List (Fin 30) := [5,7,13,15,17,21,28]
private noncomputable def box22 : List (Fin 30) := [3,8,12,15,17,21,29]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(150,box17),(420,box18),(60,box19),(90,box20),(60,box16),(60,box21),(60,box22)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box23 : List (Fin 30) := [0,3,9,15,22,25,28]
private noncomputable def pos3 := box23 :: pos1
private noncomputable def neg3 := box23 :: neg0
private noncomputable def mask3 := fullMask 1 box23 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box23 ||| a) eq1
private noncomputable def box24 : List (Fin 30) := [4,6,10,11,14,20,21]
private noncomputable def pos4 := box24 :: pos1
private noncomputable def neg4 := box24 :: neg3
private noncomputable def mask4 := fullMask 1 box24 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box24 ||| a) eq1
private noncomputable def box25 : List (Fin 30) := [5,6,11,13,18,25,28]
private noncomputable def box26 : List (Fin 30) := [3,7,8,18,23,26,27]
private noncomputable def box27 : List (Fin 30) := [4,7,8,15,23,26,27]
private noncomputable def box28 : List (Fin 30) := [2,7,8,17,22,24,29]
private noncomputable def box29 : List (Fin 30) := [2,5,13,17,19,24,29]
private noncomputable def box30 : List (Fin 30) := [2,5,7,18,25,27,29]
private noncomputable def leaf5 : SignCertificate.Tree 30 := .leaf [(30,box25),(450,box24),(390,box23),(30,box26),(30,box27),(300,box16),(150,box15),(90,box28),(270,box29),(60,box30)] [] 420
private theorem checked5 : leaf5.checkCount tally 6 475020 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 29 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box31 : List (Fin 30) := [2,7,8,14,17,19,24]
private noncomputable def pos6 := box31 :: pos4
private noncomputable def neg6 := box31 :: neg3
private noncomputable def mask6 := fullMask 1 box31 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box31 ||| a) eq4
private noncomputable def box32 : List (Fin 30) := [4,5,10,19,20,26,27]
private noncomputable def box33 : List (Fin 30) := [1,11,13,20,21,24,27]
private noncomputable def box34 : List (Fin 30) := [4,5,12,19,21,23,27]
private noncomputable def box35 : List (Fin 30) := [4,5,11,16,21,25,27]
private noncomputable def box36 : List (Fin 30) := [4,10,11,13,20,21,28]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(540,box23),(810,box31),(630,box17),(30,box32),(30,box33),(30,box34),(60,box16),(480,box35),(90,box36)] [] 630
private theorem checked7 : leaf7.checkCount tally 6 475020 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box37 : List (Fin 30) := [4,5,7,11,17,20,25]
private noncomputable def pos8 := box37 :: pos6
private noncomputable def neg8 := box37 :: neg3
private noncomputable def mask8 := fullMask 1 box37 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box37 ||| a) eq6
private noncomputable def box38 : List (Fin 30) := [2,9,13,14,18,24,28]
private noncomputable def box39 : List (Fin 30) := [3,11,18,19,21,23,24]
private noncomputable def box40 : List (Fin 30) := [3,9,11,13,19,21,29]
private noncomputable def box41 : List (Fin 30) := [2,10,13,14,20,21,29]
private noncomputable def box42 : List (Fin 30) := [2,6,11,14,21,23,29]
private noncomputable def box43 : List (Fin 30) := [2,10,14,15,21,24,26]
private noncomputable def box44 : List (Fin 30) := [3,10,14,16,20,21,26]
private noncomputable def box45 : List (Fin 30) := [2,12,15,16,19,21,28]
private noncomputable def box46 : List (Fin 30) := [2,6,15,16,20,23,28]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(240,box38),(1380,box37),(1020,box23),(1140,box16),(60,box39),(60,box40),(150,box41),(240,box42),(810,box17),(180,box43),(120,box44),(30,box45),(30,box46)] [(60,box4)] 1260
private theorem checked9 : leaf9.checkCount tally 6 475020 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box47 : List (Fin 30) := [2,5,8,13,17,20,27]
private noncomputable def pos10 := box47 :: pos8
private noncomputable def neg10 := box47 :: neg3
private noncomputable def mask10 := fullMask 1 box47 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box47 ||| a) eq8
private noncomputable def box48 : List (Fin 30) := [4,7,11,19,21,24,25]
private noncomputable def box49 : List (Fin 30) := [4,10,14,16,21,23,24]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(150,box23),(210,box17),(330,box47),(30,box48),(120,box15),(120,box49)] [(60,box9)] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box50 : List (Fin 30) := [1,2,6,10,16,24,29]
private noncomputable def pos12 := box50 :: pos10
private noncomputable def neg12 := box50 :: neg3
private noncomputable def mask12 := fullMask 1 box50 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box50 ||| a) eq10
private noncomputable def box51 : List (Fin 30) := [4,8,12,15,18,21,27]
private noncomputable def box52 : List (Fin 30) := [3,7,11,14,20,22,28]
private noncomputable def box53 : List (Fin 30) := [5,7,11,14,19,21,28]
private noncomputable def box54 : List (Fin 30) := [5,7,13,14,20,22,26]
private noncomputable def box55 : List (Fin 30) := [5,8,11,13,20,23,26]
private noncomputable def box56 : List (Fin 30) := [5,9,11,13,19,23,26]
private noncomputable def box57 : List (Fin 30) := [4,9,14,17,19,21,25]
private noncomputable def box58 : List (Fin 30) := [5,11,14,17,19,20,25]
private noncomputable def box59 : List (Fin 30) := [4,8,13,17,19,20,27]
private noncomputable def box60 : List (Fin 30) := [5,10,13,14,18,21,26]
private noncomputable def box61 : List (Fin 30) := [4,8,12,17,19,21,26]
private noncomputable def box62 : List (Fin 30) := [4,7,13,18,20,21,26]
private noncomputable def box63 : List (Fin 30) := [4,7,13,15,20,21,27]
private noncomputable def box64 : List (Fin 30) := [4,7,12,15,19,23,26]
private noncomputable def box65 : List (Fin 30) := [3,7,12,18,19,23,26]
private noncomputable def box66 : List (Fin 30) := [5,7,12,17,19,23,25]
private noncomputable def box67 : List (Fin 30) := [4,7,12,14,18,23,27]
private noncomputable def box68 : List (Fin 30) := [5,9,11,14,18,21,27]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(300,box23),(420,box50),(30,box51),(120,box16),(90,box52),(30,box53),(30,box54),(90,box55),(30,box56),(30,box57),(30,box58),(90,box59),(90,box60),(90,box61),(30,box62),(60,box63),(30,box64),(30,box65),(60,box66),(60,box67),(60,box68)] [] 420
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box69 : List (Fin 30) := [2,7,11,13,17,19,23]
private noncomputable def pos14 := box69 :: pos12
private noncomputable def neg14 := box69 :: neg3
private noncomputable def mask14 := fullMask 1 box69 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box69 ||| a) eq12
private noncomputable def box70 : List (Fin 30) := [1,4,13,16,21,27,29]
private noncomputable def box71 : List (Fin 30) := [1,5,12,16,20,26,29]
private noncomputable def box72 : List (Fin 30) := [1,6,8,19,21,27,29]
private noncomputable def box73 : List (Fin 30) := [5,6,8,16,21,26,27]
private noncomputable def box74 : List (Fin 30) := [4,5,10,16,21,25,27]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(210,box23),(330,box69),(120,box17),(30,box70),(30,box71),(30,box72),(60,box73),(90,box74)] [] 210
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box75 : List (Fin 30) := [1,2,4,8,23,25,28]
private noncomputable def pos16 := box75 :: pos14
private noncomputable def neg16 := box75 :: neg3
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,4,9,13,19,22,25] [4,6,10,11,14,20,21] [2,7,8,14,17,19,24] [4,5,7,11,17,20,25] [2,5,8,13,17,20,27] [1,2,6,10,16,24,29] [2,7,11,13,17,19,23] [1,2,4,8,23,25,28]
private theorem cached16 : fullMask 1 box75 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box75 ||| a) eq14).trans cached16
private noncomputable def box76 : List (Fin 30) := [5,9,11,15,19,20,27]
private noncomputable def box77 : List (Fin 30) := [7,10,11,15,17,21,26]
private noncomputable def box78 : List (Fin 30) := [6,11,12,14,17,21,26]
private noncomputable def box79 : List (Fin 30) := [3,7,12,16,20,23,26]
private noncomputable def box80 : List (Fin 30) := [3,7,13,16,17,24,27]
private noncomputable def box81 : List (Fin 30) := [3,9,12,15,20,21,27]
private noncomputable def box82 : List (Fin 30) := [5,11,14,16,19,21,24]
private noncomputable def box83 : List (Fin 30) := [5,9,12,16,17,21,26]
private noncomputable def box84 : List (Fin 30) := [3,6,14,17,19,24,26]
private noncomputable def box85 : List (Fin 30) := [5,9,13,15,19,20,26]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(210,box75),(60,box76),(210,box17),(30,box77),(30,box78),(30,box79),(90,box80),(60,box81),(60,box82),(30,box83),(30,box84),(60,box85)] [] 210
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box86 : List (Fin 30) := [0,6,8,11,17,24,29]
private noncomputable def pos18 := box86 :: pos16
private noncomputable def neg18 := box86 :: neg3
private noncomputable def mask18 := fullMask 1 box86 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box86 ||| a) eq16
private noncomputable def box87 : List (Fin 30) := [2,5,12,16,18,20,25]
private noncomputable def pos19 := box87 :: pos16
private noncomputable def neg19 := box87 :: neg18
private noncomputable def mask19 := fullMask 1 box87 ||| mask16
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box87 ||| a) eq16
private noncomputable def box88 : List (Fin 30) := [4,7,10,14,19,23,27]
private noncomputable def box89 : List (Fin 30) := [4,7,13,14,19,23,26]
private noncomputable def box90 : List (Fin 30) := [4,9,11,13,19,21,28]
private noncomputable def box91 : List (Fin 30) := [6,10,13,15,20,21,24]
private noncomputable def box92 : List (Fin 30) := [4,9,11,14,19,21,27]
private noncomputable def box93 : List (Fin 30) := [3,7,12,14,19,23,27]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(180,box86),(30,box17),(30,box16),(210,box87),(180,box23),(120,box88),(30,box89),(30,box90),(30,box91),(30,box92),(30,box93)] [] 210
private theorem checked20 : leaf20.checkCount tally 6 475020 mask16 pos16 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos16 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq16 checked20
private noncomputable def box94 : List (Fin 30) := [2,4,5,13,20,23,28]
private noncomputable def pos21 := box94 :: pos19
private noncomputable def neg21 := box94 :: neg18
private noncomputable def mask21 := fullMask 1 box94 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box94 ||| a) eq19
private noncomputable def box95 : List (Fin 30) := [3,9,14,15,18,22,26]
private noncomputable def box96 : List (Fin 30) := [3,9,11,17,19,21,27]
private noncomputable def box97 : List (Fin 30) := [6,9,10,13,17,22,27]
private noncomputable def box98 : List (Fin 30) := [7,9,11,16,18,21,25]
private noncomputable def box99 : List (Fin 30) := [3,8,10,15,20,22,27]
private noncomputable def box100 : List (Fin 30) := [3,10,14,16,19,22,25]
private noncomputable def box101 : List (Fin 30) := [3,9,13,15,18,21,27]
private noncomputable def box102 : List (Fin 30) := [3,10,13,16,19,21,26]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(210,box94),(30,box95),(60,box16),(150,box15),(150,box86),(60,box17),(30,box96),(30,box97),(30,box98),(60,box99),(30,box100),(30,box101),(30,box102)] [] 210
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box103 : List (Fin 30) := [2,5,9,13,16,20,28]
private noncomputable def pos23 := box103 :: pos21
private noncomputable def neg23 := box103 :: neg18
private noncomputable def mask23 := fullMask 1 box103 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box103 ||| a) eq21
private noncomputable def box104 : List (Fin 30) := [4,7,11,14,17,23,27]
private noncomputable def box105 : List (Fin 30) := [3,6,10,16,21,23,27]
private noncomputable def box106 : List (Fin 30) := [4,6,10,14,20,23,27]
private noncomputable def box107 : List (Fin 30) := [4,7,14,17,18,23,25]
private noncomputable def box108 : List (Fin 30) := [4,6,13,17,21,23,25]
private noncomputable def box109 : List (Fin 30) := [4,6,14,18,19,24,25]
private noncomputable def box110 : List (Fin 30) := [4,9,12,14,19,21,26]
private noncomputable def box111 : List (Fin 30) := [3,9,13,14,20,24,25]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(450,box23),(30,box104),(180,box17),(720,box103),(210,box16),(510,box15),(450,box86),(60,box105),(330,box106),(90,box107),(30,box108),(30,box109),(120,box110),(30,box111)] [(510,box4),(30,box9)] 630
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box112 : List (Fin 30) := [4,7,10,13,16,20,23]
private noncomputable def pos25 := box112 :: pos23
private noncomputable def neg25 := box112 :: neg18
private noncomputable def mask25 := fullMask 1 box112 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box112 ||| a) eq23
private noncomputable def box113 : List (Fin 30) := [1,6,10,17,21,26,28]
private noncomputable def box114 : List (Fin 30) := [2,5,12,17,21,25,27]
private noncomputable def box115 : List (Fin 30) := [2,5,12,14,19,24,29]
private noncomputable def box116 : List (Fin 30) := [3,9,12,16,19,21,26]
private noncomputable def box117 : List (Fin 30) := [3,8,13,14,20,21,27]
private noncomputable def box118 : List (Fin 30) := [3,5,12,13,19,26,28]
private noncomputable def box119 : List (Fin 30) := [2,9,14,18,19,21,27]
private noncomputable def box120 : List (Fin 30) := [4,5,13,17,19,23,27]
private noncomputable def box121 : List (Fin 30) := [2,5,14,18,19,24,28]
private noncomputable def box122 : List (Fin 30) := [3,5,13,17,19,24,27]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(120,box113),(1560,box23),(2130,box112),(1230,box114),(120,box115),(540,box15),(540,box17),(1440,box86),(30,box116),(90,box117),(180,box118),(510,box119),(30,box120),(240,box121),(240,box122)] [] 2100
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box123 : List (Fin 30) := [2,5,7,13,19,24,26]
private noncomputable def pos27 := box123 :: pos25
private noncomputable def neg27 := box123 :: neg18
private noncomputable def mask27 := fullMask 1 box123 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box123 ||| a) eq25
private noncomputable def box124 : List (Fin 30) := [4,9,12,14,16,19,29]
private noncomputable def box125 : List (Fin 30) := [4,9,11,14,17,21,27]
private noncomputable def box126 : List (Fin 30) := [3,8,11,16,17,21,28]
private noncomputable def box127 : List (Fin 30) := [4,8,12,17,19,21,25]
private noncomputable def box128 : List (Fin 30) := [3,4,14,15,20,22,29]
private noncomputable def box129 : List (Fin 30) := [4,6,10,16,20,21,28]
private noncomputable def box130 : List (Fin 30) := [4,6,13,15,20,21,27]
private noncomputable def box131 : List (Fin 30) := [4,11,14,16,19,20,25]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(660,box23),(30,box124),(840,box17),(1050,box123),(510,box16),(90,box86),(480,box125),(300,box126),(120,box127),(90,box128),(90,box129),(60,box130),(180,box131)] [] 1050
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box132 : List (Fin 30) := [2,5,6,13,17,19,29]
private noncomputable def pos29 := box132 :: pos27
private noncomputable def neg29 := box132 :: neg18
private noncomputable def mask29 := fullMask 1 box132 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box132 ||| a) eq27
private noncomputable def box133 : List (Fin 30) := [5,9,10,16,19,21,25]
private noncomputable def box134 : List (Fin 30) := [4,7,8,14,20,24,27]
private noncomputable def box135 : List (Fin 30) := [3,8,10,14,20,23,26]
private noncomputable def box136 : List (Fin 30) := [4,7,9,14,21,24,26]
private noncomputable def box137 : List (Fin 30) := [2,7,10,14,21,24,27]
private noncomputable def box138 : List (Fin 30) := [1,7,12,18,19,23,28]
private noncomputable def box139 : List (Fin 30) := [3,7,9,12,20,24,28]
private noncomputable def box140 : List (Fin 30) := [5,10,12,14,20,21,24]
private noncomputable def box141 : List (Fin 30) := [4,10,11,13,20,21,26]
private noncomputable def box142 : List (Fin 30) := [4,9,11,16,20,22,24]
private noncomputable def box143 : List (Fin 30) := [4,7,11,14,18,23,26]
private noncomputable def box144 : List (Fin 30) := [1,7,11,15,21,24,28]
private noncomputable def box145 : List (Fin 30) := [1,7,11,17,21,24,27]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(1200,box23),(1050,box16),(210,box15),(120,box86),(60,box133),(1350,box132),(120,box134),(180,box135),(330,box136),(120,box137),(30,box138),(90,box139),(90,box140),(540,box141),(270,box142),(210,box143),(150,box144),(180,box145)] [] 1470
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box146 : List (Fin 30) := [1,3,7,16,21,24,27]
private noncomputable def pos31 := box146 :: pos29
private noncomputable def neg31 := box146 :: neg18
private noncomputable def mask31 := fullMask 1 box146 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box146 ||| a) eq29
private noncomputable def box147 : List (Fin 30) := [2,5,9,15,19,24,29]
private noncomputable def box148 : List (Fin 30) := [2,5,9,14,18,26,29]
private noncomputable def box149 : List (Fin 30) := [4,9,11,14,20,21,25]
private noncomputable def box150 : List (Fin 30) := [4,8,10,13,18,23,26]
private noncomputable def box151 : List (Fin 30) := [2,4,14,18,20,23,28]
private noncomputable def box152 : List (Fin 30) := [5,10,12,14,18,20,25]
private noncomputable def box153 : List (Fin 30) := [5,8,11,14,17,19,28]
private noncomputable def box154 : List (Fin 30) := [5,9,13,14,16,20,26]
private noncomputable def box155 : List (Fin 30) := [5,10,13,14,17,20,25]
private noncomputable def box156 : List (Fin 30) := [2,9,12,15,19,22,26]
private noncomputable def box157 : List (Fin 30) := [4,8,11,14,18,20,27]
private noncomputable def box158 : List (Fin 30) := [4,8,13,14,17,20,27]
private noncomputable def box159 : List (Fin 30) := [4,6,8,14,20,23,28]
private noncomputable def box160 : List (Fin 30) := [5,8,12,14,15,23,26]
private noncomputable def box161 : List (Fin 30) := [4,5,11,13,20,23,28]
private noncomputable def box162 : List (Fin 30) := [2,6,11,15,19,23,28]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(210,box147),(30,box148),(240,box23),(60,box15),(660,box17),(570,box86),(60,box149),(420,box150),(300,box151),(1410,box146),(30,box152),(270,box153),(210,box154),(360,box155),(720,box156),(30,box157),(120,box158),(30,box159),(30,box160),(330,box161),(210,box162)] [] 1470
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box163 : List (Fin 30) := [1,4,5,10,18,27,29]
private noncomputable def pos33 := box163 :: pos31
private noncomputable def neg33 := box163 :: neg18
private noncomputable def mask33 : Nat := unionDigits% 30 1 1 mask16 [2,5,12,16,18,20,25] [2,4,5,13,20,23,28] [2,5,9,13,16,20,28] [4,7,10,13,16,20,23] [2,5,7,13,19,24,26] [2,5,6,13,17,19,29] [1,3,7,16,21,24,27] [1,4,5,10,18,27,29]
private theorem cached33 : fullMask 1 box163 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box163 ||| a) eq31).trans cached33
private noncomputable def box164 : List (Fin 30) := [2,6,12,16,19,23,27]
private noncomputable def box165 : List (Fin 30) := [3,7,11,13,17,23,27]
private noncomputable def box166 : List (Fin 30) := [3,7,12,14,20,23,25]
private noncomputable def box167 : List (Fin 30) := [3,7,12,17,20,23,24]
private noncomputable def box168 : List (Fin 30) := [2,9,12,16,19,21,26]
private noncomputable def box169 : List (Fin 30) := [2,8,13,16,19,21,26]
private noncomputable def box170 : List (Fin 30) := [1,7,13,14,20,23,28]
private noncomputable def box171 : List (Fin 30) := [2,7,11,15,18,22,28]
private noncomputable def box172 : List (Fin 30) := [5,7,10,12,20,22,26]
private noncomputable def box173 : List (Fin 30) := [5,10,12,15,18,21,23]
private noncomputable def box174 : List (Fin 30) := [5,7,12,14,20,22,24]
private noncomputable def box175 : List (Fin 30) := [3,8,11,14,19,21,26]
private noncomputable def box176 : List (Fin 30) := [6,9,11,14,17,21,24]
private noncomputable def box177 : List (Fin 30) := [3,6,11,14,19,21,28]
private noncomputable def box178 : List (Fin 30) := [5,10,13,15,17,20,24]
private noncomputable def box179 : List (Fin 30) := [5,8,12,15,17,20,25]
private noncomputable def box180 : List (Fin 30) := [5,8,13,16,18,20,24]
private noncomputable def box181 : List (Fin 30) := [4,6,10,14,19,23,26]
private noncomputable def box182 : List (Fin 30) := [2,7,13,17,20,23,25]
private noncomputable def box183 : List (Fin 30) := [4,7,12,16,20,22,24]
private noncomputable def box184 : List (Fin 30) := [3,7,11,14,18,23,26]
private noncomputable def box185 : List (Fin 30) := [3,8,12,13,18,22,26]
private noncomputable def box186 : List (Fin 30) := [5,11,12,14,18,20,24]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(13350,box23),(4530,box164),(1800,box165),(14040,box163),(1020,box166),(960,box167),(6330,box86),(2370,box168),(9780,box169),(1830,box15),(5190,box170),(1740,box171),(330,box172),(630,box173),(750,box174),(990,box175),(6510,box176),(90,box177),(600,box178),(2220,box179),(270,box180),(2910,box181),(1950,box182),(3420,box183),(1380,box184),(780,box185),(1530,box186)] [] 20370
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box187 : List (Fin 30) := [4,9,12,15,20,21,23]
private noncomputable def box188 : List (Fin 30) := [5,8,13,14,19,21,23]
private noncomputable def box189 : List (Fin 30) := [2,7,12,16,19,21,27]
private noncomputable def box190 : List (Fin 30) := [1,5,13,18,20,24,27]
private noncomputable def box191 : List (Fin 30) := [4,5,9,14,18,23,28]
private noncomputable def box192 : List (Fin 30) := [4,7,12,14,19,20,26]
private noncomputable def box193 : List (Fin 30) := [3,5,13,16,20,22,26]
private noncomputable def box194 : List (Fin 30) := [2,10,12,14,18,23,25]
private noncomputable def box195 : List (Fin 30) := [4,7,10,13,18,21,27]
private noncomputable def box196 : List (Fin 30) := [4,9,10,14,16,21,26]
private noncomputable def box197 : List (Fin 30) := [5,7,10,14,17,21,26]
private noncomputable def box198 : List (Fin 30) := [2,5,13,17,21,23,26]
private noncomputable def box199 : List (Fin 30) := [2,5,13,15,21,23,27]
private noncomputable def box200 : List (Fin 30) := [3,5,12,15,20,23,26]
private noncomputable def box201 : List (Fin 30) := [2,7,13,16,19,23,25]
private noncomputable def box202 : List (Fin 30) := [2,10,13,16,18,20,26]
private noncomputable def box203 : List (Fin 30) := [3,8,13,16,18,21,24]
private noncomputable def box204 : List (Fin 30) := [3,7,11,14,19,21,26]
private noncomputable def box205 : List (Fin 30) := [2,7,10,14,19,23,27]
private noncomputable def box206 : List (Fin 30) := [2,7,11,14,18,23,27]
private noncomputable def box207 : List (Fin 30) := [1,7,13,16,18,23,27]
private noncomputable def box208 : List (Fin 30) := [1,8,12,16,19,23,26]
private noncomputable def box209 : List (Fin 30) := [4,5,11,16,18,21,28]
private noncomputable def box210 : List (Fin 30) := [4,5,12,16,19,21,27]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(120,box187),(1350,box188),(15630,box86),(2430,box17),(1140,box189),(14760,box23),(2040,box190),(1800,box191),(5790,box192),(870,box193),(1530,box194),(2580,box195),(1380,box196),(510,box197),(1920,box198),(1710,box199),(1470,box200),(1770,box201),(4860,box202),(390,box203),(570,box204),(4770,box205),(360,box206),(570,box207),(690,box208),(1500,box209),(4890,box210)] [] 18060
private theorem checked35 : leaf35.checkCount tally 6 475020 mask33 pos33 neg18 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq33 checked35
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg18 := SignCertificate.splitExcludes box163 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg18 := SignCertificate.splitExcludes box146 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg18 := SignCertificate.splitExcludes box132 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg18 := SignCertificate.splitExcludes box123 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg18 := SignCertificate.splitExcludes box112 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg18 := SignCertificate.splitExcludes box103 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg18 := SignCertificate.splitExcludes box94 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.splitExcludes box87 (by decide) ok21 ok20
private noncomputable def box211 : List (Fin 30) := [2,5,8,16,19,21,24]
private noncomputable def pos36 := box211 :: pos18
private noncomputable def neg36 := box211 :: neg3
private noncomputable def mask36 := fullMask 1 box211 ||| mask18
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box211 ||| a) eq18
private noncomputable def box212 : List (Fin 30) := [6,9,12,14,17,20,27]
private noncomputable def box213 : List (Fin 30) := [3,6,12,14,18,26,27]
private noncomputable def box214 : List (Fin 30) := [4,9,11,13,17,23,27]
private noncomputable def box215 : List (Fin 30) := [4,7,12,14,18,20,29]
private noncomputable def box216 : List (Fin 30) := [4,8,12,14,19,20,28]
private noncomputable def box217 : List (Fin 30) := [4,7,10,14,17,25,27]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(180,box23),(210,box211),(30,box212),(180,box17),(30,box213),(60,box214),(30,box215),(30,box216),(90,box217),(60,box15)] [] 210
private theorem checked37 : leaf37.checkCount tally 6 475020 mask18 pos18 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos18 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq18 checked37
private noncomputable def box218 : List (Fin 30) := [4,7,11,13,17,19,21]
private noncomputable def pos38 := box218 :: pos36
private noncomputable def neg38 := box218 :: neg3
private noncomputable def mask38 := fullMask 1 box218 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box218 ||| a) eq36
private noncomputable def box219 : List (Fin 30) := [2,6,10,15,24,25,27]
private noncomputable def box220 : List (Fin 30) := [2,5,8,15,20,26,29]
private noncomputable def box221 : List (Fin 30) := [2,5,14,19,20,24,27]
private noncomputable def box222 : List (Fin 30) := [2,5,14,16,23,24,27]
private noncomputable def box223 : List (Fin 30) := [4,6,8,14,22,26,27]
private noncomputable def box224 : List (Fin 30) := [2,8,10,14,20,26,27]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(210,box23),(240,box218),(30,box219),(150,box17),(60,box220),(30,box221),(60,box222),(30,box223),(30,box224),(30,box16),(30,box15)] [] 210
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box225 : List (Fin 30) := [2,4,6,13,14,20,29]
private noncomputable def pos40 := box225 :: pos38
private noncomputable def neg40 := box225 :: neg3
private noncomputable def mask40 := fullMask 1 box225 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box225 ||| a) eq38
private noncomputable def box226 : List (Fin 30) := [5,9,11,16,21,22,24]
private noncomputable def box227 : List (Fin 30) := [5,8,10,12,18,24,27]
private noncomputable def box228 : List (Fin 30) := [5,6,11,15,19,23,26]
private noncomputable def box229 : List (Fin 30) := [5,7,11,17,19,21,26]
private noncomputable def box230 : List (Fin 30) := [4,6,11,17,19,23,26]
private noncomputable def box231 : List (Fin 30) := [6,8,11,17,19,23,24]
private noncomputable def box232 : List (Fin 30) := [2,9,10,16,22,24,26]
private noncomputable def box233 : List (Fin 30) := [1,9,10,18,21,25,27]
private noncomputable def box234 : List (Fin 30) := [3,7,10,16,21,23,26]
private noncomputable def box235 : List (Fin 30) := [5,9,10,12,20,24,26]
private noncomputable def box236 : List (Fin 30) := [7,9,10,17,20,23,24]
private noncomputable def box237 : List (Fin 30) := [5,8,10,13,19,23,26]
private noncomputable def box238 : List (Fin 30) := [1,8,10,17,21,24,28]
private noncomputable def box239 : List (Fin 30) := [1,7,10,18,21,24,28]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(1170,box23),(210,box226),(1200,box225),(90,box227),(60,box17),(30,box15),(1110,box16),(60,box228),(810,box229),(60,box230),(120,box231),(60,box232),(60,box233),(90,box234),(30,box235),(30,box236),(120,box237),(90,box238),(60,box239)] [(60,box9)] 1260
private theorem checked41 : leaf41.checkCount tally 6 475020 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box240 : List (Fin 30) := [2,5,8,14,19,21,26]
private noncomputable def pos42 := box240 :: pos40
private noncomputable def neg42 := box240 :: neg3
private noncomputable def mask42 := fullMask 1 box240 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box240 ||| a) eq40
private noncomputable def box241 : List (Fin 30) := [4,9,10,12,18,24,27]
private noncomputable def box242 : List (Fin 30) := [3,9,13,17,20,23,24]
private noncomputable def box243 : List (Fin 30) := [4,6,13,15,17,23,27]
private noncomputable def box244 : List (Fin 30) := [4,7,10,14,17,24,27]
private noncomputable def box245 : List (Fin 30) := [4,10,12,15,17,20,27]
private noncomputable def box246 : List (Fin 30) := [1,7,13,17,19,24,28]
private noncomputable def box247 : List (Fin 30) := [4,7,11,16,20,23,25]
private noncomputable def box248 : List (Fin 30) := [3,7,11,14,16,24,28]
private noncomputable def box249 : List (Fin 30) := [4,7,12,15,19,24,25]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(300,box23),(60,box241),(420,box240),(420,box17),(60,box242),(30,box243),(150,box244),(120,box245),(60,box246),(30,box247),(60,box248),(30,box249),(60,box15)] [] 420
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box250 : List (Fin 30) := [2,5,10,13,19,20,25]
private noncomputable def pos44 := box250 :: pos42
private noncomputable def neg44 := box250 :: neg3
private noncomputable def mask44 := fullMask 1 box250 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box250 ||| a) eq42
private noncomputable def box251 : List (Fin 30) := [1,6,9,17,21,24,29]
private noncomputable def box252 : List (Fin 30) := [4,9,12,13,18,21,27]
private noncomputable def box253 : List (Fin 30) := [4,7,8,14,17,24,29]
private noncomputable def box254 : List (Fin 30) := [4,6,8,15,18,23,29]
private noncomputable def box255 : List (Fin 30) := [4,6,12,14,17,24,27]
private noncomputable def box256 : List (Fin 30) := [3,7,14,16,17,24,26]
private noncomputable def box257 : List (Fin 30) := [4,7,10,14,16,23,28]
private noncomputable def box258 : List (Fin 30) := [4,7,12,15,16,23,27]
private noncomputable def box259 : List (Fin 30) := [1,7,12,17,20,23,28]
private noncomputable def box260 : List (Fin 30) := [4,7,11,13,17,24,27]
private noncomputable def box261 : List (Fin 30) := [1,7,11,16,21,24,28]
private noncomputable def box262 : List (Fin 30) := [1,7,14,17,21,23,27]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(720,box251),(2100,box23),(120,box252),(3660,box250),(1560,box16),(960,box253),(840,box17),(420,box254),(240,box255),(120,box256),(480,box257),(150,box258),(30,box259),(570,box260),(330,box261),(300,box262)] [] 2940
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box263 : List (Fin 30) := [1,3,12,14,16,21,27]
private noncomputable def pos46 := box263 :: pos44
private noncomputable def neg46 := box263 :: neg3
private noncomputable def mask46 := fullMask 1 box263 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box263 ||| a) eq44
private noncomputable def box264 : List (Fin 30) := [4,7,8,11,19,25,29]
private noncomputable def box265 : List (Fin 30) := [5,8,9,17,20,23,25]
private noncomputable def box266 : List (Fin 30) := [5,8,9,15,18,24,26]
private noncomputable def box267 : List (Fin 30) := [2,5,9,18,20,25,28]
private noncomputable def box268 : List (Fin 30) := [4,6,9,18,20,24,26]
private noncomputable def box269 : List (Fin 30) := [5,6,9,19,20,23,26]
private noncomputable def box270 : List (Fin 30) := [2,8,11,15,20,25,26]
private noncomputable def box271 : List (Fin 30) := [5,7,8,19,20,24,26]
private noncomputable def box272 : List (Fin 30) := [2,6,11,17,19,23,28]
private noncomputable def box273 : List (Fin 30) := [2,8,11,17,21,23,26]
private noncomputable def box274 : List (Fin 30) := [4,7,10,11,19,24,28]
private noncomputable def box275 : List (Fin 30) := [2,5,11,16,19,23,29]
private noncomputable def box276 : List (Fin 30) := [2,5,9,15,20,24,29]
private noncomputable def box277 : List (Fin 30) := [5,8,11,13,17,24,26]
private noncomputable def box278 : List (Fin 30) := [5,7,10,17,19,23,25]
private noncomputable def box279 : List (Fin 30) := [5,7,9,16,18,24,26]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(690,box264),(2580,box23),(10440,box263),(6300,box17),(1530,box265),(210,box266),(570,box267),(240,box268),(180,box269),(1860,box270),(2730,box271),(1260,box272),(840,box273),(2010,box274),(120,box275),(870,box276),(120,box277),(750,box278),(1800,box279)] [(900,box9)] 7980
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box280 : List (Fin 30) := [1,2,6,10,13,27,29]
private noncomputable def pos48 := box280 :: pos46
private noncomputable def neg48 := box280 :: neg3
private noncomputable def mask48 : Nat := unionDigits% 30 1 1 mask16 [0,6,8,11,17,24,29] [2,5,8,16,19,21,24] [4,7,11,13,17,19,21] [2,4,6,13,14,20,29] [2,5,8,14,19,21,26] [2,5,10,13,19,20,25] [1,3,12,14,16,21,27] [1,2,6,10,13,27,29]
private theorem cached48 : fullMask 1 box280 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box280 ||| a) eq46).trans cached48
private noncomputable def box281 : List (Fin 30) := [4,9,13,17,20,21,24]
private noncomputable def box282 : List (Fin 30) := [4,8,12,17,19,23,24]
private noncomputable def box283 : List (Fin 30) := [5,8,14,16,19,21,24]
private noncomputable def box284 : List (Fin 30) := [4,8,14,16,18,20,26]
private noncomputable def box285 : List (Fin 30) := [3,7,11,14,21,23,26]
private noncomputable def box286 : List (Fin 30) := [5,9,14,18,20,21,23]
private noncomputable def box287 : List (Fin 30) := [3,5,11,16,19,23,28]
private noncomputable def box288 : List (Fin 30) := [4,7,11,15,19,22,26]
private noncomputable def box289 : List (Fin 30) := [5,7,10,16,18,22,26]
private noncomputable def box290 : List (Fin 30) := [4,7,11,15,17,21,28]
private noncomputable def box291 : List (Fin 30) := [3,11,14,18,20,21,24]
private noncomputable def box292 : List (Fin 30) := [5,9,12,17,18,20,25]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(120,box23),(210,box280),(30,box281),(90,box282),(60,box283),(30,box284),(30,box16),(60,box15),(30,box285),(30,box286),(30,box287),(30,box288),(60,box289),(30,box290),(30,box291),(30,box292)] [] 210
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box293 : List (Fin 30) := [1,3,9,11,19,24,27]
private noncomputable def pos50 := box293 :: pos48
private noncomputable def neg50 := box293 :: neg3
private noncomputable def mask50 := fullMask 1 box293 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box293 ||| a) eq48
private noncomputable def box294 : List (Fin 30) := [5,7,13,16,19,20,26]
private noncomputable def box295 : List (Fin 30) := [4,8,12,16,20,21,25]
private noncomputable def box296 : List (Fin 30) := [5,8,12,15,18,21,25]
private noncomputable def box297 : List (Fin 30) := [4,5,8,17,18,26,28]
private noncomputable def box298 : List (Fin 30) := [4,5,8,14,17,26,29]
private noncomputable def box299 : List (Fin 30) := [2,8,14,15,17,22,28]
private noncomputable def box300 : List (Fin 30) := [2,7,14,15,17,23,28]
private noncomputable def box301 : List (Fin 30) := [2,7,14,17,21,22,26]
private noncomputable def box302 : List (Fin 30) := [2,8,14,16,20,22,26]
private noncomputable def box303 : List (Fin 30) := [5,6,10,14,21,23,26]
private noncomputable def box304 : List (Fin 30) := [4,6,11,15,20,23,26]
private noncomputable def box305 : List (Fin 30) := [4,5,13,16,21,23,26]
private noncomputable def box306 : List (Fin 30) := [5,6,7,14,20,25,28]
private noncomputable def box307 : List (Fin 30) := [2,5,7,16,20,26,29]
private noncomputable def box308 : List (Fin 30) := [2,5,8,16,23,25,28]
private noncomputable def box309 : List (Fin 30) := [2,6,8,17,21,24,28]
private noncomputable def box310 : List (Fin 30) := [2,6,14,16,20,25,26]
private noncomputable def box311 : List (Fin 30) := [4,8,13,16,17,21,26]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(360,box23),(750,box294),(1380,box295),(3540,box17),(4740,box293),(810,box296),(60,box297),(780,box298),(30,box299),(2670,box300),(180,box301),(300,box302),(180,box303),(30,box304),(1170,box305),(210,box306),(90,box307),(360,box308),(390,box309),(60,box310),(300,box311),(510,box15)] [] 4410
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box312 : List (Fin 30) := [4,5,8,14,16,20,27]
private noncomputable def pos52 := box312 :: pos50
private noncomputable def neg52 := box312 :: neg3
private noncomputable def mask52 := fullMask 1 box312 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box312 ||| a) eq50
private noncomputable def box313 : List (Fin 30) := [2,6,11,13,21,24,28]
private noncomputable def box314 : List (Fin 30) := [2,7,12,17,19,24,26]
private noncomputable def box315 : List (Fin 30) := [2,9,11,16,19,21,28]
private noncomputable def box316 : List (Fin 30) := [2,10,13,17,20,21,26]
private noncomputable def box317 : List (Fin 30) := [5,9,11,17,19,21,24]
private noncomputable def box318 : List (Fin 30) := [2,9,11,17,19,23,26]
private noncomputable def box319 : List (Fin 30) := [2,7,11,17,20,24,26]
private noncomputable def box320 : List (Fin 30) := [3,10,12,17,19,23,24]
private noncomputable def box321 : List (Fin 30) := [2,11,13,18,21,23,24]
private noncomputable def box322 : List (Fin 30) := [3,7,13,18,19,21,26]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(60,box313),(330,box23),(420,box312),(90,box314),(420,box17),(90,box15),(30,box315),(60,box316),(30,box317),(30,box318),(120,box319),(60,box320),(30,box321),(30,box322)] [] 420
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box323 : List (Fin 30) := [2,5,8,13,16,24,27]
private noncomputable def pos54 := box323 :: pos52
private noncomputable def neg54 := box323 :: neg3
private noncomputable def mask54 := fullMask 1 box323 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box323 ||| a) eq52
private noncomputable def box324 : List (Fin 30) := [1,10,12,18,20,21,28]
private noncomputable def box325 : List (Fin 30) := [1,6,11,18,21,23,28]
private noncomputable def box326 : List (Fin 30) := [3,7,14,16,19,21,26]
private noncomputable def box327 : List (Fin 30) := [4,7,12,17,20,21,25]
private noncomputable def box328 : List (Fin 30) := [3,9,11,18,20,21,25]
private noncomputable def box329 : List (Fin 30) := [4,9,11,15,17,21,26]
private noncomputable def box330 : List (Fin 30) := [4,7,10,14,19,23,26]
private noncomputable def box331 : List (Fin 30) := [4,7,14,17,19,20,26]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(150,box23),(210,box323),(30,box324),(30,box325),(210,box17),(30,box326),(30,box327),(30,box328),(60,box329),(30,box330),(90,box331)] [] 210
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box332 : List (Fin 30) := [5,7,9,11,14,17,26]
private noncomputable def pos56 := box332 :: pos54
private noncomputable def neg56 := box332 :: neg3
private noncomputable def mask56 := fullMask 1 box332 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box332 ||| a) eq54
private noncomputable def box333 : List (Fin 30) := [2,8,15,17,20,23,24]
private noncomputable def box334 : List (Fin 30) := [3,6,8,16,21,24,27]
private noncomputable def box335 : List (Fin 30) := [2,3,13,19,21,24,28]
private noncomputable def box336 : List (Fin 30) := [1,4,13,16,20,24,29]
private noncomputable def box337 : List (Fin 30) := [2,8,13,16,19,23,25]
private noncomputable def box338 : List (Fin 30) := [2,4,8,20,21,25,28]
private noncomputable def box339 : List (Fin 30) := [1,4,15,19,21,25,27]
private noncomputable def box340 : List (Fin 30) := [2,4,12,19,20,23,28]
private noncomputable def box341 : List (Fin 30) := [2,6,12,15,20,23,27]
private noncomputable def box342 : List (Fin 30) := [1,3,12,19,21,24,29]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(30,box333),(210,box332),(60,box16),(90,box23),(120,box17),(60,box334),(30,box335),(60,box336),(30,box337),(30,box338),(60,box339),(60,box340),(30,box341),(30,box342)] [] 210
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box343 : List (Fin 30) := [1,2,8,16,20,25,28]
private noncomputable def pos58 := box343 :: pos56
private noncomputable def neg58 := box343 :: neg3
private noncomputable def mask58 := fullMask 1 box343 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box343 ||| a) eq56
private noncomputable def box344 : List (Fin 30) := [3,5,11,15,18,23,28]
private noncomputable def box345 : List (Fin 30) := [1,5,9,15,18,27,29]
private noncomputable def box346 : List (Fin 30) := [5,8,11,15,19,21,24]
private noncomputable def box347 : List (Fin 30) := [4,7,11,14,18,21,27]
private noncomputable def box348 : List (Fin 30) := [4,9,10,13,16,23,27]
private noncomputable def box349 : List (Fin 30) := [4,9,11,14,19,22,24]
private noncomputable def box350 : List (Fin 30) := [3,5,9,14,21,26,27]
private noncomputable def box351 : List (Fin 30) := [4,5,13,15,20,23,26]
private noncomputable def box352 : List (Fin 30) := [4,5,10,13,20,26,27]
private noncomputable def box353 : List (Fin 30) := [3,5,9,14,17,24,29]
private noncomputable def box354 : List (Fin 30) := [5,9,13,14,17,21,24]
private noncomputable def box355 : List (Fin 30) := [5,7,9,13,19,22,27]
private noncomputable def box356 : List (Fin 30) := [3,5,10,17,19,24,27]
private noncomputable def box357 : List (Fin 30) := [3,6,9,15,19,24,27]
private noncomputable def box358 : List (Fin 30) := [3,6,11,13,19,24,27]
private noncomputable def box359 : List (Fin 30) := [2,9,13,15,17,21,27]
private noncomputable def box360 : List (Fin 30) := [3,7,11,14,17,23,27]
private noncomputable def box361 : List (Fin 30) := [4,9,13,15,17,21,24]
private noncomputable def box362 : List (Fin 30) := [3,7,11,15,19,22,26]
private noncomputable def box363 : List (Fin 30) := [4,6,11,15,18,23,26]
private noncomputable def box364 : List (Fin 30) := [4,7,13,15,17,21,26]
private noncomputable def box365 : List (Fin 30) := [3,5,9,17,21,23,27]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(30,box344),(30,box345),(1290,box15),(6270,box17),(7530,box343),(180,box346),(1140,box347),(30,box348),(1650,box349),(390,box350),(2190,box351),(420,box352),(1260,box353),(930,box354),(1020,box355),(840,box356),(300,box357),(900,box358),(30,box359),(2190,box360),(1500,box361),(1380,box362),(90,box363),(540,box364),(270,box365)] [] 7560
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box366 : List (Fin 30) := [4,6,8,13,17,23,26]
private noncomputable def pos60 := box366 :: pos58
private noncomputable def neg60 := box366 :: neg3
private noncomputable def mask60 := fullMask 1 box366 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box366 ||| a) eq58
private noncomputable def box367 : List (Fin 30) := [5,7,11,14,18,21,25]
private noncomputable def box368 : List (Fin 30) := [2,7,12,15,19,21,27]
private noncomputable def box369 : List (Fin 30) := [2,4,11,14,19,26,28]
private noncomputable def box370 : List (Fin 30) := [2,5,9,13,19,24,29]
private noncomputable def box371 : List (Fin 30) := [2,5,10,13,18,24,29]
private noncomputable def box372 : List (Fin 30) := [1,5,10,14,20,24,29]
private noncomputable def box373 : List (Fin 30) := [3,8,11,16,18,20,26]
private noncomputable def box374 : List (Fin 30) := [1,4,11,16,20,24,29]
private noncomputable def box375 : List (Fin 30) := [1,7,11,16,18,23,28]
private noncomputable def box376 : List (Fin 30) := [2,5,11,16,19,25,27]
private noncomputable def box377 : List (Fin 30) := [1,5,11,16,19,26,28]
private noncomputable def box378 : List (Fin 30) := [1,5,12,17,21,24,27]
private noncomputable def box379 : List (Fin 30) := [2,9,13,14,18,20,27]
private noncomputable def box380 : List (Fin 30) := [3,11,12,16,18,20,24]
private noncomputable def box381 : List (Fin 30) := [4,9,11,14,18,21,24]
private noncomputable def box382 : List (Fin 30) := [1,9,13,17,19,21,26]
private noncomputable def box383 : List (Fin 30) := [3,7,10,13,18,21,28]
private noncomputable def box384 : List (Fin 30) := [2,8,12,17,19,21,25]
private noncomputable def box385 : List (Fin 30) := [2,7,11,17,19,21,27]
private noncomputable def box386 : List (Fin 30) := [3,7,11,14,16,21,28]
private noncomputable def box387 : List (Fin 30) := [3,8,11,14,18,19,28]
private noncomputable def box388 : List (Fin 30) := [1,8,13,16,19,21,27]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(3930,box366),(3420,box23),(1410,box17),(90,box367),(2610,box368),(30,box369),(30,box370),(30,box371),(3270,box372),(570,box373),(90,box374),(900,box375),(1140,box376),(120,box377),(150,box378),(420,box379),(480,box380),(780,box381),(180,box382),(120,box383),(180,box384),(390,box385),(210,box386),(30,box387),(120,box388)] [] 4830
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box389 : List (Fin 30) := [1,9,11,16,19,21,26]
private noncomputable def box390 : List (Fin 30) := [1,9,11,13,21,23,26]
private noncomputable def box391 : List (Fin 30) := [1,3,6,18,21,26,29]
private noncomputable def box392 : List (Fin 30) := [1,3,6,13,23,28,29]
private noncomputable def box393 : List (Fin 30) := [3,4,5,14,21,26,29]
private noncomputable def box394 : List (Fin 30) := [1,4,6,14,22,26,29]
private noncomputable def box395 : List (Fin 30) := [2,3,7,14,23,27,28]
private noncomputable def box396 : List (Fin 30) := [5,8,11,14,16,21,24]
private noncomputable def box397 : List (Fin 30) := [3,4,8,14,19,23,29]
private noncomputable def box398 : List (Fin 30) := [4,8,13,16,17,20,23]
private noncomputable def box399 : List (Fin 30) := [4,7,13,15,18,20,24]
private noncomputable def box400 : List (Fin 30) := [4,7,10,15,19,20,26]
private noncomputable def box401 : List (Fin 30) := [1,7,10,13,20,25,27]
private noncomputable def box402 : List (Fin 30) := [1,5,9,14,20,26,28]
private noncomputable def box403 : List (Fin 30) := [3,4,8,15,19,25,28]
private noncomputable def box404 : List (Fin 30) := [2,5,7,15,20,25,28]
private noncomputable def box405 : List (Fin 30) := [2,5,8,15,20,24,28]
private noncomputable def box406 : List (Fin 30) := [2,4,9,15,18,26,28]
private noncomputable def box407 : List (Fin 30) := [2,6,12,15,17,23,27]
private noncomputable def box408 : List (Fin 30) := [2,5,11,16,17,26,27]
private noncomputable def box409 : List (Fin 30) := [2,5,11,17,19,24,26]
private noncomputable def box410 : List (Fin 30) := [2,4,7,17,23,25,27]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(5490,box389),(2130,box390),(540,box391),(270,box392),(480,box393),(30,box394),(2370,box395),(6690,box396),(3900,box397),(660,box398),(10110,box17),(5190,box399),(210,box400),(5010,box401),(1860,box402),(30,box15),(2580,box403),(900,box404),(1500,box405),(660,box406),(5190,box23),(4380,box407),(1950,box408),(1950,box409),(1620,box410)] [] 15330
private theorem checked62 : leaf62.checkCount tally 6 475020 mask60 pos60 neg3 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg3 := SignCertificate.splitExcludes box366 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg3 := SignCertificate.splitExcludes box343 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg3 := SignCertificate.splitExcludes box332 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg3 := SignCertificate.splitExcludes box323 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg3 := SignCertificate.splitExcludes box312 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg3 := SignCertificate.splitExcludes box293 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg3 := SignCertificate.splitExcludes box280 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg3 := SignCertificate.splitExcludes box263 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg3 := SignCertificate.splitExcludes box250 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg3 := SignCertificate.splitExcludes box240 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg3 := SignCertificate.splitExcludes box225 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg3 := SignCertificate.splitExcludes box218 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos18 neg3 := SignCertificate.splitExcludes box211 (by decide) ok38 ok37
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg3 := SignCertificate.splitExcludes box86 (by decide) ok36 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg3 := SignCertificate.splitExcludes box75 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg3 := SignCertificate.splitExcludes box69 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg3 := SignCertificate.splitExcludes box50 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg3 := SignCertificate.splitExcludes box47 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 neg3 := SignCertificate.splitExcludes box37 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos4 neg3 := SignCertificate.splitExcludes box31 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.splitExcludes box24 (by decide) ok6 ok5
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box23 (by decide) region14 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok3 ok2
private noncomputable def box411 : List (Fin 30) := [1,4,6,13,17,24,25]
private noncomputable def pos64 := box411 :: pos0
private noncomputable def neg64 := box411 :: seedNeg
private noncomputable def mask64 := fullMask 1 box411 ||| mask0
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box411 ||| a) eq0
private noncomputable def box412 : List (Fin 30) := [5,6,9,15,19,22,29]
private noncomputable def box413 : List (Fin 30) := [3,5,11,17,21,22,29]
private noncomputable def box414 : List (Fin 30) := [2,9,10,15,21,22,29]
private noncomputable def box415 : List (Fin 30) := [3,10,11,14,20,21,28]
private noncomputable def box416 : List (Fin 30) := [3,8,9,11,20,28,29]
private noncomputable def box417 : List (Fin 30) := [3,9,11,15,19,20,29]
private noncomputable def box418 : List (Fin 30) := [3,7,10,15,20,22,28]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(30,box412),(30,box413),(90,box414),(330,box411),(90,box415),(210,box16),(30,box416),(30,box417),(60,box418)] [] 210
private theorem checked65 : leaf65.checkCount tally 6 475020 mask0 pos0 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos0 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq0 checked65
private noncomputable def box419 : List (Fin 30) := [0,4,14,17,20,24,27]
private noncomputable def pos66 := box419 :: pos64
private noncomputable def neg66 := box419 :: seedNeg
private noncomputable def mask66 := fullMask 1 box419 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box419 ||| a) eq64
private noncomputable def box420 : List (Fin 30) := [1,5,8,12,18,21,26]
private noncomputable def pos67 := box420 :: pos64
private noncomputable def neg67 := box420 :: neg66
private noncomputable def mask67 := fullMask 1 box420 ||| mask64
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box420 ||| a) eq64
private noncomputable def box421 : List (Fin 30) := [3,7,11,14,16,24,29]
private noncomputable def box422 : List (Fin 30) := [3,10,11,16,22,24,25]
private noncomputable def box423 : List (Fin 30) := [4,7,10,11,21,24,29]
private noncomputable def box424 : List (Fin 30) := [4,9,11,14,22,24,25]
private noncomputable def box425 : List (Fin 30) := [3,7,10,15,17,23,29]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(150,box419),(420,box420),(120,box421),(30,box422),(30,box423),(30,box424),(60,box16),(60,box425)] [] 210
private theorem checked68 : leaf68.checkCount tally 6 475020 mask64 pos64 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos64 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq64 checked68
private noncomputable def box426 : List (Fin 30) := [2,6,9,11,14,21,24]
private noncomputable def pos69 := box426 :: pos67
private noncomputable def neg69 := box426 :: neg66
private noncomputable def mask69 := fullMask 1 box426 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box426 ||| a) eq67
private noncomputable def box427 : List (Fin 30) := [4,5,10,13,19,25,29]
private noncomputable def box428 : List (Fin 30) := [3,5,8,16,19,27,29]
private noncomputable def box429 : List (Fin 30) := [1,5,13,17,20,28,29]
private noncomputable def box430 : List (Fin 30) := [1,5,13,18,22,25,29]
private noncomputable def box431 : List (Fin 30) := [1,5,10,19,23,26,29]
private noncomputable def box432 : List (Fin 30) := [4,5,7,16,20,28,29]
private noncomputable def box433 : List (Fin 30) := [3,5,7,17,22,26,29]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(150,box419),(360,box426),(30,box427),(30,box428),(30,box429),(30,box430),(30,box431),(180,box16),(30,box432),(30,box433)] [] 210
private theorem checked70 : leaf70.checkCount tally 6 475020 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box434 : List (Fin 30) := [1,7,10,12,15,18,25]
private noncomputable def pos71 := box434 :: pos69
private noncomputable def neg71 := box434 :: neg66
private noncomputable def mask71 := fullMask 1 box434 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box434 ||| a) eq69
private noncomputable def box435 : List (Fin 30) := [4,5,9,11,23,28,29]
private noncomputable def box436 : List (Fin 30) := [2,6,9,18,22,23,29]
private noncomputable def box437 : List (Fin 30) := [3,6,9,17,21,23,28]
private noncomputable def box438 : List (Fin 30) := [3,5,9,13,20,26,29]
private noncomputable def box439 : List (Fin 30) := [5,6,9,17,20,22,28]
private noncomputable def box440 : List (Fin 30) := [2,5,8,16,21,27,29]
private noncomputable def box441 : List (Fin 30) := [3,6,8,16,22,23,29]
private noncomputable def box442 : List (Fin 30) := [3,5,11,13,22,26,28]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(210,box419),(330,box434),(30,box435),(60,box436),(60,box437),(30,box438),(30,box439),(30,box440),(60,box441),(60,box442)] [] 210
private theorem checked72 : leaf72.checkCount tally 6 475020 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box443 : List (Fin 30) := [2,5,8,10,13,22,28]
private noncomputable def pos73 := box443 :: pos71
private noncomputable def neg73 := box443 :: neg66
private noncomputable def mask73 := fullMask 1 box443 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box443 ||| a) eq71
private noncomputable def box444 : List (Fin 30) := [6,7,13,15,19,21,26]
private noncomputable def box445 : List (Fin 30) := [8,11,16,17,20,21,23]
private noncomputable def box446 : List (Fin 30) := [1,9,12,16,21,23,29]
private noncomputable def box447 : List (Fin 30) := [3,6,13,17,18,21,29]
private noncomputable def box448 : List (Fin 30) := [3,11,16,18,20,21,25]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(210,box419),(360,box443),(180,box15),(30,box444),(30,box445),(30,box446),(30,box447),(30,box448)] [] 210
private theorem checked74 : leaf74.checkCount tally 6 475020 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box449 : List (Fin 30) := [0,2,7,18,22,25,28]
private noncomputable def pos75 := box449 :: pos73
private noncomputable def neg75 := box449 :: neg66
private noncomputable def mask75 := fullMask 1 box449 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box449 ||| a) eq73
private noncomputable def box450 : List (Fin 30) := [3,6,9,11,13,16,29]
private noncomputable def pos76 := box450 :: pos73
private noncomputable def neg76 := box450 :: neg75
private noncomputable def mask76 := fullMask 1 box450 ||| mask73
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box450 ||| a) eq73
private noncomputable def box451 : List (Fin 30) := [4,8,10,15,21,22,26]
private noncomputable def box452 : List (Fin 30) := [5,8,10,13,21,23,26]
private noncomputable def box453 : List (Fin 30) := [4,10,12,14,19,21,26]
private noncomputable def box454 : List (Fin 30) := [4,6,12,15,21,23,26]
private noncomputable def box455 : List (Fin 30) := [5,9,12,15,19,21,25]
private noncomputable def box456 : List (Fin 30) := [5,8,10,15,18,23,26]
private noncomputable def box457 : List (Fin 30) := [8,10,12,15,20,21,24]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(210,box449),(210,box450),(30,box451),(180,box419),(60,box16),(30,box452),(30,box453),(30,box454),(60,box455),(60,box456),(30,box457)] [(30,box4)] 210
private theorem checked77 : leaf77.checkCount tally 6 475020 mask73 pos73 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos73 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq73 checked77
private noncomputable def box458 : List (Fin 30) := [3,5,10,14,16,20,23]
private noncomputable def pos78 := box458 :: pos76
private noncomputable def neg78 := box458 :: neg75
private noncomputable def mask78 : Nat := unionDigits% 30 1 1 seedMask [0,6,10,12,18,22,29] [1,4,6,13,17,24,25] [1,5,8,12,18,21,26] [2,6,9,11,14,21,24] [1,7,10,12,15,18,25] [2,5,8,10,13,22,28] [3,6,9,11,13,16,29] [3,5,10,14,16,20,23]
private theorem cached78 : fullMask 1 box458 ||| mask76 = mask78 := by decide +kernel
private theorem eq78 : fullUnion 1 pos78 = mask78 := (congrArg (fun a => fullMask 1 box458 ||| a) eq76).trans cached78
private noncomputable def box459 : List (Fin 30) := [2,9,10,13,19,27,28]
private noncomputable def box460 : List (Fin 30) := [5,7,8,12,22,25,28]
private noncomputable def box461 : List (Fin 30) := [1,9,11,13,20,27,29]
private noncomputable def box462 : List (Fin 30) := [4,7,9,13,17,24,29]
private noncomputable def box463 : List (Fin 30) := [4,6,9,13,18,24,29]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(30,box459),(30,box460),(180,box449),(150,box15),(330,box458),(90,box461),(30,box462),(60,box463)] [] 210
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box464 : List (Fin 30) := [5,9,10,11,13,19,21]
private noncomputable def pos80 := box464 :: pos78
private noncomputable def neg80 := box464 :: neg75
private noncomputable def mask80 := fullMask 1 box464 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box464 ||| a) eq78
private noncomputable def box465 : List (Fin 30) := [4,6,14,16,17,23,27]
private noncomputable def box466 : List (Fin 30) := [4,8,12,14,16,24,27]
private noncomputable def box467 : List (Fin 30) := [3,6,11,15,17,23,29]
private noncomputable def box468 : List (Fin 30) := [1,6,8,15,24,27,29]
private noncomputable def box469 : List (Fin 30) := [3,6,13,15,21,24,26]
private noncomputable def box470 : List (Fin 30) := [3,6,13,14,16,25,29]
private noncomputable def box471 : List (Fin 30) := [6,8,11,15,16,24,26]
private noncomputable def box472 : List (Fin 30) := [3,4,8,16,22,25,29]
private noncomputable def box473 : List (Fin 30) := [3,6,8,16,20,23,29]
private noncomputable def box474 : List (Fin 30) := [3,6,11,16,22,24,26]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(630,box449),(630,box464),(30,box465),(360,box419),(90,box466),(240,box467),(60,box468),(30,box469),(120,box470),(60,box471),(120,box15),(150,box472),(60,box473),(90,box16),(30,box474)] [] 630
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box475 : List (Fin 30) := [6,9,11,12,15,16,21]
private noncomputable def pos82 := box475 :: pos80
private noncomputable def neg82 := box475 :: neg75
private noncomputable def mask82 := fullMask 1 box475 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box475 ||| a) eq80
private noncomputable def box476 : List (Fin 30) := [3,5,9,13,21,24,29]
private noncomputable def box477 : List (Fin 30) := [4,5,8,13,19,26,29]
private noncomputable def box478 : List (Fin 30) := [3,5,7,14,20,27,29]
private noncomputable def box479 : List (Fin 30) := [3,5,10,13,18,26,29]
private noncomputable def box480 : List (Fin 30) := [4,5,10,13,20,23,29]
private noncomputable def box481 : List (Fin 30) := [3,8,10,15,18,23,27]
private noncomputable def box482 : List (Fin 30) := [4,8,10,14,19,23,26]
private noncomputable def box483 : List (Fin 30) := [3,5,13,16,19,24,27]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(840,box449),(120,box476),(690,box475),(60,box16),(450,box419),(90,box477),(30,box478),(180,box479),(90,box480),(30,box481),(150,box482),(60,box483)] [(90,box9)] 630
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box484 : List (Fin 30) := [3,8,10,12,16,20,23]
private noncomputable def pos84 := box484 :: pos82
private noncomputable def neg84 := box484 :: neg75
private noncomputable def mask84 := fullMask 1 box484 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box484 ||| a) eq82
private noncomputable def box485 : List (Fin 30) := [4,5,9,12,18,27,29]
private noncomputable def box486 : List (Fin 30) := [1,5,14,15,19,26,29]
private noncomputable def box487 : List (Fin 30) := [5,6,9,14,21,23,27]
private noncomputable def box488 : List (Fin 30) := [1,6,11,15,19,26,29]
private noncomputable def box489 : List (Fin 30) := [4,6,11,14,17,26,27]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(210,box449),(330,box484),(30,box485),(90,box486),(30,box419),(60,box487),(90,box488),(60,box489)] [] 210
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box490 : List (Fin 30) := [2,3,5,10,14,24,29]
private noncomputable def pos86 := box490 :: pos84
private noncomputable def neg86 := box490 :: neg75
private noncomputable def mask86 := fullMask 1 box490 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box490 ||| a) eq84
private noncomputable def box491 : List (Fin 30) := [1,6,11,18,20,25,28]
private noncomputable def box492 : List (Fin 30) := [4,6,11,15,19,21,28]
private noncomputable def box493 : List (Fin 30) := [4,9,11,17,20,21,25]
private noncomputable def box494 : List (Fin 30) := [4,8,11,15,19,21,26]
private noncomputable def box495 : List (Fin 30) := [1,9,13,16,21,22,28]
private noncomputable def box496 : List (Fin 30) := [6,9,12,13,17,22,26]
private noncomputable def box497 : List (Fin 30) := [5,6,9,16,20,22,27]
private noncomputable def box498 : List (Fin 30) := [4,7,11,17,20,22,25]
private noncomputable def box499 : List (Fin 30) := [1,7,13,17,20,23,28]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(210,box490),(30,box491),(30,box449),(90,box15),(150,box16),(30,box492),(30,box493),(90,box494),(60,box495),(30,box496),(60,box497),(30,box498),(60,box499)] [] 210
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box500 : List (Fin 30) := [2,5,9,14,17,20,25]
private noncomputable def pos88 := box500 :: pos86
private noncomputable def neg88 := box500 :: neg75
private noncomputable def mask88 := fullMask 1 box500 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box500 ||| a) eq86
private noncomputable def box501 : List (Fin 30) := [1,7,11,15,21,23,29]
private noncomputable def box502 : List (Fin 30) := [1,8,11,13,21,24,29]
private noncomputable def box503 : List (Fin 30) := [1,4,13,16,23,24,29]
private noncomputable def box504 : List (Fin 30) := [1,4,12,13,23,28,29]
private noncomputable def box505 : List (Fin 30) := [4,7,10,12,18,24,28]
private noncomputable def box506 : List (Fin 30) := [4,7,11,13,16,24,28]
private noncomputable def box507 : List (Fin 30) := [1,6,11,12,22,27,29]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(390,box500),(90,box449),(30,box501),(90,box502),(30,box503),(120,box16),(30,box504),(30,box505),(60,box506),(30,box507)] [] 210
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box508 : List (Fin 30) := [1,3,5,13,18,22,29]
private noncomputable def pos90 := box508 :: pos88
private noncomputable def neg90 := box508 :: neg75
private noncomputable def mask90 := fullMask 1 box508 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box508 ||| a) eq88
private noncomputable def box509 : List (Fin 30) := [2,6,12,14,20,23,28]
private noncomputable def box510 : List (Fin 30) := [2,8,11,12,21,24,28]
private noncomputable def box511 : List (Fin 30) := [4,9,11,12,20,24,26]
private noncomputable def box512 : List (Fin 30) := [4,7,10,14,16,24,28]
private noncomputable def box513 : List (Fin 30) := [4,9,12,14,18,21,26]
private noncomputable def box514 : List (Fin 30) := [6,8,11,15,17,21,26]
private noncomputable def box515 : List (Fin 30) := [6,9,10,14,19,21,26]
private noncomputable def box516 : List (Fin 30) := [2,9,10,15,20,23,27]
private noncomputable def box517 : List (Fin 30) := [2,9,11,15,17,23,28]
private noncomputable def box518 : List (Fin 30) := [6,9,11,14,17,24,25]
private noncomputable def box519 : List (Fin 30) := [4,9,11,16,20,21,25]
private noncomputable def box520 : List (Fin 30) := [2,6,10,17,20,24,27]
private noncomputable def box521 : List (Fin 30) := [6,9,11,13,17,21,27]
private noncomputable def box522 : List (Fin 30) := [5,9,10,12,16,24,28]
private noncomputable def box523 : List (Fin 30) := [6,7,9,14,17,24,27]
private noncomputable def box524 : List (Fin 30) := [4,8,10,13,17,24,27]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(360,box509),(1140,box449),(3600,box508),(300,box510),(240,box511),(900,box512),(60,box513),(1260,box15),(1350,box514),(450,box515),(660,box516),(240,box517),(960,box16),(240,box419),(30,box518),(930,box519),(420,box520),(270,box521),(420,box522),(60,box523),(750,box524)] [(240,box17)] 3360
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box525 : List (Fin 30) := [1,3,9,15,20,21,26]
private noncomputable def pos92 := box525 :: pos90
private noncomputable def neg92 := box525 :: neg75
private noncomputable def mask92 := fullMask 1 box525 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box525 ||| a) eq90
private noncomputable def box526 : List (Fin 30) := [2,6,11,15,17,24,29]
private noncomputable def box527 : List (Fin 30) := [2,6,11,14,16,27,29]
private noncomputable def box528 : List (Fin 30) := [4,9,12,13,19,24,25]
private noncomputable def box529 : List (Fin 30) := [5,6,11,12,17,23,29]
private noncomputable def box530 : List (Fin 30) := [4,6,11,14,17,23,28]
private noncomputable def box531 : List (Fin 30) := [2,6,12,14,18,23,29]
private noncomputable def box532 : List (Fin 30) := [4,5,11,14,17,23,29]
private noncomputable def box533 : List (Fin 30) := [4,6,12,13,16,23,29]
private noncomputable def box534 : List (Fin 30) := [6,8,11,13,18,19,29]
private noncomputable def box535 : List (Fin 30) := [4,7,11,14,16,24,27]
private noncomputable def box536 : List (Fin 30) := [2,8,11,14,18,23,28]
private noncomputable def box537 : List (Fin 30) := [5,8,10,14,19,24,25]
private noncomputable def box538 : List (Fin 30) := [5,7,12,13,17,22,27]
private noncomputable def box539 : List (Fin 30) := [5,6,10,13,19,22,28]
private noncomputable def box540 : List (Fin 30) := [5,8,11,14,17,19,29]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(90,box526),(30,box527),(420,box449),(630,box525),(60,box528),(90,box529),(30,box530),(60,box531),(60,box532),(150,box533),(30,box534),(180,box524),(210,box16),(150,box535),(30,box536),(150,box537),(60,box538),(150,box539),(120,box540)] [] 630
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box541 : List (Fin 30) := [1,2,5,10,21,25,28]
private noncomputable def pos94 := box541 :: pos92
private noncomputable def neg94 := box541 :: neg75
private noncomputable def mask94 : Nat := unionDigits% 30 1 1 mask78 [5,9,10,11,13,19,21] [6,9,11,12,15,16,21] [3,8,10,12,16,20,23] [2,3,5,10,14,24,29] [2,5,9,14,17,20,25] [1,3,5,13,18,22,29] [1,3,9,15,20,21,26] [1,2,5,10,21,25,28]
private theorem cached94 : fullMask 1 box541 ||| mask92 = mask94 := by decide +kernel
private theorem eq94 : fullUnion 1 pos94 = mask94 := (congrArg (fun a => fullMask 1 box541 ||| a) eq92).trans cached94
private noncomputable def box542 : List (Fin 30) := [3,7,14,15,17,20,29]
private noncomputable def box543 : List (Fin 30) := [5,9,12,14,18,20,26]
private noncomputable def box544 : List (Fin 30) := [6,9,12,13,16,19,29]
private noncomputable def box545 : List (Fin 30) := [4,7,9,15,19,22,27]
private noncomputable def box546 : List (Fin 30) := [4,9,13,15,19,22,24]
private noncomputable def box547 : List (Fin 30) := [6,7,10,13,18,20,29]
private noncomputable def box548 : List (Fin 30) := [6,8,11,15,19,23,24]
private noncomputable def box549 : List (Fin 30) := [4,7,10,16,19,22,26]
private noncomputable def box550 : List (Fin 30) := [4,7,11,13,17,23,27]
private noncomputable def box551 : List (Fin 30) := [7,9,13,16,17,19,26]
private noncomputable def box552 : List (Fin 30) := [6,9,11,16,17,20,26]
private noncomputable def box553 : List (Fin 30) := [5,7,11,14,17,23,26]
private noncomputable def box554 : List (Fin 30) := [4,8,10,13,19,20,29]
private noncomputable def box555 : List (Fin 30) := [3,7,8,12,20,24,29]
private noncomputable def box556 : List (Fin 30) := [7,8,9,13,19,20,29]
private noncomputable def box557 : List (Fin 30) := [4,6,8,13,18,24,29]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(1980,box542),(720,box543),(1110,box419),(7770,box541),(270,box544),(4650,box16),(90,box545),(3630,box546),(480,box547),(60,box548),(270,box549),(30,box550),(330,box551),(360,box552),(2070,box553),(720,box554),(120,box555),(390,box556),(30,box557),(120,box15)] [] 5880
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box558 : List (Fin 30) := [3,4,10,13,14,20,27]
private noncomputable def pos96 := box558 :: pos94
private noncomputable def neg96 := box558 :: neg75
private noncomputable def mask96 := fullMask 1 box558 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box558 ||| a) eq94
private noncomputable def box559 : List (Fin 30) := [6,8,11,15,18,21,25]
private noncomputable def box560 : List (Fin 30) := [5,8,11,16,19,22,24]
private noncomputable def box561 : List (Fin 30) := [5,6,9,15,21,23,26]
private noncomputable def box562 : List (Fin 30) := [4,6,9,17,19,24,26]
private noncomputable def box563 : List (Fin 30) := [6,9,12,15,17,23,24]
private noncomputable def box564 : List (Fin 30) := [1,6,11,16,21,23,29]
private noncomputable def box565 : List (Fin 30) := [1,7,11,16,19,23,29]
private noncomputable def box566 : List (Fin 30) := [1,8,10,17,19,23,29]
private noncomputable def box567 : List (Fin 30) := [6,9,11,15,16,21,26]
private noncomputable def box568 : List (Fin 30) := [2,8,11,17,19,23,26]
private noncomputable def box569 : List (Fin 30) := [2,9,11,15,19,24,26]
private noncomputable def box570 : List (Fin 30) := [4,9,11,16,17,21,26]
private noncomputable def box571 : List (Fin 30) := [4,7,9,12,17,23,29]
private noncomputable def box572 : List (Fin 30) := [4,6,8,12,19,24,29]
private noncomputable def box573 : List (Fin 30) := [5,9,12,15,19,21,24]
private noncomputable def box574 : List (Fin 30) := [1,8,12,16,17,24,29]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(210,box15),(990,box449),(60,box559),(1110,box558),(90,box560),(180,box561),(180,box562),(150,box563),(330,box564),(90,box565),(150,box566),(90,box567),(30,box568),(30,box569),(120,box570),(90,box571),(60,box572),(210,box573),(330,box574)] [] 1050
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box575 : List (Fin 30) := [4,6,9,13,15,17,26]
private noncomputable def pos98 := box575 :: pos96
private noncomputable def neg98 := box575 :: neg75
private noncomputable def mask98 := fullMask 1 box575 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box575 ||| a) eq96
private noncomputable def box576 : List (Fin 30) := [3,9,11,12,20,21,29]
private noncomputable def box577 : List (Fin 30) := [3,9,11,17,21,23,24]
private noncomputable def box578 : List (Fin 30) := [1,5,10,17,21,24,29]
private noncomputable def box579 : List (Fin 30) := [1,6,11,14,21,24,29]
private noncomputable def box580 : List (Fin 30) := [3,11,14,16,20,21,24]
private noncomputable def box581 : List (Fin 30) := [3,5,12,14,22,23,27]
private noncomputable def box582 : List (Fin 30) := [3,5,11,13,20,24,28]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(210,box449),(270,box575),(60,box576),(30,box577),(60,box578),(30,box579),(30,box580),(120,box16),(30,box581),(60,box582)] [] 210
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box583 : List (Fin 30) := [1,3,8,13,19,24,27]
private noncomputable def pos100 := box583 :: pos98
private noncomputable def neg100 := box583 :: neg75
private noncomputable def mask100 := fullMask 1 box583 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box583 ||| a) eq98
private noncomputable def box584 : List (Fin 30) := [5,9,11,14,17,21,26]
private noncomputable def box585 : List (Fin 30) := [5,10,11,15,17,21,25]
private noncomputable def box586 : List (Fin 30) := [5,6,11,15,17,20,29]
private noncomputable def box587 : List (Fin 30) := [4,6,9,16,21,23,26]
private noncomputable def box588 : List (Fin 30) := [4,6,12,14,20,22,26]
private noncomputable def box589 : List (Fin 30) := [4,9,10,15,19,21,26]
private noncomputable def box590 : List (Fin 30) := [4,10,11,14,16,23,26]
private noncomputable def box591 : List (Fin 30) := [2,8,10,15,17,22,29]
private noncomputable def box592 : List (Fin 30) := [4,10,13,15,16,21,26]
private noncomputable def box593 : List (Fin 30) := [6,9,10,12,16,21,29]
private noncomputable def box594 : List (Fin 30) := [5,8,11,12,16,21,29]
private noncomputable def box595 : List (Fin 30) := [4,7,9,15,17,21,29]
private noncomputable def box596 : List (Fin 30) := [5,9,12,15,17,20,26]
private noncomputable def box597 : List (Fin 30) := [2,6,9,14,20,23,29]
private noncomputable def box598 : List (Fin 30) := [4,5,10,12,20,23,29]
private noncomputable def box599 : List (Fin 30) := [5,7,12,15,17,21,26]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(1050,box449),(1470,box583),(90,box584),(420,box585),(450,box586),(90,box587),(390,box588),(30,box589),(420,box590),(30,box591),(180,box592),(150,box593),(90,box594),(210,box595),(60,box596),(420,box16),(390,box597),(150,box598),(210,box599)] [] 1470
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box600 : List (Fin 30) := [1,6,11,15,19,21,24]
private noncomputable def pos102 := box600 :: pos100
private noncomputable def neg102 := box600 :: neg75
private noncomputable def mask102 := fullMask 1 box600 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box600 ||| a) eq100
private noncomputable def box601 : List (Fin 30) := [2,5,11,14,19,23,29]
private noncomputable def box602 : List (Fin 30) := [4,5,8,12,17,27,29]
private noncomputable def box603 : List (Fin 30) := [3,5,9,14,16,27,29]
private noncomputable def box604 : List (Fin 30) := [3,4,9,16,17,26,29]
private noncomputable def box605 : List (Fin 30) := [5,9,10,13,17,23,26]
private noncomputable def box606 : List (Fin 30) := [4,8,10,14,16,23,27]
private noncomputable def box607 : List (Fin 30) := [3,8,10,13,18,22,28]
private noncomputable def box608 : List (Fin 30) := [3,4,9,13,19,26,29]
private noncomputable def box609 : List (Fin 30) := [3,9,12,13,17,20,29]
private noncomputable def box610 : List (Fin 30) := [4,10,12,13,18,20,27]
private noncomputable def box611 : List (Fin 30) := [4,7,12,13,19,20,28]
private noncomputable def box612 : List (Fin 30) := [3,9,13,14,17,22,26]
private noncomputable def box613 : List (Fin 30) := [3,5,7,14,18,26,29]
private noncomputable def box614 : List (Fin 30) := [5,8,12,14,18,20,26]
private noncomputable def box615 : List (Fin 30) := [3,8,12,14,17,23,26]
private noncomputable def box616 : List (Fin 30) := [4,8,10,13,16,25,27]
private noncomputable def box617 : List (Fin 30) := [3,5,13,16,20,23,26]
private noncomputable def box618 : List (Fin 30) := [4,5,10,12,16,26,29]
private noncomputable def box619 : List (Fin 30) := [2,4,13,16,20,26,27]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(30,box601),(1380,box449),(1470,box600),(210,box602),(330,box603),(90,box604),(90,box16),(450,box605),(600,box606),(60,box607),(150,box608),(450,box609),(90,box610),(30,box611),(30,box612),(60,box613),(180,box614),(240,box615),(90,box616),(60,box617),(150,box618),(60,box619)] [] 1470
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box620 : List (Fin 30) := [5,7,10,12,15,18,24]
private noncomputable def pos104 := box620 :: pos102
private noncomputable def neg104 := box620 :: neg75
private noncomputable def mask104 := fullMask 1 box620 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box620 ||| a) eq102
private noncomputable def box621 : List (Fin 30) := [3,6,13,16,17,22,27]
private noncomputable def box622 : List (Fin 30) := [4,6,11,13,17,21,29]
private noncomputable def box623 : List (Fin 30) := [3,4,8,17,20,23,29]
private noncomputable def box624 : List (Fin 30) := [3,6,11,13,19,21,29]
private noncomputable def box625 : List (Fin 30) := [1,6,9,13,20,26,29]
private noncomputable def box626 : List (Fin 30) := [1,6,8,14,20,26,29]
private noncomputable def box627 : List (Fin 30) := [3,6,11,14,17,23,28]
private noncomputable def box628 : List (Fin 30) := [1,4,11,14,20,26,29]
private noncomputable def box629 : List (Fin 30) := [1,3,9,16,23,26,29]
private noncomputable def box630 : List (Fin 30) := [2,8,13,16,20,21,26]
private noncomputable def box631 : List (Fin 30) := [3,6,9,14,18,23,28]
private noncomputable def box632 : List (Fin 30) := [2,9,13,14,17,21,28]
private noncomputable def box633 : List (Fin 30) := [2,6,9,17,21,23,27]
private noncomputable def box634 : List (Fin 30) := [4,9,11,14,16,21,27]
private noncomputable def box635 : List (Fin 30) := [4,6,9,13,20,23,27]
private noncomputable def box636 : List (Fin 30) := [4,9,14,16,20,21,23]
private noncomputable def box637 : List (Fin 30) := [1,6,11,17,21,23,28]
private noncomputable def box638 : List (Fin 30) := [3,8,13,14,17,22,26]
private noncomputable def box639 : List (Fin 30) := [3,9,11,13,17,22,27]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(8310,box449),(11970,box620),(2220,box621),(3660,box419),(90,box622),(30,box623),(3000,box624),(210,box625),(120,box626),(90,box627),(3600,box628),(4920,box629),(1950,box630),(270,box631),(570,box632),(1140,box633),(2190,box634),(2100,box635),(300,box636),(390,box16),(2730,box637),(1170,box638),(270,box639)] [] 11970
private theorem checked105 : leaf105.checkCount tally 6 475020 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box640 : List (Fin 30) := [1,6,9,14,19,23,26]
private noncomputable def pos106 := box640 :: pos104
private noncomputable def neg106 := box640 :: neg75
private noncomputable def mask106 := fullMask 1 box640 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box640 ||| a) eq104
private noncomputable def box641 : List (Fin 30) := [2,4,12,15,20,24,28]
private noncomputable def box642 : List (Fin 30) := [4,8,10,13,16,23,27]
private noncomputable def box643 : List (Fin 30) := [3,8,12,16,19,21,25]
private noncomputable def box644 : List (Fin 30) := [3,5,11,13,20,24,27]
private noncomputable def box645 : List (Fin 30) := [3,5,13,15,17,21,29]
private noncomputable def box646 : List (Fin 30) := [2,5,10,12,20,24,29]
private noncomputable def box647 : List (Fin 30) := [4,5,11,15,17,24,27]
private noncomputable def box648 : List (Fin 30) := [4,7,8,12,16,24,29]
private noncomputable def box649 : List (Fin 30) := [4,7,12,13,16,20,29]
private noncomputable def box650 : List (Fin 30) := [3,8,11,15,16,20,29]
private noncomputable def box651 : List (Fin 30) := [5,7,11,13,16,21,28]
private noncomputable def box652 : List (Fin 30) := [5,9,11,12,16,21,28]
private noncomputable def box653 : List (Fin 30) := [4,6,10,16,17,21,28]
private noncomputable def box654 : List (Fin 30) := [4,8,11,13,17,21,27]
private noncomputable def box655 : List (Fin 30) := [3,10,12,15,17,22,25]
private noncomputable def box656 : List (Fin 30) := [3,10,12,16,20,21,24]
private noncomputable def box657 : List (Fin 30) := [3,5,12,15,20,22,27]
private noncomputable def box658 : List (Fin 30) := [4,5,10,15,18,21,29]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(330,box641),(23250,box449),(4410,box642),(660,box643),(30780,box640),(6450,box644),(6900,box645),(6960,box646),(960,box647),(4380,box16),(3030,box419),(2670,box648),(2220,box649),(7890,box650),(30,box651),(4680,box652),(2370,box653),(10650,box654),(6750,box655),(1350,box656),(660,box657),(4020,box658)] [] 30660
private theorem checked107 : leaf107.checkCount tally 6 475020 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box659 : List (Fin 30) := [1,4,6,15,19,24,29]
private noncomputable def pos108 := box659 :: pos106
private noncomputable def neg108 := box659 :: neg75
private noncomputable def mask108 := fullMask 1 box659 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box659 ||| a) eq106
private noncomputable def box660 : List (Fin 30) := [3,9,11,13,17,23,26]
private noncomputable def box661 : List (Fin 30) := [3,8,11,14,17,21,27]
private noncomputable def box662 : List (Fin 30) := [5,8,12,15,16,20,26]
private noncomputable def box663 : List (Fin 30) := [8,10,11,13,16,20,26]
private noncomputable def box664 : List (Fin 30) := [5,9,10,14,18,21,25]
private noncomputable def box665 : List (Fin 30) := [5,9,10,13,18,22,25]
private noncomputable def box666 : List (Fin 30) := [5,9,13,14,20,21,23]
private noncomputable def box667 : List (Fin 30) := [5,7,10,12,16,22,28]
private noncomputable def box668 : List (Fin 30) := [5,7,10,12,20,21,27]
private noncomputable def box669 : List (Fin 30) := [2,8,12,14,17,21,28]
private noncomputable def box670 : List (Fin 30) := [2,5,10,14,20,26,27]
private noncomputable def box671 : List (Fin 30) := [3,9,12,14,16,21,27]
private noncomputable def leaf109 : SignCertificate.Tree 30 := .leaf [(150,box449),(120,box660),(60,box661),(210,box659),(30,box662),(30,box663),(30,box664),(30,box665),(30,box666),(30,box667),(60,box16),(30,box668),(30,box669),(30,box670),(30,box671)] [] 210
private theorem checked109 : leaf109.checkCount tally 6 475020 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 29 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box672 : List (Fin 30) := [1,9,12,14,19,21,27]
private noncomputable def pos110 := box672 :: pos108
private noncomputable def neg110 := box672 :: neg75
private noncomputable def mask110 : Nat := unionDigits% 30 1 1 mask94 [3,4,10,13,14,20,27] [4,6,9,13,15,17,26] [1,3,8,13,19,24,27] [1,6,11,15,19,21,24] [5,7,10,12,15,18,24] [1,6,9,14,19,23,26] [1,4,6,15,19,24,29] [1,9,12,14,19,21,27]
private theorem cached110 : fullMask 1 box672 ||| mask108 = mask110 := by decide +kernel
private theorem eq110 : fullUnion 1 pos110 = mask110 := (congrArg (fun a => fullMask 1 box672 ||| a) eq108).trans cached110
private noncomputable def box673 : List (Fin 30) := [4,6,8,12,16,23,29]
private noncomputable def box674 : List (Fin 30) := [4,6,12,16,20,21,24]
private noncomputable def box675 : List (Fin 30) := [3,5,11,13,18,24,27]
private noncomputable def box676 : List (Fin 30) := [3,6,11,13,17,23,27]
private noncomputable def box677 : List (Fin 30) := [5,8,13,15,17,21,23]
private noncomputable def box678 : List (Fin 30) := [2,8,13,15,19,20,26]
private noncomputable def box679 : List (Fin 30) := [3,5,8,16,17,24,28]
private noncomputable def box680 : List (Fin 30) := [3,5,9,14,21,24,26]
private noncomputable def box681 : List (Fin 30) := [3,5,10,15,19,24,26]
private noncomputable def box682 : List (Fin 30) := [3,5,10,15,16,22,29]
private noncomputable def box683 : List (Fin 30) := [4,9,11,14,16,20,26]
private noncomputable def box684 : List (Fin 30) := [1,5,10,13,19,26,29]
private noncomputable def box685 : List (Fin 30) := [1,8,13,16,18,24,26]
private noncomputable def box686 : List (Fin 30) := [1,8,10,15,17,23,29]
private noncomputable def box687 : List (Fin 30) := [5,6,10,13,16,20,29]
private noncomputable def box688 : List (Fin 30) := [5,8,11,13,17,23,24]
private noncomputable def box689 : List (Fin 30) := [3,4,8,13,20,24,29]
private noncomputable def box690 : List (Fin 30) := [3,5,8,11,19,24,29]
private noncomputable def box691 : List (Fin 30) := [4,7,11,15,16,21,26]
private noncomputable def box692 : List (Fin 30) := [4,8,10,15,20,21,24]
private noncomputable def box693 : List (Fin 30) := [4,9,11,15,17,21,24]
private noncomputable def box694 : List (Fin 30) := [3,8,12,15,17,21,25]
private noncomputable def box695 : List (Fin 30) := [3,6,8,15,20,24,26]
private noncomputable def box696 : List (Fin 30) := [4,6,12,15,17,21,26]
private noncomputable def box697 : List (Fin 30) := [1,5,13,15,20,24,28]
private noncomputable def leaf111 : SignCertificate.Tree 30 := .leaf [(35880,box449),(9000,box673),(2130,box419),(3450,box674),(930,box675),(13410,box676),(450,box677),(1710,box678),(21120,box672),(720,box679),(2160,box680),(11010,box681),(1710,box682),(12180,box683),(4350,box684),(780,box685),(9930,box686),(8040,box687),(4800,box688),(2130,box689),(2430,box690),(1710,box691),(2550,box692),(2130,box693),(1710,box694),(1380,box695),(2310,box696),(990,box697)] [] 37590
private theorem checked111 : leaf111.checkCount tally 6 475020 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 29 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box698 : List (Fin 30) := [1,5,10,16,20,24,26]
private noncomputable def box699 : List (Fin 30) := [1,5,10,15,20,22,28]
private noncomputable def box700 : List (Fin 30) := [1,5,10,14,19,25,27]
private noncomputable def box701 : List (Fin 30) := [1,5,10,13,19,22,29]
private noncomputable def box702 : List (Fin 30) := [1,5,10,12,19,26,27]
private noncomputable def box703 : List (Fin 30) := [2,5,8,15,17,21,28]
private noncomputable def box704 : List (Fin 30) := [0,5,14,17,20,22,27]
private noncomputable def box705 : List (Fin 30) := [0,6,7,14,22,24,29]
private noncomputable def box706 : List (Fin 30) := [0,6,8,13,22,26,27]
private noncomputable def box707 : List (Fin 30) := [3,4,11,16,17,22,25]
private noncomputable def box708 : List (Fin 30) := [3,4,13,16,18,20,25]
private noncomputable def box709 : List (Fin 30) := [3,4,11,13,20,23,24]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(30,box698),(30,box699),(60,box700),(90,box701),(450,box702),(630,box703),(90,box704),(390,box705),(150,box706),(300,box707),(270,box708),(210,box709)] [] 630
private theorem checked112 : leaf112.checkCount tally 6 475020 mask110 pos110 neg75 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos110 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq110 checked112
private theorem ok110 : SignCertificate.Excludes 29 6 pos108 neg75 := SignCertificate.splitExcludes box672 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 29 6 pos106 neg75 := SignCertificate.splitExcludes box659 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 neg75 := SignCertificate.splitExcludes box640 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 neg75 := SignCertificate.splitExcludes box620 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 neg75 := SignCertificate.splitExcludes box600 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 neg75 := SignCertificate.splitExcludes box583 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg75 := SignCertificate.splitExcludes box575 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg75 := SignCertificate.splitExcludes box558 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg75 := SignCertificate.splitExcludes box541 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg75 := SignCertificate.splitExcludes box525 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg75 := SignCertificate.splitExcludes box508 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg75 := SignCertificate.splitExcludes box500 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg75 := SignCertificate.splitExcludes box490 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg75 := SignCertificate.splitExcludes box484 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg75 := SignCertificate.splitExcludes box475 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg75 := SignCertificate.splitExcludes box464 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg75 := SignCertificate.splitExcludes box458 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos73 neg75 := SignCertificate.splitExcludes box450 (by decide) ok78 ok77
private noncomputable def box710 : List (Fin 30) := [1,2,5,10,20,24,29]
private noncomputable def pos113 := box710 :: pos75
private noncomputable def neg113 := box710 :: neg66
private noncomputable def mask113 : Nat := unionDigits% 30 1 1 seedMask [0,6,10,12,18,22,29] [1,4,6,13,17,24,25] [1,5,8,12,18,21,26] [2,6,9,11,14,21,24] [1,7,10,12,15,18,25] [2,5,8,10,13,22,28] [0,2,7,18,22,25,28] [1,2,5,10,20,24,29]
private theorem cached113 : fullMask 1 box710 ||| mask75 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box710 ||| a) eq75).trans cached113
private noncomputable def box711 : List (Fin 30) := [3,8,13,16,18,22,26]
private noncomputable def box712 : List (Fin 30) := [6,9,12,14,18,21,25]
private noncomputable def box713 : List (Fin 30) := [4,7,11,13,17,23,28]
private noncomputable def box714 : List (Fin 30) := [4,7,9,15,19,22,28]
private noncomputable def box715 : List (Fin 30) := [3,7,9,16,21,22,28]
private noncomputable def box716 : List (Fin 30) := [5,6,11,15,17,22,28]
private noncomputable def box717 : List (Fin 30) := [4,6,9,15,19,25,27]
private noncomputable def box718 : List (Fin 30) := [3,8,12,14,17,22,28]
private noncomputable def box719 : List (Fin 30) := [3,9,12,15,17,21,28]
private noncomputable def box720 : List (Fin 30) := [3,10,11,14,18,22,27]
private noncomputable def box721 : List (Fin 30) := [5,9,11,15,17,21,26]
private noncomputable def box722 : List (Fin 30) := [5,9,11,14,17,22,26]
private noncomputable def box723 : List (Fin 30) := [4,6,13,15,21,22,26]
private noncomputable def box724 : List (Fin 30) := [4,6,11,14,19,22,28]
private noncomputable def box725 : List (Fin 30) := [4,9,13,15,19,21,25]
private noncomputable def box726 : List (Fin 30) := [4,7,13,14,17,22,27]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(450,box419),(7380,box711),(41220,box710),(6450,box712),(14820,box15),(8280,box713),(1590,box714),(5340,box715),(25950,box16),(630,box716),(2190,box717),(900,box718),(5190,box719),(1440,box720),(4590,box721),(5550,box722),(1890,box723),(12300,box724),(3330,box725),(4200,box726)] [(6990,box17)] 34230
private theorem checked114 : leaf114.checkCount tally 6 475020 mask75 pos75 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos75 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq75 checked114
private theorem ok113 : SignCertificate.Excludes 29 6 pos75 neg66 := SignCertificate.splitExcludes box710 (by decide) region15 ok114
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg66 := SignCertificate.splitExcludes box449 (by decide) ok113 ok76
private theorem ok73 : SignCertificate.Excludes 29 6 pos71 neg66 := SignCertificate.splitExcludes box443 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 29 6 pos69 neg66 := SignCertificate.splitExcludes box434 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg66 := SignCertificate.splitExcludes box426 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.splitExcludes box420 (by decide) ok69 ok68
private noncomputable def box727 : List (Fin 30) := [1,5,8,13,16,20,26]
private noncomputable def pos116 := box727 :: pos66
private noncomputable def neg116 := box727 :: seedNeg
private noncomputable def mask116 := fullMask 1 box727 ||| mask66
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box727 ||| a) eq66
private noncomputable def box728 : List (Fin 30) := [4,7,9,11,21,24,29]
private noncomputable def box729 : List (Fin 30) := [3,10,11,16,21,23,25]
private noncomputable def box730 : List (Fin 30) := [3,4,10,18,21,24,29]
private noncomputable def box731 : List (Fin 30) := [4,11,14,15,21,22,24]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(330,box15),(90,box728),(870,box727),(90,box729),(90,box16),(300,box730),(30,box731)] [] 420
private theorem checked117 : leaf117.checkCount tally 6 475020 mask66 pos66 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos66 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq66 checked117
private noncomputable def box732 : List (Fin 30) := [0,5,10,12,23,26,27]
private noncomputable def pos118 := box732 :: pos116
private noncomputable def neg118 := box732 :: seedNeg
private noncomputable def mask118 := fullMask 1 box732 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box732 ||| a) eq116
private noncomputable def box733 : List (Fin 30) := [1,7,9,14,16,20,22]
private noncomputable def pos119 := box733 :: pos116
private noncomputable def neg119 := box733 :: neg118
private noncomputable def mask119 := fullMask 1 box733 ||| mask116
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box733 ||| a) eq116
private noncomputable def box734 : List (Fin 30) := [3,6,13,16,18,21,29]
private noncomputable def box735 : List (Fin 30) := [3,4,10,15,19,28,29]
private noncomputable def box736 : List (Fin 30) := [2,4,13,18,21,24,29]
private noncomputable def box737 : List (Fin 30) := [3,6,8,13,19,27,29]
private noncomputable def box738 : List (Fin 30) := [4,6,8,16,19,25,28]
private noncomputable def box739 : List (Fin 30) := [3,6,9,13,19,25,29]
private noncomputable def box740 : List (Fin 30) := [3,5,13,15,19,24,28]
private noncomputable def box741 : List (Fin 30) := [3,6,12,15,18,23,28]
private noncomputable def box742 : List (Fin 30) := [3,6,9,15,19,25,28]
private noncomputable def box743 : List (Fin 30) := [2,6,13,17,18,25,28]
private noncomputable def box744 : List (Fin 30) := [3,4,8,19,24,25,29]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(810,box732),(90,box734),(1290,box733),(210,box735),(300,box736),(30,box737),(240,box738),(120,box739),(30,box740),(180,box741),(90,box742),(90,box743),(90,box744),(30,box15)] [] 840
private theorem checked120 : leaf120.checkCount tally 6 475020 mask116 pos116 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos116 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq116 checked120
private theorem ok119 : SignCertificate.Excludes 29 6 pos116 neg118 := SignCertificate.splitExcludes box733 (by decide) region16 ok120
private noncomputable def box745 : List (Fin 30) := [2,6,8,11,14,19,24]
private noncomputable def pos122 := box745 :: pos118
private noncomputable def neg122 := box745 :: seedNeg
private noncomputable def mask122 := fullMask 1 box745 ||| mask118
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box745 ||| a) eq118
private noncomputable def box746 : List (Fin 30) := [1,4,15,18,22,26,29]
private noncomputable def box747 : List (Fin 30) := [1,4,13,20,22,26,29]
private noncomputable def box748 : List (Fin 30) := [1,5,14,20,23,26,28]
private noncomputable def box749 : List (Fin 30) := [1,5,11,17,22,26,29]
private noncomputable def box750 : List (Fin 30) := [4,5,9,17,21,23,28]
private noncomputable def box751 : List (Fin 30) := [3,5,10,17,20,22,29]
private noncomputable def box752 : List (Fin 30) := [1,5,10,18,21,28,29]
private noncomputable def box753 : List (Fin 30) := [3,4,10,17,21,27,28]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(90,box15),(330,box745),(60,box746),(30,box747),(30,box748),(60,box749),(60,box750),(30,box751),(30,box752),(120,box16),(60,box753)] [] 210
private theorem checked123 : leaf123.checkCount tally 6 475020 mask118 pos118 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos118 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq118 checked123
private noncomputable def box754 : List (Fin 30) := [1,3,4,9,20,24,29]
private noncomputable def pos124 := box754 :: pos122
private noncomputable def neg124 := box754 :: seedNeg
private noncomputable def mask124 := fullMask 1 box754 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box754 ||| a) eq122
private noncomputable def box755 : List (Fin 30) := [5,7,11,14,17,22,27]
private noncomputable def box756 : List (Fin 30) := [2,6,11,16,21,23,28]
private noncomputable def box757 : List (Fin 30) := [2,9,12,14,18,23,28]
private noncomputable def box758 : List (Fin 30) := [2,10,13,15,19,21,28]
private noncomputable def box759 : List (Fin 30) := [6,9,12,14,17,22,25]
private noncomputable def box760 : List (Fin 30) := [2,9,12,15,18,22,28]
private noncomputable def box761 : List (Fin 30) := [5,7,11,14,18,22,26]
private noncomputable def box762 : List (Fin 30) := [5,8,10,14,18,22,26]
private noncomputable def box763 : List (Fin 30) := [2,6,12,16,18,25,28]
private noncomputable def box764 : List (Fin 30) := [6,8,11,13,17,21,27]
private noncomputable def box765 : List (Fin 30) := [2,6,10,17,19,25,28]
private noncomputable def box766 : List (Fin 30) := [2,8,13,17,19,21,28]
private noncomputable def box767 : List (Fin 30) := [5,7,12,14,17,21,27]
private noncomputable def box768 : List (Fin 30) := [2,11,13,17,19,21,27]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(1800,box754),(960,box15),(960,box16),(270,box755),(690,box756),(30,box757),(390,box758),(480,box759),(60,box760),(180,box761),(540,box762),(30,box763),(150,box764),(180,box765),(270,box716),(30,box766),(270,box767),(120,box768)] [(90,box419),(120,box17)] 1680
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box769 : List (Fin 30) := [1,4,7,14,19,22,25]
private noncomputable def pos126 := box769 :: pos124
private noncomputable def neg126 := box769 :: seedNeg
private noncomputable def mask126 : Nat := unionDigits% 30 1 1 seedMask [0,6,10,12,18,22,29] [1,4,6,13,17,24,25] [0,4,14,17,20,24,27] [1,5,8,13,16,20,26] [0,5,10,12,23,26,27] [2,6,8,11,14,19,24] [1,3,4,9,20,24,29] [1,4,7,14,19,22,25]
private theorem cached126 : fullMask 1 box769 ||| mask124 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box769 ||| a) eq124).trans cached126
private noncomputable def box770 : List (Fin 30) := [3,6,11,15,17,24,28]
private noncomputable def box771 : List (Fin 30) := [3,8,11,15,17,20,29]
private noncomputable def box772 : List (Fin 30) := [3,6,9,11,21,27,29]
private noncomputable def box773 : List (Fin 30) := [5,7,11,13,17,21,28]
private noncomputable def box774 : List (Fin 30) := [6,9,10,13,16,21,28]
private noncomputable def box775 : List (Fin 30) := [2,6,11,13,21,27,28]
private noncomputable def box776 : List (Fin 30) := [3,6,10,13,20,24,28]
private noncomputable def box777 : List (Fin 30) := [2,5,10,13,20,27,29]
private noncomputable def box778 : List (Fin 30) := [3,6,10,13,18,24,29]
private noncomputable def box779 : List (Fin 30) := [2,6,11,15,17,25,29]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(660,box769),(360,box16),(60,box15),(60,box770),(120,box771),(60,box772),(90,box773),(30,box774),(30,box775),(90,box776),(90,box777),(90,box778),(60,box779)] [] 420
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box780 : List (Fin 30) := [1,3,10,13,19,22,25]
private noncomputable def pos128 := box780 :: pos126
private noncomputable def neg128 := box780 :: seedNeg
private noncomputable def mask128 := fullMask 1 box780 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box780 ||| a) eq126
private noncomputable def box781 : List (Fin 30) := [5,6,9,12,17,25,29]
private noncomputable def box782 : List (Fin 30) := [5,7,9,15,18,21,28]
private noncomputable def box783 : List (Fin 30) := [4,6,8,16,17,24,29]
private noncomputable def box784 : List (Fin 30) := [2,6,8,14,21,26,29]
private noncomputable def box785 : List (Fin 30) := [4,6,10,16,17,21,29]
private noncomputable def box786 : List (Fin 30) := [2,6,9,15,20,24,29]
private noncomputable def box787 : List (Fin 30) := [5,6,9,11,21,24,29]
private noncomputable def box788 : List (Fin 30) := [2,7,9,14,17,27,29]
private noncomputable def box789 : List (Fin 30) := [5,6,9,15,17,24,28]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(720,box780),(180,box15),(240,box16),(30,box781),(180,box782),(150,box783),(30,box784),(60,box785),(30,box786),(60,box787),(60,box788),(60,box789)] [] 420
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box790 : List (Fin 30) := [0,7,11,15,19,22,28]
private noncomputable def pos130 := box790 :: pos128
private noncomputable def neg130 := box790 :: seedNeg
private noncomputable def mask130 := fullMask 1 box790 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box790 ||| a) eq128
private noncomputable def pos132 := box508 :: pos130
private noncomputable def neg132 := box508 :: seedNeg
private noncomputable def mask132 := fullMask 1 box508 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box508 ||| a) eq130
private noncomputable def box791 : List (Fin 30) := [2,8,11,16,21,22,27]
private noncomputable def box792 : List (Fin 30) := [2,8,11,15,23,24,26]
private noncomputable def box793 : List (Fin 30) := [4,6,9,14,20,23,27]
private noncomputable def box794 : List (Fin 30) := [6,8,10,14,16,21,27]
private noncomputable def box795 : List (Fin 30) := [2,8,10,16,17,25,28]
private noncomputable def box796 : List (Fin 30) := [7,8,10,15,20,23,24]
private noncomputable def box797 : List (Fin 30) := [4,8,9,11,20,24,28]
private noncomputable def box798 : List (Fin 30) := [4,8,9,16,17,21,28]
private noncomputable def box799 : List (Fin 30) := [4,9,10,14,17,21,27]
private noncomputable def box800 : List (Fin 30) := [2,6,10,17,19,24,28]
private noncomputable def box801 : List (Fin 30) := [2,6,10,14,22,24,28]
private noncomputable def box802 : List (Fin 30) := [2,6,11,16,20,23,28]
private noncomputable def box803 : List (Fin 30) := [6,8,11,16,17,21,25]
private noncomputable def box804 : List (Fin 30) := [5,9,11,16,17,21,25]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(120,box273),(30,box791),(30,box792),(120,box793),(870,box508),(690,box15),(30,box794),(30,box795),(120,box796),(150,box797),(60,box798),(480,box799),(30,box800),(180,box16),(180,box801),(390,box802),(90,box803),(30,box804)] [(30,box17)] 840
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box805 : List (Fin 30) := [3,4,8,13,15,20,23]
private noncomputable def pos134 := box805 :: pos132
private noncomputable def neg134 := box805 :: seedNeg
private noncomputable def mask134 := fullMask 1 box805 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box805 ||| a) eq132
private noncomputable def box806 : List (Fin 30) := [1,7,10,18,21,24,29]
private noncomputable def box807 : List (Fin 30) := [1,7,11,14,22,25,29]
private noncomputable def box808 : List (Fin 30) := [2,5,9,18,21,25,28]
private noncomputable def box809 : List (Fin 30) := [2,6,10,14,19,26,28]
private noncomputable def box810 : List (Fin 30) := [2,6,10,11,22,27,29]
private noncomputable def box811 : List (Fin 30) := [1,5,10,17,21,27,29]
private noncomputable def box812 : List (Fin 30) := [1,6,11,17,22,26,28]
private noncomputable def box813 : List (Fin 30) := [2,9,10,16,19,22,28]
private noncomputable def box814 : List (Fin 30) := [2,6,11,16,19,22,29]
private noncomputable def box815 : List (Fin 30) := [2,7,10,14,21,22,29]
private noncomputable def box816 : List (Fin 30) := [2,7,10,14,18,24,29]
private noncomputable def box817 : List (Fin 30) := [2,6,11,14,19,25,28]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(60,box806),(60,box807),(540,box805),(210,box15),(210,box16),(60,box808),(60,box809),(60,box810),(120,box811),(180,box812),(30,box813),(30,box814),(60,box815),(30,box816),(90,box817)] [] 420
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box818 : List (Fin 30) := [1,2,9,13,16,22,29]
private noncomputable def pos136 := box818 :: pos134
private noncomputable def neg136 := box818 :: seedNeg
private noncomputable def mask136 := fullMask 1 box818 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box818 ||| a) eq134
private noncomputable def box819 : List (Fin 30) := [3,5,11,14,19,24,28]
private noncomputable def box820 : List (Fin 30) := [3,6,10,14,19,24,27]
private noncomputable def box821 : List (Fin 30) := [4,8,11,14,18,21,26]
private noncomputable def box822 : List (Fin 30) := [5,8,11,14,20,23,24]
private noncomputable def box823 : List (Fin 30) := [5,6,10,11,20,24,28]
private noncomputable def box824 : List (Fin 30) := [3,5,10,18,21,23,27]
private noncomputable def box825 : List (Fin 30) := [5,8,11,15,18,21,25]
private noncomputable def box826 : List (Fin 30) := [4,6,8,15,20,23,28]
private noncomputable def box827 : List (Fin 30) := [4,6,8,17,21,23,27]
private noncomputable def box828 : List (Fin 30) := [4,6,10,17,19,21,27]
private noncomputable def box829 : List (Fin 30) := [4,6,11,16,20,24,25]
private noncomputable def box830 : List (Fin 30) := [3,7,11,14,18,21,28]
private noncomputable def box831 : List (Fin 30) := [4,5,10,14,20,23,28]
private noncomputable def box832 : List (Fin 30) := [4,7,10,17,19,23,25]
private noncomputable def box833 : List (Fin 30) := [3,5,10,17,18,24,28]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(420,box818),(90,box16),(120,box819),(90,box820),(330,box15),(90,box821),(30,box822),(60,box823),(60,box824),(30,box825),(60,box826),(120,box827),(60,box828),(30,box829),(60,box830),(30,box831),(30,box832),(90,box833)] [] 420
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box834 : List (Fin 30) := [3,5,10,11,13,20,23]
private noncomputable def pos138 := box834 :: pos136
private noncomputable def neg138 := box834 :: seedNeg
private noncomputable def mask138 := fullMask 1 box834 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box834 ||| a) eq136
private noncomputable def box835 : List (Fin 30) := [2,8,10,13,18,26,28]
private noncomputable def box836 : List (Fin 30) := [2,4,14,17,22,24,28]
private noncomputable def box837 : List (Fin 30) := [1,4,9,18,25,27,29]
private noncomputable def box838 : List (Fin 30) := [1,6,9,18,22,25,29]
private noncomputable def box839 : List (Fin 30) := [1,6,8,17,22,27,29]
private noncomputable def box840 : List (Fin 30) := [1,4,14,16,21,27,29]
private noncomputable def box841 : List (Fin 30) := [1,5,9,18,21,27,29]
private noncomputable def box842 : List (Fin 30) := [2,5,9,16,21,26,28]
private noncomputable def box843 : List (Fin 30) := [2,6,9,16,21,24,28]
private noncomputable def box844 : List (Fin 30) := [2,4,10,16,22,27,28]
private noncomputable def box845 : List (Fin 30) := [2,4,10,17,22,26,28]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(30,box835),(540,box834),(120,box836),(210,box16),(420,box15),(90,box837),(30,box838),(210,box839),(30,box840),(60,box841),(30,box842),(180,box843),(30,box844),(30,box845)] [(210,box732)] 420
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box846 : List (Fin 30) := [1,6,10,13,17,21,24]
private noncomputable def pos140 := box846 :: pos138
private noncomputable def neg140 := box846 :: seedNeg
private noncomputable def mask140 := fullMask 1 box846 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box846 ||| a) eq138
private noncomputable def box847 : List (Fin 30) := [2,5,17,19,20,22,28]
private noncomputable def box848 : List (Fin 30) := [4,5,6,17,22,26,29]
private noncomputable def box849 : List (Fin 30) := [1,7,9,19,22,26,28]
private noncomputable def box850 : List (Fin 30) := [5,9,11,13,17,21,26]
private noncomputable def box851 : List (Fin 30) := [4,5,9,11,19,27,29]
private noncomputable def box852 : List (Fin 30) := [3,4,7,18,20,28,29]
private noncomputable def box853 : List (Fin 30) := [3,4,9,15,19,26,29]
private noncomputable def box854 : List (Fin 30) := [3,4,8,16,20,26,29]
private noncomputable def box855 : List (Fin 30) := [2,4,9,15,20,27,29]
private noncomputable def box856 : List (Fin 30) := [3,5,9,15,19,25,28]
private noncomputable def box857 : List (Fin 30) := [3,5,9,16,21,23,28]
private noncomputable def box858 : List (Fin 30) := [3,5,11,14,20,23,28]
private noncomputable def box859 : List (Fin 30) := [3,5,8,14,21,26,28]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(30,box847),(90,box848),(30,box849),(120,box850),(2490,box846),(270,box851),(990,box16),(690,box15),(60,box852),(60,box853),(390,box854),(810,box855),(180,box856),(210,box857),(480,box858),(300,box859)] [] 1680
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box860 : List (Fin 30) := [0,3,8,19,21,25,28]
private noncomputable def pos142 := box860 :: pos140
private noncomputable def neg142 := box860 :: seedNeg
private noncomputable def mask142 : Nat := unionDigits% 30 1 1 mask126 [1,3,10,13,19,22,25] [0,7,11,15,19,22,28] [1,3,5,13,18,22,29] [3,4,8,13,15,20,23] [1,2,9,13,16,22,29] [3,5,10,11,13,20,23] [1,6,10,13,17,21,24] [0,3,8,19,21,25,28]
private theorem cached142 : fullMask 1 box860 ||| mask140 = mask142 := by decide +kernel
private theorem eq142 : fullUnion 1 pos142 = mask142 := (congrArg (fun a => fullMask 1 box860 ||| a) eq140).trans cached142
private noncomputable def box861 : List (Fin 30) := [4,7,10,13,15,17,22]
private noncomputable def pos143 := box861 :: pos140
private noncomputable def neg143 := box861 :: neg142
private noncomputable def mask143 : Nat := unionDigits% 30 1 1 mask126 [1,3,10,13,19,22,25] [0,7,11,15,19,22,28] [1,3,5,13,18,22,29] [3,4,8,13,15,20,23] [1,2,9,13,16,22,29] [3,5,10,11,13,20,23] [1,6,10,13,17,21,24] [4,7,10,13,15,17,22]
private theorem cached143 : fullMask 1 box861 ||| mask140 = mask143 := by decide +kernel
private theorem eq143 : fullUnion 1 pos143 = mask143 := (congrArg (fun a => fullMask 1 box861 ||| a) eq140).trans cached143
private noncomputable def box862 : List (Fin 30) := [2,6,9,12,20,26,29]
private noncomputable def box863 : List (Fin 30) := [2,6,10,19,20,24,27]
private noncomputable def box864 : List (Fin 30) := [2,6,11,16,19,25,27]
private noncomputable def box865 : List (Fin 30) := [1,6,12,16,21,24,29]
private noncomputable def box866 : List (Fin 30) := [1,6,11,14,20,27,29]
private noncomputable def box867 : List (Fin 30) := [2,6,12,14,23,24,27]
private noncomputable def box868 : List (Fin 30) := [2,6,10,14,18,24,29]
private noncomputable def box869 : List (Fin 30) := [2,5,10,14,20,24,29]
private noncomputable def box870 : List (Fin 30) := [1,4,11,16,24,26,29]
private noncomputable def box871 : List (Fin 30) := [2,6,11,15,20,23,28]
private noncomputable def leaf144 : SignCertificate.Tree 30 := .leaf [(540,box860),(540,box861),(60,box862),(60,box863),(30,box864),(30,box865),(60,box866),(60,box867),(90,box868),(90,box869),(210,box16),(90,box870),(60,box15),(30,box871)] [(150,box790)] 420
private theorem checked144 : leaf144.checkCount tally 6 475020 mask140 pos140 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 29 6 pos140 neg143 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf144 thresholdOK eq140 checked144
private noncomputable def box872 : List (Fin 30) := [1,9,11,14,15,20,24]
private noncomputable def pos145 := box872 :: pos143
private noncomputable def neg145 := box872 :: neg142
private noncomputable def mask145 := fullMask 1 box872 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box872 ||| a) eq143
private noncomputable def box873 : List (Fin 30) := [5,7,10,13,17,22,27]
private noncomputable def box874 : List (Fin 30) := [4,7,10,13,18,22,27]
private noncomputable def box875 : List (Fin 30) := [3,5,7,15,18,26,29]
private noncomputable def box876 : List (Fin 30) := [2,6,7,13,22,26,29]
private noncomputable def box877 : List (Fin 30) := [2,5,12,13,17,26,29]
private noncomputable def box878 : List (Fin 30) := [2,5,10,15,19,23,29]
private noncomputable def box879 : List (Fin 30) := [2,5,12,17,21,23,27]
private noncomputable def box880 : List (Fin 30) := [4,6,12,16,17,21,27]
private noncomputable def box881 : List (Fin 30) := [4,6,10,16,18,23,26]
private noncomputable def box882 : List (Fin 30) := [4,6,10,12,18,23,28]
private noncomputable def box883 : List (Fin 30) := [4,6,7,15,17,25,29]
private noncomputable def leaf146 : SignCertificate.Tree 30 := .leaf [(180,box860),(210,box872),(30,box873),(60,box874),(30,box875),(60,box876),(60,box877),(30,box878),(30,box16),(60,box879),(30,box880),(60,box881),(30,box882),(30,box883)] [] 210
private theorem checked146 : leaf146.checkCount tally 6 475020 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 29 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box884 : List (Fin 30) := [2,5,9,11,15,22,27]
private noncomputable def pos147 := box884 :: pos145
private noncomputable def neg147 := box884 :: neg142
private noncomputable def mask147 := fullMask 1 box884 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box884 ||| a) eq145
private noncomputable def box885 : List (Fin 30) := [3,4,7,17,19,26,29]
private noncomputable def box886 : List (Fin 30) := [4,7,12,14,18,23,25]
private noncomputable def box887 : List (Fin 30) := [1,7,10,17,21,23,29]
private noncomputable def box888 : List (Fin 30) := [1,6,12,17,20,23,29]
private noncomputable def box889 : List (Fin 30) := [3,8,10,15,17,24,26]
private noncomputable def box890 : List (Fin 30) := [1,7,12,16,17,26,29]
private noncomputable def box891 : List (Fin 30) := [4,10,12,14,17,20,26]
private noncomputable def box892 : List (Fin 30) := [4,8,10,13,17,24,26]
private noncomputable def box893 : List (Fin 30) := [4,9,13,16,18,21,24]
private noncomputable def box894 : List (Fin 30) := [4,7,10,17,18,21,26]
private noncomputable def box895 : List (Fin 30) := [4,6,13,14,18,22,26]
private noncomputable def box896 : List (Fin 30) := [4,6,10,14,18,24,26]
private noncomputable def box897 : List (Fin 30) := [1,7,14,17,20,23,28]
private noncomputable def box898 : List (Fin 30) := [1,7,12,14,20,24,29]
private noncomputable def leaf148 : SignCertificate.Tree 30 := .leaf [(5370,box860),(10440,box884),(480,box885),(90,box886),(750,box887),(3630,box888),(2100,box16),(90,box889),(240,box890),(990,box891),(630,box892),(2730,box15),(1350,box893),(720,box894),(900,box895),(3030,box896),(90,box897),(3090,box898)] [(1620,box732)] 8190
private theorem checked148 : leaf148.checkCount tally 6 475020 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 29 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box899 : List (Fin 30) := [1,5,7,10,13,26,29]
private noncomputable def pos149 := box899 :: pos147
private noncomputable def neg149 := box899 :: neg142
private noncomputable def mask149 := fullMask 1 box899 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box899 ||| a) eq147
private noncomputable def box900 : List (Fin 30) := [2,6,9,16,20,23,28]
private noncomputable def box901 : List (Fin 30) := [4,8,12,14,20,22,24]
private noncomputable def box902 : List (Fin 30) := [4,10,14,15,17,21,24]
private noncomputable def box903 : List (Fin 30) := [2,10,14,17,20,23,24]
private noncomputable def box904 : List (Fin 30) := [2,4,13,17,22,24,27]
private noncomputable def box905 : List (Fin 30) := [4,9,12,16,17,20,25]
private noncomputable def box906 : List (Fin 30) := [3,8,12,14,18,20,27]
private noncomputable def box907 : List (Fin 30) := [2,6,12,15,19,22,28]
private noncomputable def box908 : List (Fin 30) := [4,6,15,18,19,22,24]
private noncomputable def box909 : List (Fin 30) := [3,6,12,15,19,21,27]
private noncomputable def box910 : List (Fin 30) := [3,6,11,16,19,22,26]
private noncomputable def box911 : List (Fin 30) := [2,4,11,15,22,24,28]
private noncomputable def box912 : List (Fin 30) := [3,5,11,15,18,24,27]
private noncomputable def box913 : List (Fin 30) := [4,6,12,15,18,23,25]
private noncomputable def box914 : List (Fin 30) := [2,6,13,15,21,22,27]
private noncomputable def box915 : List (Fin 30) := [2,5,11,17,20,24,27]
private noncomputable def box916 : List (Fin 30) := [2,9,11,14,18,23,27]
private noncomputable def box917 : List (Fin 30) := [3,5,11,14,20,23,27]
private noncomputable def box918 : List (Fin 30) := [3,6,9,14,19,24,27]
private noncomputable def box919 : List (Fin 30) := [4,9,11,14,17,22,25]
private noncomputable def box920 : List (Fin 30) := [3,6,11,15,20,22,26]
private noncomputable def leaf150 : SignCertificate.Tree 30 := .leaf [(6720,box900),(18180,box860),(30240,box899),(4590,box901),(8310,box902),(3780,box903),(2910,box904),(930,box905),(210,box906),(20340,box16),(4830,box907),(1860,box908),(2970,box909),(2250,box910),(510,box911),(300,box912),(4650,box913),(780,box914),(7830,box915),(2880,box916),(150,box917),(150,box918),(6480,box919),(6030,box920)] [(8280,box732)] 30240
private theorem checked150 : leaf150.checkCount tally 6 475020 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 29 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box921 : List (Fin 30) := [3,5,9,13,16,21,24]
private noncomputable def pos151 := box921 :: pos149
private noncomputable def neg151 := box921 :: neg142
private noncomputable def mask151 := fullMask 1 box921 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box921 ||| a) eq149
private noncomputable def box922 : List (Fin 30) := [1,6,9,15,22,26,28]
private noncomputable def box923 : List (Fin 30) := [2,8,11,14,20,23,26]
private noncomputable def box924 : List (Fin 30) := [2,6,11,12,20,23,29]
private noncomputable def box925 : List (Fin 30) := [1,6,10,15,18,27,29]
private noncomputable def box926 : List (Fin 30) := [2,4,9,14,18,27,29]
private noncomputable def box927 : List (Fin 30) := [1,4,9,17,20,27,29]
private noncomputable def box928 : List (Fin 30) := [2,4,11,14,17,27,29]
private noncomputable def box929 : List (Fin 30) := [1,7,11,14,21,25,28]
private noncomputable def box930 : List (Fin 30) := [2,7,11,14,18,21,29]
private noncomputable def box931 : List (Fin 30) := [2,7,11,13,22,23,27]
private noncomputable def box932 : List (Fin 30) := [4,6,10,14,18,20,28]
private noncomputable def box933 : List (Fin 30) := [2,7,10,16,17,23,28]
private noncomputable def box934 : List (Fin 30) := [1,7,11,15,20,25,28]
private noncomputable def box935 : List (Fin 30) := [1,6,11,16,19,26,28]
private noncomputable def box936 : List (Fin 30) := [1,6,11,15,21,23,29]
private noncomputable def box937 : List (Fin 30) := [2,7,11,15,19,21,28]
private noncomputable def box938 : List (Fin 30) := [2,6,12,14,20,23,27]
private noncomputable def leaf152 : SignCertificate.Tree 30 := .leaf [(150,box922),(900,box860),(2370,box921),(570,box923),(300,box924),(600,box925),(960,box15),(30,box926),(480,box927),(90,box928),(30,box929),(510,box930),(60,box931),(330,box932),(240,box933),(630,box16),(210,box934),(150,box935),(90,box936),(90,box937),(210,box938)] [] 2100
private theorem checked152 : leaf152.checkCount tally 6 475020 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 29 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box939 : List (Fin 30) := [0,1,7,16,21,26,29]
private noncomputable def pos153 := box939 :: pos151
private noncomputable def neg153 := box939 :: neg142
private noncomputable def mask153 := fullMask 1 box939 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box939 ||| a) eq151
private noncomputable def box940 : List (Fin 30) := [2,5,10,15,20,25,27]
private noncomputable def box941 : List (Fin 30) := [2,5,10,14,20,24,28]
private noncomputable def box942 : List (Fin 30) := [3,6,9,13,19,24,27]
private noncomputable def box943 : List (Fin 30) := [4,9,12,13,17,19,27]
private noncomputable def box944 : List (Fin 30) := [4,8,10,14,18,22,25]
private noncomputable def box945 : List (Fin 30) := [3,10,12,13,18,23,25]
private noncomputable def box946 : List (Fin 30) := [3,8,12,14,18,22,25]
private noncomputable def box947 : List (Fin 30) := [2,6,11,15,19,23,27]
private noncomputable def box948 : List (Fin 30) := [2,4,11,17,20,23,28]
private noncomputable def box949 : List (Fin 30) := [3,5,11,15,17,23,28]
private noncomputable def box950 : List (Fin 30) := [4,9,11,16,17,20,25]
private noncomputable def box951 : List (Fin 30) := [5,9,12,15,17,20,24]
private noncomputable def box952 : List (Fin 30) := [4,5,11,13,17,23,28]
private noncomputable def box953 : List (Fin 30) := [3,8,9,12,20,23,27]
private noncomputable def box954 : List (Fin 30) := [2,9,10,13,19,22,28]
private noncomputable def box955 : List (Fin 30) := [3,8,12,13,17,20,28]
private noncomputable def box956 : List (Fin 30) := [5,8,12,13,19,20,25]
private noncomputable def box957 : List (Fin 30) := [4,6,10,15,17,20,28]
private noncomputable def box958 : List (Fin 30) := [3,6,9,12,18,24,28]
private noncomputable def box959 : List (Fin 30) := [4,6,10,13,18,22,27]
private noncomputable def box960 : List (Fin 30) := [2,5,11,13,20,24,28]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(60,box940),(330,box941),(1470,box939),(480,box942),(30,box943),(690,box944),(60,box945),(510,box946),(720,box947),(120,box948),(90,box949),(90,box950),(480,box951),(390,box952),(90,box953),(180,box954),(120,box955),(60,box956),(60,box957),(120,box958),(90,box959),(60,box960)] [] 1470
private theorem checked154 : leaf154.checkCount tally 6 475020 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box961 : List (Fin 30) := [4,5,6,11,14,22,29]
private noncomputable def pos155 := box961 :: pos153
private noncomputable def neg155 := box961 :: neg142
private noncomputable def mask155 := fullMask 1 box961 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box961 ||| a) eq153
private noncomputable def box962 : List (Fin 30) := [2,7,12,16,17,24,26]
private noncomputable def box963 : List (Fin 30) := [3,7,13,15,18,19,27]
private noncomputable def box964 : List (Fin 30) := [1,10,13,15,19,24,26]
private noncomputable def box965 : List (Fin 30) := [1,11,13,15,18,23,27]
private noncomputable def box966 : List (Fin 30) := [1,7,14,15,21,23,27]
private noncomputable def box967 : List (Fin 30) := [4,9,10,13,17,21,26]
private noncomputable def box968 : List (Fin 30) := [3,7,9,14,17,20,29]
private noncomputable def box969 : List (Fin 30) := [1,7,10,15,20,24,28]
private noncomputable def box970 : List (Fin 30) := [1,7,9,17,20,24,28]
private noncomputable def box971 : List (Fin 30) := [3,7,9,15,19,22,26]
private noncomputable def box972 : List (Fin 30) := [2,6,9,18,21,23,26]
private noncomputable def box973 : List (Fin 30) := [2,7,9,17,20,23,26]
private noncomputable def box974 : List (Fin 30) := [3,8,10,13,18,21,27]
private noncomputable def box975 : List (Fin 30) := [2,10,13,16,18,21,25]
private noncomputable def box976 : List (Fin 30) := [3,9,13,16,17,20,25]
private noncomputable def box977 : List (Fin 30) := [2,10,13,15,17,20,27]
private noncomputable def box978 : List (Fin 30) := [3,9,11,13,18,24,25]
private noncomputable def box979 : List (Fin 30) := [5,7,13,15,18,20,24]
private noncomputable def box980 : List (Fin 30) := [3,8,13,17,18,21,24]
private noncomputable def box981 : List (Fin 30) := [2,8,13,15,18,23,25]
private noncomputable def leaf156 : SignCertificate.Tree 30 := .leaf [(9330,box860),(3870,box962),(12990,box961),(270,box963),(4110,box964),(150,box965),(150,box966),(900,box15),(7710,box16),(30,box967),(30,box968),(3150,box969),(540,box970),(30,box971),(30,box972),(4050,box973),(1590,box974),(990,box975),(450,box976),(3150,box977),(420,box978),(30,box979),(900,box980),(930,box981)] [] 13020
private theorem checked156 : leaf156.checkCount tally 6 475020 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 29 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box982 : List (Fin 30) := [4,7,12,13,17,20,23]
private noncomputable def pos157 := box982 :: pos155
private noncomputable def neg157 := box982 :: neg142
private noncomputable def mask157 := fullMask 1 box982 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box982 ||| a) eq155
private noncomputable def box983 : List (Fin 30) := [2,4,9,15,17,26,29]
private noncomputable def box984 : List (Fin 30) := [3,6,11,14,17,23,26]
private noncomputable def box985 : List (Fin 30) := [3,6,11,15,17,21,27]
private noncomputable def box986 : List (Fin 30) := [3,9,11,13,16,21,27]
private noncomputable def box987 : List (Fin 30) := [1,5,9,14,22,24,29]
private noncomputable def box988 : List (Fin 30) := [2,6,10,14,18,24,27]
private noncomputable def box989 : List (Fin 30) := [2,6,11,15,18,22,27]
private noncomputable def box990 : List (Fin 30) := [1,5,11,15,20,23,29]
private noncomputable def box991 : List (Fin 30) := [1,9,11,16,20,23,26]
private noncomputable def box992 : List (Fin 30) := [1,4,11,15,19,25,29]
private noncomputable def box993 : List (Fin 30) := [4,5,10,12,16,26,28]
private noncomputable def box994 : List (Fin 30) := [3,6,9,12,16,26,28]
private noncomputable def box995 : List (Fin 30) := [2,7,10,15,16,23,28]
private noncomputable def box996 : List (Fin 30) := [1,6,10,16,18,26,28]
private noncomputable def box997 : List (Fin 30) := [5,7,10,12,16,23,26]
private noncomputable def box998 : List (Fin 30) := [5,9,10,11,16,24,26]
private noncomputable def box999 : List (Fin 30) := [4,8,10,13,16,22,26]
private noncomputable def box1000 : List (Fin 30) := [2,9,10,15,18,22,26]
private noncomputable def box1001 : List (Fin 30) := [1,5,10,14,19,25,29]
private noncomputable def box1002 : List (Fin 30) := [2,5,9,14,17,24,29]
private noncomputable def box1003 : List (Fin 30) := [5,8,10,12,16,20,27]
private noncomputable def box1004 : List (Fin 30) := [4,8,10,11,16,21,29]
private noncomputable def box1005 : List (Fin 30) := [4,7,9,14,16,22,27]
private noncomputable def box1006 : List (Fin 30) := [1,5,7,16,21,26,29]
private noncomputable def leaf158 : SignCertificate.Tree 30 := .leaf [(360,box983),(7110,box860),(270,box16),(2490,box15),(330,box984),(600,box985),(1800,box986),(3420,box987),(2970,box988),(6120,box982),(3330,box989),(2280,box990),(330,box991),(60,box992),(60,box993),(30,box994),(60,box995),(2610,box996),(480,box997),(300,box998),(1950,box999),(690,box1000),(210,box1001),(2460,box1002),(420,box1003),(720,box374),(120,box1004),(480,box1005),(240,box1006)] [] 9870
private theorem checked158 : leaf158.checkCount tally 6 475020 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 29 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box1007 : List (Fin 30) := [1,10,11,15,16,24,27]
private noncomputable def box1008 : List (Fin 30) := [1,10,11,13,21,23,26]
private noncomputable def box1009 : List (Fin 30) := [1,8,11,15,20,22,26]
private noncomputable def box1010 : List (Fin 30) := [2,5,7,13,18,24,29]
private noncomputable def box1011 : List (Fin 30) := [2,5,6,17,21,24,27]
private noncomputable def box1012 : List (Fin 30) := [2,5,6,15,17,26,29]
private noncomputable def box1013 : List (Fin 30) := [2,3,8,19,21,24,27]
private noncomputable def box1014 : List (Fin 30) := [2,3,9,13,20,24,29]
private noncomputable def box1015 : List (Fin 30) := [2,3,9,14,21,24,28]
private noncomputable def box1016 : List (Fin 30) := [2,3,7,16,22,24,28]
private noncomputable def box1017 : List (Fin 30) := [4,6,10,12,17,20,28]
private noncomputable def box1018 : List (Fin 30) := [3,4,6,14,21,23,29]
private noncomputable def box1019 : List (Fin 30) := [1,7,10,16,18,23,27]
private noncomputable def box1020 : List (Fin 30) := [3,5,10,16,18,23,25]
private noncomputable def box1021 : List (Fin 30) := [1,5,10,13,18,25,29]
private noncomputable def box1022 : List (Fin 30) := [1,5,10,16,20,21,29]
private noncomputable def box1023 : List (Fin 30) := [1,5,11,14,20,22,29]
private noncomputable def box1024 : List (Fin 30) := [4,6,9,14,19,22,25]
private noncomputable def box1025 : List (Fin 30) := [5,8,9,14,16,19,26]
private noncomputable def box1026 : List (Fin 30) := [4,9,10,14,15,19,27]
private noncomputable def box1027 : List (Fin 30) := [3,6,9,14,17,22,27]
private noncomputable def leaf159 : SignCertificate.Tree 30 := .leaf [(13920,box1007),(27480,box1008),(18090,box1009),(23670,box1010),(4170,box1011),(18000,box1012),(3480,box1013),(9210,box1014),(24600,box1015),(17250,box1016),(29190,box15),(44190,box1017),(10440,box1018),(56850,box16),(1830,box1019),(7860,box1020),(10170,box1021),(15870,box1022),(14340,box860),(13020,box1023),(38820,box1024),(7620,box1025),(6930,box1026),(13200,box1027)] [] 100380
private theorem checked159 : leaf159.checkCount tally 6 475020 mask157 pos157 neg142 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 29 6 pos157 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf159 thresholdOK eq157 checked159
private theorem ok157 : SignCertificate.Excludes 29 6 pos155 neg142 := SignCertificate.splitExcludes box982 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 29 6 pos153 neg142 := SignCertificate.splitExcludes box961 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 29 6 pos151 neg142 := SignCertificate.splitExcludes box939 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 29 6 pos149 neg142 := SignCertificate.splitExcludes box921 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 29 6 pos147 neg142 := SignCertificate.splitExcludes box899 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 29 6 pos145 neg142 := SignCertificate.splitExcludes box884 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 29 6 pos143 neg142 := SignCertificate.splitExcludes box872 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.splitExcludes box861 (by decide) ok145 ok144
private noncomputable def box1028 : List (Fin 30) := [2,5,8,13,18,20,24]
private noncomputable def pos160 := box1028 :: pos142
private noncomputable def neg160 := box1028 :: seedNeg
private noncomputable def mask160 := fullMask 1 box1028 ||| mask142
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1028 ||| a) eq142
private noncomputable def box1029 : List (Fin 30) := [2,7,11,16,22,23,26]
private noncomputable def box1030 : List (Fin 30) := [1,7,9,14,22,26,29]
private noncomputable def box1031 : List (Fin 30) := [1,4,10,16,22,28,29]
private noncomputable def box1032 : List (Fin 30) := [4,7,10,14,17,23,26]
private noncomputable def box1033 : List (Fin 30) := [4,7,9,15,17,22,27]
private noncomputable def box1034 : List (Fin 30) := [1,6,10,15,22,25,29]
private noncomputable def box1035 : List (Fin 30) := [1,6,11,14,21,26,29]
private noncomputable def box1036 : List (Fin 30) := [3,6,9,11,17,27,29]
private noncomputable def box1037 : List (Fin 30) := [4,9,10,11,17,23,28]
private noncomputable def box1038 : List (Fin 30) := [1,6,11,16,21,27,28]
private noncomputable def box1039 : List (Fin 30) := [3,8,11,14,17,22,27]
private noncomputable def box1040 : List (Fin 30) := [3,9,11,15,17,22,26]
private noncomputable def box1041 : List (Fin 30) := [1,4,11,15,23,27,29]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(120,box1029),(120,box1030),(3780,box1028),(1620,box1031),(1080,box16),(1650,box15),(240,box1032),(450,box1033),(150,box360),(30,box1034),(330,box1035),(300,box1036),(720,box627),(90,box1037),(300,box1038),(120,box1039),(270,box1040),(330,box1041)] [] 2730
private theorem checked161 : leaf161.checkCount tally 6 475020 mask142 pos142 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos142 neg160 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq142 checked161
private noncomputable def box1042 : List (Fin 30) := [1,5,9,16,18,21,23]
private noncomputable def pos162 := box1042 :: pos160
private noncomputable def neg162 := box1042 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1042 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1042 ||| a) eq160
private noncomputable def box1043 : List (Fin 30) := [4,6,10,13,14,26,29]
private noncomputable def box1044 : List (Fin 30) := [3,4,11,14,17,27,29]
private noncomputable def box1045 : List (Fin 30) := [3,4,8,13,22,26,29]
private noncomputable def box1046 : List (Fin 30) := [2,8,11,13,18,24,28]
private noncomputable def box1047 : List (Fin 30) := [4,6,8,13,19,24,28]
private noncomputable def box1048 : List (Fin 30) := [2,4,10,14,19,27,29]
private noncomputable def box1049 : List (Fin 30) := [3,7,10,14,17,22,28]
private noncomputable def box1050 : List (Fin 30) := [2,6,8,11,22,27,29]
private noncomputable def box1051 : List (Fin 30) := [3,6,9,13,19,24,28]
private noncomputable def leaf163 : SignCertificate.Tree 30 := .leaf [(270,box1042),(210,box15),(30,box1043),(90,box1044),(30,box1045),(60,box1046),(30,box313),(30,box1047),(30,box1048),(60,box1049),(30,box1050),(30,box1051)] [] 210
private theorem checked163 : leaf163.checkCount tally 6 475020 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 29 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1052 : List (Fin 30) := [1,2,6,9,15,28,29]
private noncomputable def pos164 := box1052 :: pos162
private noncomputable def neg164 := box1052 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1052 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1052 ||| a) eq162
private noncomputable def box1053 : List (Fin 30) := [4,9,11,14,18,21,25]
private noncomputable def box1054 : List (Fin 30) := [4,7,10,16,18,21,26]
private noncomputable def box1055 : List (Fin 30) := [3,5,12,16,20,24,26]
private noncomputable def box1056 : List (Fin 30) := [3,5,13,17,19,22,27]
private noncomputable def box1057 : List (Fin 30) := [3,5,12,13,22,24,27]
private noncomputable def box1058 : List (Fin 30) := [3,10,11,14,20,22,25]
private noncomputable def box1059 : List (Fin 30) := [3,7,10,13,21,22,27]
private noncomputable def box1060 : List (Fin 30) := [3,5,11,18,22,23,26]
private noncomputable def box1061 : List (Fin 30) := [3,8,10,14,19,23,26]
private noncomputable def box1062 : List (Fin 30) := [4,8,10,13,20,23,25]
private noncomputable def box1063 : List (Fin 30) := [4,7,14,17,20,21,24]
private noncomputable def box1064 : List (Fin 30) := [4,7,11,18,20,22,24]
private noncomputable def box1065 : List (Fin 30) := [4,5,11,14,22,24,26]
private noncomputable def box1066 : List (Fin 30) := [5,8,11,13,19,21,25]
private noncomputable def box1067 : List (Fin 30) := [5,7,10,17,20,23,24]
private noncomputable def box1068 : List (Fin 30) := [4,10,12,14,20,21,24]
private noncomputable def box1069 : List (Fin 30) := [4,9,11,16,19,21,24]
private noncomputable def box1070 : List (Fin 30) := [5,10,13,14,17,21,24]
private noncomputable def box1071 : List (Fin 30) := [4,7,11,13,17,23,26]
private noncomputable def leaf165 : SignCertificate.Tree 30 := .leaf [(35700,box1052),(22110,box16),(13590,box15),(2940,box1053),(2730,box1054),(5610,box1055),(8730,box1056),(720,box1057),(8610,box1058),(4140,box1059),(4860,box1060),(3030,box1061),(4140,box1062),(10620,box1063),(3060,box1064),(5580,box1065),(6420,box1066),(1260,box1067),(2400,box1068),(3930,box1069),(2520,box1070),(300,box1071)] [] 35700
private theorem checked165 : leaf165.checkCount tally 6 475020 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 29 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1072 : List (Fin 30) := [0,1,5,16,20,27,29]
private noncomputable def pos166 := box1072 :: pos164
private noncomputable def neg166 := box1072 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1072 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1072 ||| a) eq164
private noncomputable def box1073 : List (Fin 30) := [4,6,11,13,17,21,28]
private noncomputable def box1074 : List (Fin 30) := [4,9,11,13,17,21,26]
private noncomputable def box1075 : List (Fin 30) := [3,8,12,14,18,23,25]
private noncomputable def box1076 : List (Fin 30) := [3,6,11,17,18,23,26]
private noncomputable def box1077 : List (Fin 30) := [3,8,11,15,18,23,25]
private noncomputable def box1078 : List (Fin 30) := [5,8,10,14,18,21,25]
private noncomputable def box1079 : List (Fin 30) := [3,7,11,12,18,22,28]
private noncomputable def box1080 : List (Fin 30) := [4,8,12,14,19,22,24]
private noncomputable def box1081 : List (Fin 30) := [2,7,11,14,18,23,28]
private noncomputable def box1082 : List (Fin 30) := [2,6,10,13,21,24,28]
private noncomputable def box1083 : List (Fin 30) := [3,6,10,13,18,23,28]
private noncomputable def box1084 : List (Fin 30) := [3,7,10,14,19,23,26]
private noncomputable def box1085 : List (Fin 30) := [2,6,9,16,21,23,28]
private noncomputable def box1086 : List (Fin 30) := [4,6,9,13,18,22,28]
private noncomputable def box1087 : List (Fin 30) := [4,7,9,12,17,24,27]
private noncomputable def box1088 : List (Fin 30) := [5,8,12,14,17,22,24]
private noncomputable def box1089 : List (Fin 30) := [2,7,11,17,20,23,26]
private noncomputable def box1090 : List (Fin 30) := [4,8,11,14,17,22,25]
private noncomputable def box1091 : List (Fin 30) := [4,9,11,15,17,21,25]
private noncomputable def box1092 : List (Fin 30) := [4,8,12,15,18,22,24]
private noncomputable def leaf167 : SignCertificate.Tree 30 := .leaf [(5040,box1072),(1020,box15),(30,box1073),(780,box1074),(540,box1075),(240,box1076),(1290,box1077),(390,box1078),(240,box1079),(360,box1080),(180,box1081),(120,box162),(1320,box156),(2820,box1082),(510,box1083),(2220,box1084),(240,box1085),(900,box1086),(1020,box1087),(690,box1088),(360,box1089),(1020,box1090),(780,box1091),(240,box16),(510,box1092)] [(360,box419),(900,box732)] 5040
private theorem checked167 : leaf167.checkCount tally 6 475020 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 29 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1093 : List (Fin 30) := [3,6,8,10,14,20,25]
private noncomputable def pos168 := box1093 :: pos166
private noncomputable def neg168 := box1093 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1093 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1093 ||| a) eq166
private noncomputable def box1094 : List (Fin 30) := [1,4,11,16,22,26,29]
private noncomputable def box1095 : List (Fin 30) := [1,4,12,16,21,26,29]
private noncomputable def box1096 : List (Fin 30) := [2,5,11,18,19,23,28]
private noncomputable def box1097 : List (Fin 30) := [2,5,15,17,19,22,28]
private noncomputable def box1098 : List (Fin 30) := [1,7,13,17,21,23,28]
private noncomputable def box1099 : List (Fin 30) := [2,5,13,14,17,24,29]
private noncomputable def box1100 : List (Fin 30) := [2,4,11,16,19,24,29]
private noncomputable def box1101 : List (Fin 30) := [1,4,13,19,22,24,29]
private noncomputable def box1102 : List (Fin 30) := [2,5,11,16,19,22,29]
private noncomputable def box1103 : List (Fin 30) := [2,5,9,16,21,24,28]
private noncomputable def box1104 : List (Fin 30) := [4,5,12,15,18,22,27]
private noncomputable def box1105 : List (Fin 30) := [4,5,11,15,17,22,28]
private noncomputable def box1106 : List (Fin 30) := [1,5,11,18,21,24,29]
private noncomputable def box1107 : List (Fin 30) := [2,5,12,16,22,23,27]
private noncomputable def box1108 : List (Fin 30) := [2,7,12,16,17,22,28]
private noncomputable def box1109 : List (Fin 30) := [2,4,13,15,22,24,28]
private noncomputable def leaf169 : SignCertificate.Tree 30 := .leaf [(210,box1094),(1260,box1093),(90,box1095),(450,box15),(600,box16),(150,box1096),(60,box1097),(240,box1098),(90,box1099),(60,box1100),(240,box1101),(90,box1102),(240,box1103),(30,box1104),(60,box1105),(270,box1106),(60,box1107),(150,box1108),(150,box1109)] [] 1050
private theorem checked169 : leaf169.checkCount tally 6 475020 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 29 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1110 : List (Fin 30) := [1,5,9,13,14,23,27]
private noncomputable def pos170 := box1110 :: pos168
private noncomputable def neg170 := box1110 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1110 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1110 ||| a) eq168
private noncomputable def box1111 : List (Fin 30) := [2,4,9,17,20,24,29]
private noncomputable def box1112 : List (Fin 30) := [3,7,11,18,19,22,25]
private noncomputable def box1113 : List (Fin 30) := [2,8,11,17,19,22,26]
private noncomputable def box1114 : List (Fin 30) := [3,6,8,16,21,22,28]
private noncomputable def box1115 : List (Fin 30) := [4,8,10,11,17,21,29]
private noncomputable def box1116 : List (Fin 30) := [4,7,10,11,18,21,29]
private noncomputable def box1117 : List (Fin 30) := [3,6,9,15,18,21,29]
private noncomputable def box1118 : List (Fin 30) := [3,6,10,18,20,22,26]
private noncomputable def box1119 : List (Fin 30) := [3,6,10,16,18,21,28]
private noncomputable def box1120 : List (Fin 30) := [4,6,10,18,21,22,25]
private noncomputable def box1121 : List (Fin 30) := [2,6,10,16,20,22,28]
private noncomputable def leaf171 : SignCertificate.Tree 30 := .leaf [(450,box1110),(120,box16),(330,box15),(300,box1111),(60,box1112),(60,box1113),(180,box1114),(60,box1115),(30,box1116),(30,box1117),(60,box1118),(90,box1119),(30,box1120),(30,box1121)] [(30,box732)] 420
private theorem checked171 : leaf171.checkCount tally 6 475020 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 29 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1122 : List (Fin 30) := [1,4,7,11,19,24,28]
private noncomputable def pos172 := box1122 :: pos170
private noncomputable def neg172 := box1122 :: seedNeg
private noncomputable def mask172 := fullMask 1 box1122 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1122 ||| a) eq170
private noncomputable def box1123 : List (Fin 30) := [3,9,10,15,17,22,26]
private noncomputable def box1124 : List (Fin 30) := [5,6,13,14,17,20,27]
private noncomputable def box1125 : List (Fin 30) := [2,6,10,14,17,24,29]
private noncomputable def box1126 : List (Fin 30) := [3,6,10,16,21,22,26]
private noncomputable def box1127 : List (Fin 30) := [3,10,13,14,18,21,25]
private noncomputable def box1128 : List (Fin 30) := [2,5,9,15,20,23,29]
private noncomputable def box1129 : List (Fin 30) := [2,5,12,14,20,22,29]
private noncomputable def box1130 : List (Fin 30) := [2,6,12,15,17,22,29]
private noncomputable def box1131 : List (Fin 30) := [2,6,9,15,20,22,29]
private noncomputable def box1132 : List (Fin 30) := [5,9,12,14,17,19,25]
private noncomputable def box1133 : List (Fin 30) := [3,9,12,15,17,20,26]
private noncomputable def box1134 : List (Fin 30) := [3,5,8,14,17,25,29]
private noncomputable def leaf173 : SignCertificate.Tree 30 := .leaf [(720,box1122),(210,box15),(480,box16),(150,box1123),(150,box1124),(90,box1125),(240,box1126),(150,box1127),(150,box1128),(150,box1129),(30,box1130),(120,box1131),(30,box1132),(30,box1133),(60,box1134)] [(60,box790)] 630
private theorem checked173 : leaf173.checkCount tally 6 475020 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 29 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1135 : List (Fin 30) := [3,5,6,9,13,23,28]
private noncomputable def pos174 := box1135 :: pos172
private noncomputable def neg174 := box1135 :: seedNeg
private noncomputable def mask174 : Nat := unionDigits% 30 1 1 mask142 [2,5,8,13,18,20,24] [1,5,9,16,18,21,23] [1,2,6,9,15,28,29] [0,1,5,16,20,27,29] [3,6,8,10,14,20,25] [1,5,9,13,14,23,27] [1,4,7,11,19,24,28] [3,5,6,9,13,23,28]
private theorem cached174 : fullMask 1 box1135 ||| mask172 = mask174 := by decide +kernel
private theorem eq174 : fullUnion 1 pos174 = mask174 := (congrArg (fun a => fullMask 1 box1135 ||| a) eq172).trans cached174
private noncomputable def box1136 : List (Fin 30) := [2,8,11,18,20,21,26]
private noncomputable def box1137 : List (Fin 30) := [2,10,11,16,20,22,25]
private noncomputable def box1138 : List (Fin 30) := [2,11,14,15,20,21,25]
private noncomputable def box1139 : List (Fin 30) := [1,4,10,18,21,26,29]
private noncomputable def box1140 : List (Fin 30) := [4,8,14,16,17,20,24]
private noncomputable def box1141 : List (Fin 30) := [4,7,10,15,17,21,26]
private noncomputable def box1142 : List (Fin 30) := [1,8,15,17,21,22,27]
private noncomputable def box1143 : List (Fin 30) := [2,7,14,16,17,22,27]
private noncomputable def box1144 : List (Fin 30) := [2,7,11,14,21,22,27]
private noncomputable def box1145 : List (Fin 30) := [2,10,13,16,21,22,24]
private noncomputable def box1146 : List (Fin 30) := [2,5,11,14,20,22,29]
private noncomputable def box1147 : List (Fin 30) := [1,10,14,17,19,22,27]
private noncomputable def box1148 : List (Fin 30) := [1,8,11,17,21,24,27]
private noncomputable def box1149 : List (Fin 30) := [2,8,10,15,17,24,27]
private noncomputable def box1150 : List (Fin 30) := [2,4,11,15,20,23,29]
private noncomputable def leaf175 : SignCertificate.Tree 30 := .leaf [(1290,box16),(1410,box15),(2280,box1135),(60,box1136),(570,box1137),(120,box1138),(1110,box1139),(300,box1140),(120,box1141),(30,box1142),(240,box1143),(150,box1144),(120,box1145),(420,box1146),(570,box1147),(390,box1148),(30,box1149),(390,box1150)] [(600,box732)] 2100
private theorem checked175 : leaf175.checkCount tally 6 475020 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 29 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1151 : List (Fin 30) := [2,5,6,10,17,21,29]
private noncomputable def pos176 := box1151 :: pos174
private noncomputable def neg176 := box1151 :: seedNeg
private noncomputable def mask176 := fullMask 1 box1151 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1151 ||| a) eq174
private noncomputable def box1152 : List (Fin 30) := [3,4,13,19,20,24,26]
private noncomputable def box1153 : List (Fin 30) := [1,4,11,18,23,26,28]
private noncomputable def box1154 : List (Fin 30) := [2,4,9,15,22,26,28]
private noncomputable def box1155 : List (Fin 30) := [3,4,9,16,21,24,28]
private noncomputable def box1156 : List (Fin 30) := [3,4,9,15,20,25,28]
private noncomputable def box1157 : List (Fin 30) := [4,8,11,13,14,22,28]
private noncomputable def box1158 : List (Fin 30) := [1,9,11,14,20,24,28]
private noncomputable def box1159 : List (Fin 30) := [3,9,13,14,18,22,24]
private noncomputable def box1160 : List (Fin 30) := [4,7,12,14,20,21,24]
private noncomputable def box1161 : List (Fin 30) := [3,4,11,14,22,25,27]
private noncomputable def box1162 : List (Fin 30) := [4,7,11,15,18,22,24]
private noncomputable def box1163 : List (Fin 30) := [3,7,11,14,20,22,25]
private noncomputable def box1164 : List (Fin 30) := [4,8,12,13,18,22,24]
private noncomputable def box1165 : List (Fin 30) := [3,7,9,13,21,22,27]
private noncomputable def leaf177 : SignCertificate.Tree 30 := .leaf [(1050,box1151),(930,box16),(630,box15),(120,box1152),(120,box1153),(90,box1154),(120,box1155),(210,box1156),(90,box1157),(420,box1158),(180,box1159),(60,box1160),(90,box1161),(120,box1162),(210,box1163),(30,box1164),(30,box1165)] [] 1050
private theorem checked177 : leaf177.checkCount tally 6 475020 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 29 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1166 : List (Fin 30) := [2,5,8,10,17,23,27]
private noncomputable def pos178 := box1166 :: pos176
private noncomputable def neg178 := box1166 :: seedNeg
private noncomputable def mask178 := fullMask 1 box1166 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1166 ||| a) eq176
private noncomputable def box1167 : List (Fin 30) := [3,10,12,13,20,22,24]
private noncomputable def box1168 : List (Fin 30) := [3,6,10,14,18,21,28]
private noncomputable def box1169 : List (Fin 30) := [4,6,9,14,16,22,28]
private noncomputable def box1170 : List (Fin 30) := [1,6,13,16,21,22,29]
private noncomputable def box1171 : List (Fin 30) := [1,4,11,20,21,24,29]
private noncomputable def box1172 : List (Fin 30) := [3,6,12,14,18,22,26]
private noncomputable def box1173 : List (Fin 30) := [1,8,12,14,20,22,29]
private noncomputable def box1174 : List (Fin 30) := [1,4,11,16,20,26,29]
private noncomputable def box1175 : List (Fin 30) := [3,4,12,14,19,24,28]
private noncomputable def leaf179 : SignCertificate.Tree 30 := .leaf [(270,box1166),(60,box16),(210,box15),(30,box1167),(60,box1168),(60,box1169),(60,box1170),(90,box1171),(30,box1172),(30,box1173),(30,box1174),(30,box1175)] [(60,box732)] 210
private theorem checked179 : leaf179.checkCount tally 6 475020 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 29 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1176 : List (Fin 30) := [5,6,9,13,14,18,22]
private noncomputable def pos180 := box1176 :: pos178
private noncomputable def neg180 := box1176 :: seedNeg
private noncomputable def mask180 := fullMask 1 box1176 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1176 ||| a) eq178
private noncomputable def box1177 : List (Fin 30) := [1,6,8,17,23,26,28]
private noncomputable def box1178 : List (Fin 30) := [2,4,8,16,20,25,29]
private noncomputable def box1179 : List (Fin 30) := [1,4,8,16,22,27,29]
private noncomputable def box1180 : List (Fin 30) := [2,3,8,15,22,27,29]
private noncomputable def box1181 : List (Fin 30) := [3,8,10,15,20,22,24]
private noncomputable def box1182 : List (Fin 30) := [1,3,10,16,24,26,29]
private noncomputable def box1183 : List (Fin 30) := [1,3,11,16,21,27,29]
private noncomputable def box1184 : List (Fin 30) := [2,4,11,16,21,23,28]
private noncomputable def box1185 : List (Fin 30) := [2,4,10,16,21,24,28]
private noncomputable def box1186 : List (Fin 30) := [2,4,10,18,20,24,28]
private noncomputable def box1187 : List (Fin 30) := [3,7,10,11,20,24,27]
private noncomputable def box1188 : List (Fin 30) := [1,7,11,14,20,25,28]
private noncomputable def box1189 : List (Fin 30) := [1,8,11,17,20,22,28]
private noncomputable def leaf181 : SignCertificate.Tree 30 := .leaf [(30,box1177),(300,box15),(120,box16),(420,box1176),(90,box1178),(30,box1179),(30,box1180),(60,box1181),(90,box1182),(180,box1183),(90,box1184),(150,box1185),(60,box1186),(60,box1187),(30,box1188),(60,box1189)] [] 420
private theorem checked181 : leaf181.checkCount tally 6 475020 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 29 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1190 : List (Fin 30) := [2,5,9,13,17,21,28]
private noncomputable def pos182 := box1190 :: pos180
private noncomputable def neg182 := box1190 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1190 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1190 ||| a) eq180
private noncomputable def box1191 : List (Fin 30) := [2,4,11,17,22,25,26]
private noncomputable def box1192 : List (Fin 30) := [4,7,10,11,18,22,27]
private noncomputable def box1193 : List (Fin 30) := [3,7,11,13,18,23,25]
private noncomputable def box1194 : List (Fin 30) := [1,4,11,18,22,23,29]
private noncomputable def box1195 : List (Fin 30) := [1,5,11,16,19,24,29]
private noncomputable def box1196 : List (Fin 30) := [1,4,11,20,22,24,28]
private noncomputable def box1197 : List (Fin 30) := [3,4,8,15,19,24,29]
private noncomputable def box1198 : List (Fin 30) := [3,6,8,16,20,23,26]
private noncomputable def box1199 : List (Fin 30) := [3,6,8,13,20,24,27]
private noncomputable def box1200 : List (Fin 30) := [1,6,10,14,20,24,29]
private noncomputable def box1201 : List (Fin 30) := [4,8,11,14,16,20,25]
private noncomputable def box1202 : List (Fin 30) := [1,4,11,15,20,25,29]
private noncomputable def box1203 : List (Fin 30) := [3,6,10,14,19,21,27]
private noncomputable def box1204 : List (Fin 30) := [3,7,11,16,19,21,24]
private noncomputable def box1205 : List (Fin 30) := [3,4,10,15,22,23,27]
private noncomputable def box1206 : List (Fin 30) := [1,3,8,18,24,26,29]
private noncomputable def box1207 : List (Fin 30) := [4,6,8,14,18,23,27]
private noncomputable def box1208 : List (Fin 30) := [4,6,9,14,18,22,26]
private noncomputable def leaf183 : SignCertificate.Tree 30 := .leaf [(30,box1191),(450,box16),(600,box15),(150,box1192),(60,box1193),(1020,box1190),(90,box1194),(30,box1195),(30,box1196),(30,box1197),(180,box1198),(30,box1199),(540,box1200),(150,box1201),(210,box1202),(150,box1203),(240,box1204),(210,box1205),(150,box1206),(60,box1207),(90,box1208)] [] 1050
private theorem checked183 : leaf183.checkCount tally 6 475020 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 29 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1209 : List (Fin 30) := [3,6,11,14,17,22,23]
private noncomputable def pos184 := box1209 :: pos182
private noncomputable def neg184 := box1209 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1209 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1209 ||| a) eq182
private noncomputable def box1210 : List (Fin 30) := [1,5,8,15,20,25,29]
private noncomputable def box1211 : List (Fin 30) := [1,5,9,13,19,27,29]
private noncomputable def box1212 : List (Fin 30) := [2,5,7,10,22,28,29]
private noncomputable def box1213 : List (Fin 30) := [2,6,10,15,18,22,28]
private noncomputable def box1214 : List (Fin 30) := [3,7,10,14,18,21,25]
private noncomputable def box1215 : List (Fin 30) := [4,7,10,13,18,20,25]
private noncomputable def box1216 : List (Fin 30) := [2,4,9,15,21,24,28]
private noncomputable def box1217 : List (Fin 30) := [1,5,10,15,20,26,28]
private noncomputable def box1218 : List (Fin 30) := [2,4,9,13,21,24,29]
private noncomputable def box1219 : List (Fin 30) := [2,4,6,13,21,28,29]
private noncomputable def box1220 : List (Fin 30) := [2,7,10,17,19,21,26]
private noncomputable def box1221 : List (Fin 30) := [2,5,8,11,19,27,29]
private noncomputable def box1222 : List (Fin 30) := [1,9,11,14,20,21,28]
private noncomputable def box1223 : List (Fin 30) := [4,8,10,13,18,20,24]
private noncomputable def box1224 : List (Fin 30) := [1,4,9,13,21,27,29]
private noncomputable def box1225 : List (Fin 30) := [1,3,8,16,21,27,29]
private noncomputable def box1226 : List (Fin 30) := [2,5,9,13,20,26,28]
private noncomputable def leaf185 : SignCertificate.Tree 30 := .leaf [(90,box1210),(120,box1211),(210,box15),(360,box1209),(30,box1212),(30,box1213),(210,box16),(30,box1214),(90,box1215),(150,box1216),(120,box1217),(60,box1218),(30,box1219),(60,box1220),(30,box1221),(30,box1222),(60,box1223),(30,box1224),(30,box1225),(30,box1226)] [] 420
private theorem checked185 : leaf185.checkCount tally 6 475020 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 29 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1227 : List (Fin 30) := [1,8,10,11,15,25,29]
private noncomputable def box1228 : List (Fin 30) := [1,8,9,17,18,21,28]
private noncomputable def box1229 : List (Fin 30) := [1,8,9,15,19,23,26]
private noncomputable def box1230 : List (Fin 30) := [2,7,10,14,16,23,26]
private noncomputable def box1231 : List (Fin 30) := [2,4,6,14,20,26,28]
private noncomputable def box1232 : List (Fin 30) := [2,4,6,15,22,26,27]
private noncomputable def box1233 : List (Fin 30) := [3,5,6,14,16,25,29]
private noncomputable def box1234 : List (Fin 30) := [2,5,6,15,19,24,29]
private noncomputable def box1235 : List (Fin 30) := [1,3,5,14,24,28,29]
private noncomputable def box1236 : List (Fin 30) := [0,7,10,15,17,28,29]
private noncomputable def box1237 : List (Fin 30) := [0,7,11,15,17,27,29]
private noncomputable def box1238 : List (Fin 30) := [5,9,11,12,17,19,22]
private noncomputable def box1239 : List (Fin 30) := [3,10,12,13,19,20,22]
private noncomputable def box1240 : List (Fin 30) := [4,8,12,13,17,20,22]
private noncomputable def box1241 : List (Fin 30) := [0,3,10,19,24,25,29]
private noncomputable def box1242 : List (Fin 30) := [0,3,15,18,21,25,29]
private noncomputable def box1243 : List (Fin 30) := [0,3,10,20,23,25,29]
private noncomputable def box1244 : List (Fin 30) := [0,3,11,18,23,25,29]
private noncomputable def box1245 : List (Fin 30) := [4,7,8,14,20,21,24]
private noncomputable def box1246 : List (Fin 30) := [5,6,7,13,18,21,27]
private noncomputable def box1247 : List (Fin 30) := [1,7,11,14,21,24,25]
private noncomputable def box1248 : List (Fin 30) := [0,11,12,15,21,23,27]
private noncomputable def leaf186 : SignCertificate.Tree 30 := .leaf [(15180,box1227),(35130,box1228),(5940,box1229),(35280,box1230),(52260,box1231),(29160,box1232),(16140,box1233),(1230,box1234),(31230,box1235),(4020,box1236),(5850,box1237),(50190,box1238),(26280,box1239),(27450,box1240),(39000,box1241),(2790,box1242),(2880,box1243),(4320,box1244),(13770,box1245),(23850,box1246),(39870,box1247),(7230,box1248),(56550,box16)] [] 122640
private theorem checked186 : leaf186.checkCount tally 6 475020 mask184 pos184 seedNeg := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 29 6 pos184 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf186 thresholdOK eq184 checked186
private theorem ok184 : SignCertificate.Excludes 29 6 pos182 seedNeg := SignCertificate.splitExcludes box1209 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 29 6 pos180 seedNeg := SignCertificate.splitExcludes box1190 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 29 6 pos178 seedNeg := SignCertificate.splitExcludes box1176 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 29 6 pos176 seedNeg := SignCertificate.splitExcludes box1166 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 29 6 pos174 seedNeg := SignCertificate.splitExcludes box1151 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 29 6 pos172 seedNeg := SignCertificate.splitExcludes box1135 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 29 6 pos170 seedNeg := SignCertificate.splitExcludes box1122 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 29 6 pos168 seedNeg := SignCertificate.splitExcludes box1110 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 29 6 pos166 seedNeg := SignCertificate.splitExcludes box1093 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 29 6 pos164 seedNeg := SignCertificate.splitExcludes box1072 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 29 6 pos162 seedNeg := SignCertificate.splitExcludes box1052 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 29 6 pos160 seedNeg := SignCertificate.splitExcludes box1042 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 29 6 pos142 seedNeg := SignCertificate.splitExcludes box1028 (by decide) ok162 ok161
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 seedNeg := SignCertificate.splitExcludes box860 (by decide) ok160 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 seedNeg := SignCertificate.splitExcludes box846 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 seedNeg := SignCertificate.splitExcludes box834 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 seedNeg := SignCertificate.splitExcludes box818 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 seedNeg := SignCertificate.splitExcludes box805 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 seedNeg := SignCertificate.splitExcludes box508 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.splitExcludes box790 (by decide) ok132 region17
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box780 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box769 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box754 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos118 seedNeg := SignCertificate.splitExcludes box745 (by decide) ok124 ok123
private theorem ok118 : SignCertificate.Excludes 29 6 pos116 seedNeg := SignCertificate.splitExcludes box732 (by decide) ok122 ok119
private theorem ok116 : SignCertificate.Excludes 29 6 pos66 seedNeg := SignCertificate.splitExcludes box727 (by decide) ok118 ok117
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 seedNeg := SignCertificate.splitExcludes box419 (by decide) ok116 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box411 (by decide) ok66 ok65
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok64 ok1

theorem region18 : SignCertificate.Excludes 29 6 [[2,4,8,10,18,21,23],[2,4,6,11,14,20,28],[3,4,6,10,15,21,25],[1,3,6,11,16,23,28],[0,6,9,13,16,25,28],[1,5,9,11,15,20,25],[1,2,5,7,17,21,29],[3,5,7,10,14,17,21],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,7,12,15,19,25,26],[0,8,12,16,18,23,27]] := ok0

end MMSConjecture.N30K7
