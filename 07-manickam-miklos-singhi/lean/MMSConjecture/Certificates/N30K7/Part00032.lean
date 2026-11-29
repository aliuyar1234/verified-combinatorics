import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00024
import MMSConjecture.Certificates.N30K7.Part00025
import MMSConjecture.Certificates.N30K7.Part00027
import MMSConjecture.Certificates.N30K7.Part00028
import MMSConjecture.Certificates.N30K7.Part00029
import MMSConjecture.Certificates.N30K7.Part00030
import MMSConjecture.Certificates.N30K7.Part00031

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def box1 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box2 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box3 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box4 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box5 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box6 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box7 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7]
private noncomputable def seedNeg : List (List (Fin 30)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [0,8,12,16,18,23,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box8 : List (Fin 30) := [0,6,13,16,20,25,27]
private noncomputable def pos0 := box8 :: seedPos
private noncomputable def neg0 := box8 :: seedNeg
private noncomputable def mask0 := fullMask 1 box8 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box8 ||| a) seedEq
private noncomputable def box9 : List (Fin 30) := [1,5,9,12,17,19,24]
private noncomputable def pos1 := box9 :: seedPos
private noncomputable def neg1 := box9 :: neg0
private noncomputable def mask1 := fullMask 1 box9 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box9 ||| a) seedEq
private noncomputable def box10 : List (Fin 30) := [3,4,15,17,21,23,29]
private noncomputable def box11 : List (Fin 30) := [4,8,11,14,20,22,27]
private noncomputable def box12 : List (Fin 30) := [4,9,10,11,22,23,29]
private noncomputable def box13 : List (Fin 30) := [3,4,8,15,23,28,29]
private noncomputable def box14 : List (Fin 30) := [3,7,9,11,23,25,29]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(30,box10),(210,box8),(30,box11),(450,box9),(30,box12),(120,box13),(30,box14)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box15 : List (Fin 30) := [2,5,8,11,15,19,23]
private noncomputable def pos3 := box15 :: pos1
private noncomputable def neg3 := box15 :: neg0
private noncomputable def mask3 := fullMask 1 box15 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box15 ||| a) eq1
private noncomputable def box16 : List (Fin 30) := [4,5,10,16,18,27,28]
private noncomputable def box17 : List (Fin 30) := [2,6,9,17,18,26,29]
private noncomputable def box18 : List (Fin 30) := [1,4,14,19,22,28,29]
private noncomputable def box19 : List (Fin 30) := [1,4,14,18,24,27,29]
private noncomputable def box20 : List (Fin 30) := [1,7,9,18,24,26,29]
private noncomputable def box21 : List (Fin 30) := [6,7,9,10,23,26,29]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(30,box16),(60,box17),(720,box8),(1320,box15),(240,box18),(240,box19),(60,box20),(30,box21)] [] 630
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box22 : List (Fin 30) := [1,4,7,10,14,22,28]
private noncomputable def pos5 := box22 :: pos3
private noncomputable def neg5 := box22 :: neg0
private noncomputable def mask5 := fullMask 1 box22 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box22 ||| a) eq3
private noncomputable def box23 : List (Fin 30) := [3,12,15,18,20,21,26]
private noncomputable def box24 : List (Fin 30) := [8,9,14,19,20,22,24]
private noncomputable def box25 : List (Fin 30) := [3,8,12,18,19,24,26]
private noncomputable def box26 : List (Fin 30) := [3,9,15,17,19,22,26]
private noncomputable def box27 : List (Fin 30) := [9,12,16,17,20,21,24]
private noncomputable def box28 : List (Fin 30) := [9,14,16,18,19,21,24]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(840,box8),(1680,box22),(270,box23),(30,box24),(510,box25),(60,box26),(60,box27),(150,box28)] [] 840
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box29 : List (Fin 30) := [0,2,9,15,19,24,29]
private noncomputable def pos7 := box29 :: pos5
private noncomputable def neg7 := box29 :: neg0
private noncomputable def mask7 := fullMask 1 box29 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box29 ||| a) eq5
private noncomputable def box30 : List (Fin 30) := [3,6,10,12,14,21,22]
private noncomputable def pos8 := box30 :: pos5
private noncomputable def neg8 := box30 :: neg7
private noncomputable def mask8 := fullMask 1 box30 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box30 ||| a) eq5
private noncomputable def box31 : List (Fin 30) := [5,7,8,16,18,25,28]
private noncomputable def box32 : List (Fin 30) := [3,5,8,18,21,27,28]
private noncomputable def box33 : List (Fin 30) := [4,5,10,18,20,26,27]
private noncomputable def box34 : List (Fin 30) := [4,5,11,16,18,25,28]
private noncomputable def box35 : List (Fin 30) := [1,5,16,19,25,26,28]
private noncomputable def box36 : List (Fin 30) := [1,8,11,18,22,26,28]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(210,box29),(300,box30),(60,box31),(30,box32),(30,box33),(150,box8),(60,box34),(30,box35),(30,box36)] [] 210
private theorem checked9 : leaf9.checkCount tally 6 475020 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box37 : List (Fin 30) := [3,4,7,13,16,22,23]
private noncomputable def pos10 := box37 :: pos8
private noncomputable def neg10 := box37 :: neg7
private noncomputable def mask10 := fullMask 1 box37 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box37 ||| a) eq8
private noncomputable def box38 : List (Fin 30) := [6,10,12,14,17,21,27]
private noncomputable def box39 : List (Fin 30) := [1,8,12,19,20,26,28]
private noncomputable def box40 : List (Fin 30) := [1,8,11,18,21,26,28]
private noncomputable def box41 : List (Fin 30) := [5,10,11,18,19,20,27]
private noncomputable def box42 : List (Fin 30) := [4,9,11,12,18,24,28]
private noncomputable def box43 : List (Fin 30) := [5,9,11,12,18,26,27]
private noncomputable def box44 : List (Fin 30) := [4,6,10,12,20,26,28]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(210,box29),(270,box37),(90,box38),(30,box39),(120,box40),(30,box41),(30,box42),(30,box43),(30,box44),(60,box8)] [] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box45 : List (Fin 30) := [1,5,7,14,18,21,26]
private noncomputable def pos12 := box45 :: pos10
private noncomputable def neg12 := box45 :: neg7
private noncomputable def mask12 := fullMask 1 box45 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box45 ||| a) eq10
private noncomputable def box46 : List (Fin 30) := [6,7,11,13,17,23,28]
private noncomputable def box47 : List (Fin 30) := [5,9,11,12,19,24,27]
private noncomputable def box48 : List (Fin 30) := [4,8,12,17,20,23,25]
private noncomputable def box49 : List (Fin 30) := [4,9,11,13,19,23,27]
private noncomputable def box50 : List (Fin 30) := [3,9,11,15,17,23,28]
private noncomputable def box51 : List (Fin 30) := [3,9,12,14,17,23,28]
private noncomputable def box52 : List (Fin 30) := [3,6,10,13,20,25,28]
private noncomputable def box53 : List (Fin 30) := [4,9,12,13,16,24,28]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(210,box29),(30,box46),(30,box47),(330,box45),(60,box48),(60,box49),(30,box50),(30,box51),(30,box52),(90,box53)] [] 210
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box54 : List (Fin 30) := [1,3,6,14,20,23,26]
private noncomputable def pos14 := box54 :: pos12
private noncomputable def neg14 := box54 :: neg7
private noncomputable def mask14 := fullMask 1 box54 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box54 ||| a) eq12
private noncomputable def box55 : List (Fin 30) := [5,7,8,15,19,24,28]
private noncomputable def box56 : List (Fin 30) := [6,10,13,17,18,21,25]
private noncomputable def box57 : List (Fin 30) := [8,10,12,17,18,21,25]
private noncomputable def box58 : List (Fin 30) := [5,9,11,13,17,22,28]
private noncomputable def box59 : List (Fin 30) := [8,9,11,12,17,25,27]
private noncomputable def box60 : List (Fin 30) := [7,8,12,13,18,22,27]
private noncomputable def box61 : List (Fin 30) := [5,8,12,14,16,22,28]
private noncomputable def box62 : List (Fin 30) := [6,8,11,15,18,21,27]
private noncomputable def box63 : List (Fin 30) := [5,9,11,15,18,21,27]
private noncomputable def box64 : List (Fin 30) := [6,7,10,12,17,25,28]
private noncomputable def box65 : List (Fin 30) := [4,8,11,12,18,24,28]
private noncomputable def box66 : List (Fin 30) := [5,8,12,13,17,22,28]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(30,box55),(1890,box29),(2670,box54),(270,box56),(270,box57),(810,box58),(90,box59),(480,box60),(270,box61),(90,box62),(450,box63),(120,box64),(330,box65),(330,box66)] [] 1890
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box67 : List (Fin 30) := [1,5,10,14,17,21,26]
private noncomputable def pos16 := box67 :: pos14
private noncomputable def neg16 := box67 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,5,9,12,17,19,24] [2,5,8,11,15,19,23] [1,4,7,10,14,22,28] [3,6,10,12,14,21,22] [3,4,7,13,16,22,23] [1,5,7,14,18,21,26] [1,3,6,14,20,23,26] [1,5,10,14,17,21,26]
private theorem cached16 : fullMask 1 box67 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box67 ||| a) eq14).trans cached16
private noncomputable def box68 : List (Fin 30) := [3,7,9,13,20,25,28]
private noncomputable def box69 : List (Fin 30) := [4,7,8,16,22,23,28]
private noncomputable def box70 : List (Fin 30) := [7,8,11,12,20,23,27]
private noncomputable def box71 : List (Fin 30) := [4,8,12,16,20,24,25]
private noncomputable def box72 : List (Fin 30) := [4,6,11,13,21,25,27]
private noncomputable def box73 : List (Fin 30) := [6,8,12,13,16,25,27]
private noncomputable def box74 : List (Fin 30) := [3,7,12,13,20,23,28]
private noncomputable def box75 : List (Fin 30) := [3,8,12,13,19,23,28]
private noncomputable def box76 : List (Fin 30) := [4,8,10,13,18,23,28]
private noncomputable def box77 : List (Fin 30) := [4,8,11,17,22,23,25]
private noncomputable def box78 : List (Fin 30) := [4,7,9,12,20,25,28]
private noncomputable def box79 : List (Fin 30) := [3,7,8,18,24,25,27]
private noncomputable def box80 : List (Fin 30) := [4,7,8,18,22,24,27]
private noncomputable def box81 : List (Fin 30) := [4,5,8,12,23,25,29]
private noncomputable def box82 : List (Fin 30) := [4,6,8,12,19,25,29]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(1710,box67),(840,box29),(90,box68),(180,box69),(30,box70),(150,box71),(30,box72),(60,box73),(210,box8),(450,box74),(30,box75),(180,box76),(150,box77),(120,box78),(30,box79),(30,box80),(30,box81),(180,box82)] [] 1050
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box83 : List (Fin 30) := [0,3,5,14,20,25,29]
private noncomputable def pos18 := box83 :: pos16
private noncomputable def neg18 := box83 :: neg7
private noncomputable def mask18 := fullMask 1 box83 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box83 ||| a) eq16
private noncomputable def box84 : List (Fin 30) := [1,5,7,11,16,23,28]
private noncomputable def pos19 := box84 :: pos16
private noncomputable def neg19 := box84 :: neg18
private noncomputable def mask19 := fullMask 1 box84 ||| mask16
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box84 ||| a) eq16
private noncomputable def box85 : List (Fin 30) := [4,9,12,14,21,22,26]
private noncomputable def box86 : List (Fin 30) := [3,10,12,16,18,22,27]
private noncomputable def box87 : List (Fin 30) := [6,10,13,16,18,21,25]
private noncomputable def box88 : List (Fin 30) := [3,6,10,15,21,25,27]
private noncomputable def box89 : List (Fin 30) := [4,8,13,17,20,21,26]
private noncomputable def box90 : List (Fin 30) := [3,8,13,18,20,22,26]
private noncomputable def box91 : List (Fin 30) := [6,9,12,14,19,21,26]
private noncomputable def box92 : List (Fin 30) := [3,9,13,17,19,22,26]
private noncomputable def box93 : List (Fin 30) := [4,10,12,14,19,21,27]
private noncomputable def box94 : List (Fin 30) := [4,10,14,18,19,21,25]
private noncomputable def box95 : List (Fin 30) := [4,8,11,15,18,22,27]
private noncomputable def box96 : List (Fin 30) := [4,8,12,16,18,21,27]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(150,box29),(270,box84),(60,box85),(60,box83),(30,box86),(30,box87),(30,box88),(60,box8),(30,box89),(60,box90),(30,box91),(30,box92),(30,box93),(30,box94),(30,box95),(30,box96)] [(60,box2)] 210
private theorem checked20 : leaf20.checkCount tally 6 475020 mask16 pos16 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos16 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq16 checked20
private noncomputable def box97 : List (Fin 30) := [1,8,11,15,17,19,24]
private noncomputable def pos21 := box97 :: pos19
private noncomputable def neg21 := box97 :: neg18
private noncomputable def mask21 := fullMask 1 box97 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box97 ||| a) eq19
private noncomputable def box98 : List (Fin 30) := [2,7,10,17,22,23,28]
private noncomputable def box99 : List (Fin 30) := [2,7,10,13,21,26,28]
private noncomputable def box100 : List (Fin 30) := [4,7,9,13,21,23,28]
private noncomputable def box101 : List (Fin 30) := [4,6,10,16,18,23,28]
private noncomputable def box102 : List (Fin 30) := [5,6,9,13,21,26,27]
private noncomputable def box103 : List (Fin 30) := [4,7,10,12,21,26,27]
private noncomputable def box104 : List (Fin 30) := [4,7,11,13,21,23,27]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(330,box97),(210,box83),(30,box98),(60,box99),(30,box100),(90,box101),(60,box102),(30,box103),(60,box104)] [] 210
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box105 : List (Fin 30) := [1,2,5,10,14,21,29]
private noncomputable def pos23 := box105 :: pos21
private noncomputable def neg23 := box105 :: neg18
private noncomputable def mask23 := fullMask 1 box105 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box105 ||| a) eq21
private noncomputable def box106 : List (Fin 30) := [4,9,11,15,19,22,26]
private noncomputable def box107 : List (Fin 30) := [3,8,9,14,19,24,28]
private noncomputable def box108 : List (Fin 30) := [7,9,12,16,19,23,24]
private noncomputable def box109 : List (Fin 30) := [3,8,10,12,21,24,28]
private noncomputable def box110 : List (Fin 30) := [3,7,12,16,18,22,28]
private noncomputable def box111 : List (Fin 30) := [3,9,12,16,18,22,27]
private noncomputable def box112 : List (Fin 30) := [4,8,9,16,18,22,28]
private noncomputable def box113 : List (Fin 30) := [4,8,9,14,18,23,28]
private noncomputable def box114 : List (Fin 30) := [4,8,12,15,18,23,26]
private noncomputable def box115 : List (Fin 30) := [4,7,11,16,19,23,26]
private noncomputable def box116 : List (Fin 30) := [3,7,11,16,21,24,26]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(420,box105),(90,box106),(420,box8),(120,box107),(120,box108),(60,box109),(90,box110),(30,box111),(30,box112),(90,box113),(120,box114),(90,box115),(120,box116)] [] 420
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box117 : List (Fin 30) := [1,3,4,10,20,25,28]
private noncomputable def pos25 := box117 :: pos23
private noncomputable def neg25 := box117 :: neg18
private noncomputable def mask25 := fullMask 1 box117 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box117 ||| a) eq23
private noncomputable def box118 : List (Fin 30) := [5,8,11,14,17,22,27]
private noncomputable def box119 : List (Fin 30) := [4,7,13,16,18,21,27]
private noncomputable def box120 : List (Fin 30) := [6,7,11,13,19,22,27]
private noncomputable def box121 : List (Fin 30) := [6,10,13,14,17,21,26]
private noncomputable def box122 : List (Fin 30) := [6,8,13,16,17,21,26]
private noncomputable def box123 : List (Fin 30) := [6,12,14,18,21,22,23]
private noncomputable def box124 : List (Fin 30) := [5,7,11,16,18,23,26]
private noncomputable def box125 : List (Fin 30) := [6,10,11,13,16,23,27]
private noncomputable def box126 : List (Fin 30) := [6,8,12,13,18,23,26]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(210,box29),(120,box118),(30,box119),(30,box120),(210,box117),(30,box121),(60,box122),(60,box123),(90,box124),(30,box125),(30,box126)] [] 210
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box127 : List (Fin 30) := [1,7,9,12,14,20,28]
private noncomputable def pos27 := box127 :: pos25
private noncomputable def neg27 := box127 :: neg18
private noncomputable def mask27 := fullMask 1 box127 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box127 ||| a) eq25
private noncomputable def box128 : List (Fin 30) := [3,6,10,17,21,23,27]
private noncomputable def box129 : List (Fin 30) := [4,8,13,17,18,23,25]
private noncomputable def box130 : List (Fin 30) := [4,6,11,17,19,24,26]
private noncomputable def box131 : List (Fin 30) := [2,5,13,18,22,24,27]
private noncomputable def box132 : List (Fin 30) := [5,8,11,15,18,22,26]
private noncomputable def box133 : List (Fin 30) := [2,6,13,17,22,23,27]
private noncomputable def box134 : List (Fin 30) := [3,6,13,16,19,23,27]
private noncomputable def box135 : List (Fin 30) := [4,9,11,16,18,22,26]
private noncomputable def box136 : List (Fin 30) := [4,8,11,14,19,23,26]
private noncomputable def box137 : List (Fin 30) := [4,8,11,15,19,22,26]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(90,box29),(240,box127),(60,box128),(60,box129),(120,box83),(60,box130),(60,box131),(60,box132),(30,box133),(30,box134),(30,box8),(30,box135),(30,box136),(30,box137)] [(30,box2)] 210
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box138 : List (Fin 30) := [3,5,8,11,17,22,26]
private noncomputable def pos29 := box138 :: pos27
private noncomputable def neg29 := box138 :: neg18
private noncomputable def mask29 := fullMask 1 box138 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box138 ||| a) eq27
private noncomputable def box139 : List (Fin 30) := [4,7,12,14,18,21,28]
private noncomputable def box140 : List (Fin 30) := [6,7,12,14,21,23,25]
private noncomputable def box141 : List (Fin 30) := [8,10,14,16,21,22,23]
private noncomputable def box142 : List (Fin 30) := [1,10,14,18,21,23,28]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(210,box29),(300,box138),(120,box139),(30,box140),(180,box8),(30,box141),(30,box142)] [] 210
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box143 : List (Fin 30) := [5,7,8,11,14,20,22]
private noncomputable def pos31 := box143 :: pos29
private noncomputable def neg31 := box143 :: neg18
private noncomputable def mask31 := fullMask 1 box143 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box143 ||| a) eq29
private noncomputable def box144 : List (Fin 30) := [1,4,12,18,23,27,28]
private noncomputable def box145 : List (Fin 30) := [2,4,14,17,19,26,28]
private noncomputable def box146 : List (Fin 30) := [2,4,13,18,19,26,28]
private noncomputable def box147 : List (Fin 30) := [4,10,11,14,17,24,26]
private noncomputable def box148 : List (Fin 30) := [3,9,12,16,18,23,26]
private noncomputable def box149 : List (Fin 30) := [3,7,10,13,17,26,28]
private noncomputable def box150 : List (Fin 30) := [3,4,9,16,23,25,28]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(150,box29),(60,box83),(240,box143),(90,box144),(30,box145),(30,box146),(120,box8),(30,box147),(90,box148),(30,box149),(30,box150)] [] 210
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box151 : List (Fin 30) := [1,4,8,13,22,23,25]
private noncomputable def pos33 := box151 :: pos31
private noncomputable def neg33 := box151 :: neg18
private noncomputable def mask33 : Nat := unionDigits% 30 1 1 mask16 [1,5,7,11,16,23,28] [1,8,11,15,17,19,24] [1,2,5,10,14,21,29] [1,3,4,10,20,25,28] [1,7,9,12,14,20,28] [3,5,8,11,17,22,26] [5,7,8,11,14,20,22] [1,4,8,13,22,23,25]
private theorem cached33 : fullMask 1 box151 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box151 ||| a) eq31).trans cached33
private noncomputable def box152 : List (Fin 30) := [6,8,11,14,17,21,27]
private noncomputable def box153 : List (Fin 30) := [7,11,12,14,17,20,26]
private noncomputable def box154 : List (Fin 30) := [3,10,12,14,18,24,26]
private noncomputable def box155 : List (Fin 30) := [5,6,11,12,20,23,28]
private noncomputable def box156 : List (Fin 30) := [2,6,11,17,20,24,27]
private noncomputable def box157 : List (Fin 30) := [5,7,10,12,16,26,28]
private noncomputable def box158 : List (Fin 30) := [5,7,12,16,17,21,27]
private noncomputable def box159 : List (Fin 30) := [6,7,10,15,17,21,28]
private noncomputable def box160 : List (Fin 30) := [3,7,12,16,18,21,28]
private noncomputable def box161 : List (Fin 30) := [2,7,10,15,20,26,27]
private noncomputable def box162 : List (Fin 30) := [2,7,10,16,19,26,27]
private noncomputable def box163 : List (Fin 30) := [6,9,10,15,18,20,27]
private noncomputable def box164 : List (Fin 30) := [3,6,11,15,18,23,28]
private noncomputable def box165 : List (Fin 30) := [5,6,11,15,18,21,28]
private noncomputable def box166 : List (Fin 30) := [6,10,11,14,17,19,28]
private noncomputable def box167 : List (Fin 30) := [5,10,11,16,17,19,28]
private noncomputable def box168 : List (Fin 30) := [6,9,12,16,17,20,26]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(3660,box29),(1470,box152),(2430,box83),(6090,box151),(660,box153),(960,box154),(180,box155),(1200,box156),(690,box157),(870,box158),(30,box159),(2610,box160),(180,box161),(1050,box162),(1320,box163),(90,box164),(1110,box165),(570,box166),(810,box167),(120,box168)] [] 6090
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box169 : List (Fin 30) := [0,4,9,14,21,26,27]
private noncomputable def pos35 := box169 :: pos33
private noncomputable def neg35 := box169 :: neg18
private noncomputable def mask35 := fullMask 1 box169 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box169 ||| a) eq33
private noncomputable def box170 : List (Fin 30) := [1,7,10,16,18,22,25]
private noncomputable def pos36 := box170 :: pos33
private noncomputable def neg36 := box170 :: neg35
private noncomputable def mask36 := fullMask 1 box170 ||| mask33
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box170 ||| a) eq33
private noncomputable def box171 : List (Fin 30) := [6,8,10,14,16,23,27]
private noncomputable def box172 : List (Fin 30) := [4,8,10,12,19,24,27]
private noncomputable def box173 : List (Fin 30) := [3,8,12,14,21,23,26]
private noncomputable def box174 : List (Fin 30) := [3,6,11,13,20,23,28]
private noncomputable def box175 : List (Fin 30) := [3,8,11,12,20,23,28]
private noncomputable def box176 : List (Fin 30) := [4,8,10,15,17,21,28]
private noncomputable def box177 : List (Fin 30) := [4,6,11,13,17,24,28]
private noncomputable def box178 : List (Fin 30) := [5,6,12,13,17,23,28]
private noncomputable def box179 : List (Fin 30) := [5,8,12,13,16,23,27]
private noncomputable def box180 : List (Fin 30) := [5,8,12,14,18,20,27]
private noncomputable def box181 : List (Fin 30) := [2,6,12,15,21,24,27]
private noncomputable def box182 : List (Fin 30) := [5,8,14,17,19,21,24]
private noncomputable def box183 : List (Fin 30) := [4,8,9,12,20,23,28]
private noncomputable def box184 : List (Fin 30) := [4,6,12,17,19,21,27]
private noncomputable def box185 : List (Fin 30) := [4,6,8,16,20,23,28]
private noncomputable def box186 : List (Fin 30) := [3,8,12,15,19,21,27]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(750,box29),(30,box171),(1470,box170),(60,box172),(120,box173),(420,box174),(60,box175),(510,box83),(210,box176),(420,box169),(270,box177),(180,box178),(390,box179),(150,box180),(150,box181),(30,box182),(90,box183),(180,box184),(30,box185),(150,box186)] [(270,box0)] 1260
private theorem checked37 : leaf37.checkCount tally 6 475020 mask33 pos33 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos33 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq33 checked37
private noncomputable def box187 : List (Fin 30) := [3,7,8,16,18,22,23]
private noncomputable def pos38 := box187 :: pos36
private noncomputable def neg38 := box187 :: neg35
private noncomputable def mask38 := fullMask 1 box187 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box187 ||| a) eq36
private noncomputable def box188 : List (Fin 30) := [6,10,12,13,17,21,26]
private noncomputable def box189 : List (Fin 30) := [4,5,10,12,20,25,28]
private noncomputable def box190 : List (Fin 30) := [5,7,11,12,17,23,28]
private noncomputable def box191 : List (Fin 30) := [5,11,12,13,17,20,27]
private noncomputable def box192 : List (Fin 30) := [6,8,11,12,15,24,28]
private noncomputable def box193 : List (Fin 30) := [2,6,10,14,19,25,28]
private noncomputable def box194 : List (Fin 30) := [5,6,11,13,18,22,28]
private noncomputable def box195 : List (Fin 30) := [5,11,13,16,17,20,25]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(180,box29),(180,box187),(60,box188),(60,box189),(150,box169),(30,box83),(60,box8),(30,box190),(30,box191),(30,box192),(30,box193),(30,box194),(30,box195)] [] 210
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box196 : List (Fin 30) := [5,8,11,15,16,18,23]
private noncomputable def pos40 := box196 :: pos38
private noncomputable def neg40 := box196 :: neg35
private noncomputable def mask40 := fullMask 1 box196 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box196 ||| a) eq38
private noncomputable def box197 : List (Fin 30) := [4,7,11,13,19,22,27]
private noncomputable def box198 : List (Fin 30) := [2,7,11,13,19,24,28]
private noncomputable def box199 : List (Fin 30) := [2,6,10,13,21,24,28]
private noncomputable def box200 : List (Fin 30) := [1,7,12,13,22,26,28]
private noncomputable def box201 : List (Fin 30) := [2,7,9,13,22,24,28]
private noncomputable def box202 : List (Fin 30) := [2,8,10,16,20,22,28]
private noncomputable def box203 : List (Fin 30) := [3,10,12,17,19,22,25]
private noncomputable def box204 : List (Fin 30) := [6,7,12,13,19,22,26]
private noncomputable def box205 : List (Fin 30) := [6,7,10,17,20,22,25]
private noncomputable def box206 : List (Fin 30) := [1,7,12,18,22,23,28]
private noncomputable def box207 : List (Fin 30) := [2,9,10,12,19,25,28]
private noncomputable def box208 : List (Fin 30) := [3,6,10,12,20,24,28]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(780,box196),(270,box29),(180,box197),(660,box169),(570,box83),(180,box198),(180,box199),(120,box200),(120,box201),(60,box202),(180,box203),(60,box204),(60,box205),(60,box206),(30,box207),(90,box208)] [] 840
private theorem checked41 : leaf41.checkCount tally 6 475020 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box209 : List (Fin 30) := [2,7,8,10,16,23,28]
private noncomputable def pos42 := box209 :: pos40
private noncomputable def neg42 := box209 :: neg35
private noncomputable def mask42 := fullMask 1 box209 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box209 ||| a) eq40
private noncomputable def box210 : List (Fin 30) := [4,9,12,13,18,20,27]
private noncomputable def box211 : List (Fin 30) := [3,11,12,17,18,22,25]
private noncomputable def box212 : List (Fin 30) := [4,7,13,17,18,22,25]
private noncomputable def box213 : List (Fin 30) := [4,6,11,14,18,22,27]
private noncomputable def box214 : List (Fin 30) := [1,6,11,17,20,24,28]
private noncomputable def box215 : List (Fin 30) := [1,11,13,16,19,22,28]
private noncomputable def box216 : List (Fin 30) := [6,11,12,16,19,22,23]
private noncomputable def box217 : List (Fin 30) := [5,11,13,15,17,22,24]
private noncomputable def box218 : List (Fin 30) := [1,10,12,17,20,23,27]
private noncomputable def box219 : List (Fin 30) := [6,10,13,15,17,21,24]
private noncomputable def box220 : List (Fin 30) := [4,8,12,13,19,22,26]
private noncomputable def box221 : List (Fin 30) := [4,6,12,15,18,21,27]
private noncomputable def box222 : List (Fin 30) := [5,10,11,13,18,21,26]
private noncomputable def box223 : List (Fin 30) := [6,8,12,13,18,21,26]
private noncomputable def box224 : List (Fin 30) := [1,6,12,18,21,24,27]
private noncomputable def box225 : List (Fin 30) := [3,6,13,17,19,22,26]
private noncomputable def box226 : List (Fin 30) := [6,9,12,15,18,19,26]
private noncomputable def box227 : List (Fin 30) := [6,9,13,15,17,19,26]
private noncomputable def box228 : List (Fin 30) := [5,8,12,18,19,20,25]
private noncomputable def box229 : List (Fin 30) := [4,7,11,17,18,20,27]
private noncomputable def box230 : List (Fin 30) := [6,10,12,16,19,20,24]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(930,box29),(2190,box209),(1320,box169),(90,box210),(360,box211),(510,box212),(240,box213),(1800,box83),(300,box214),(240,box215),(330,box216),(510,box217),(210,box218),(90,box219),(360,box220),(180,box221),(360,box222),(120,box223),(660,box224),(180,box225),(120,box226),(270,box227),(60,box228),(30,box229),(240,box230)] [] 2730
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box231 : List (Fin 30) := [2,6,12,16,19,21,25]
private noncomputable def pos44 := box231 :: pos42
private noncomputable def neg44 := box231 :: neg35
private noncomputable def mask44 := fullMask 1 box231 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box231 ||| a) eq42
private noncomputable def box232 : List (Fin 30) := [4,6,12,15,18,22,26]
private noncomputable def box233 : List (Fin 30) := [1,7,9,18,22,23,28]
private noncomputable def box234 : List (Fin 30) := [1,6,10,17,22,23,28]
private noncomputable def box235 : List (Fin 30) := [6,8,11,13,17,21,26]
private noncomputable def box236 : List (Fin 30) := [7,8,11,14,17,20,26]
private noncomputable def box237 : List (Fin 30) := [6,8,10,13,17,20,27]
private noncomputable def box238 : List (Fin 30) := [6,8,10,14,17,21,26]
private noncomputable def box239 : List (Fin 30) := [4,7,11,16,17,22,26]
private noncomputable def box240 : List (Fin 30) := [6,7,11,15,18,22,25]
private noncomputable def box241 : List (Fin 30) := [4,7,10,14,18,21,27]
private noncomputable def box242 : List (Fin 30) := [1,7,10,16,20,24,28]
private noncomputable def box243 : List (Fin 30) := [1,10,11,15,18,24,28]
private noncomputable def box244 : List (Fin 30) := [5,10,12,16,18,20,24]
private noncomputable def box245 : List (Fin 30) := [1,7,14,15,18,24,28]
private noncomputable def box246 : List (Fin 30) := [5,8,13,15,18,22,24]
private noncomputable def box247 : List (Fin 30) := [5,6,11,12,18,23,27]
private noncomputable def box248 : List (Fin 30) := [3,7,12,15,17,20,28]
private noncomputable def box249 : List (Fin 30) := [1,7,12,16,20,23,28]
private noncomputable def box250 : List (Fin 30) := [5,7,12,15,18,20,26]
private noncomputable def box251 : List (Fin 30) := [4,8,11,13,17,23,26]
private noncomputable def box252 : List (Fin 30) := [3,8,10,13,18,23,27]
private noncomputable def box253 : List (Fin 30) := [1,5,11,15,22,24,28]
private noncomputable def box254 : List (Fin 30) := [5,6,11,13,16,22,28]
private noncomputable def box255 : List (Fin 30) := [4,7,10,12,17,22,28]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(1230,box232),(11730,box29),(4230,box233),(960,box234),(2730,box235),(1590,box236),(2730,box237),(270,box238),(7350,box169),(11580,box83),(11580,box231),(4740,box239),(150,box240),(1380,box241),(2520,box242),(450,box243),(1140,box244),(1140,box245),(1140,box246),(1800,box247),(1680,box248),(1470,box249),(600,box250),(4800,box251),(10050,box252),(5190,box253),(1860,box254),(3810,box255)] [] 23310
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box256 : List (Fin 30) := [1,9,14,17,21,22,25]
private noncomputable def box257 : List (Fin 30) := [2,4,7,14,20,25,28]
private noncomputable def box258 : List (Fin 30) := [2,5,7,9,22,24,29]
private noncomputable def box259 : List (Fin 30) := [8,10,11,12,18,21,24]
private noncomputable def box260 : List (Fin 30) := [0,6,8,11,21,26,29]
private noncomputable def box261 : List (Fin 30) := [4,5,10,16,19,21,27]
private noncomputable def box262 : List (Fin 30) := [4,8,9,12,17,22,27]
private noncomputable def box263 : List (Fin 30) := [6,7,12,16,17,20,25]
private noncomputable def box264 : List (Fin 30) := [5,11,13,17,18,20,22]
private noncomputable def box265 : List (Fin 30) := [6,10,12,15,17,20,23]
private noncomputable def box266 : List (Fin 30) := [5,6,10,13,16,20,28]
private noncomputable def box267 : List (Fin 30) := [6,7,13,16,18,20,24]
private noncomputable def box268 : List (Fin 30) := [3,6,8,13,18,23,28]
private noncomputable def box269 : List (Fin 30) := [1,4,8,16,22,24,28]
private noncomputable def box270 : List (Fin 30) := [1,3,8,14,22,26,28]
private noncomputable def box271 : List (Fin 30) := [1,3,7,15,22,26,28]
private noncomputable def box272 : List (Fin 30) := [4,10,11,12,16,22,26]
private noncomputable def box273 : List (Fin 30) := [3,5,11,14,18,23,27]
private noncomputable def box274 : List (Fin 30) := [2,5,11,13,18,25,27]
private noncomputable def box275 : List (Fin 30) := [5,8,12,14,16,22,25]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(1530,box256),(60,box257),(540,box258),(1770,box259),(1230,box260),(990,box261),(390,box262),(7080,box29),(4650,box169),(3450,box263),(1710,box264),(4260,box265),(150,box266),(390,box267),(5430,box268),(1560,box269),(810,box270),(3330,box271),(1320,box272),(1650,box273),(3660,box274),(2490,box83),(150,box275)] [] 11340
private theorem checked46 : leaf46.checkCount tally 6 475020 mask44 pos44 neg35 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq44 checked46
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg35 := SignCertificate.splitExcludes box231 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg35 := SignCertificate.splitExcludes box209 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg35 := SignCertificate.splitExcludes box196 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg35 := SignCertificate.splitExcludes box187 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.splitExcludes box170 (by decide) ok38 ok37
private noncomputable def box276 : List (Fin 30) := [0,1,8,10,16,25,29]
private noncomputable def pos47 := box276 :: pos35
private noncomputable def neg47 := box276 :: neg18
private noncomputable def mask47 := fullMask 1 box276 ||| mask35
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box276 ||| a) eq35
private noncomputable def box277 : List (Fin 30) := [2,6,13,17,21,22,27]
private noncomputable def box278 : List (Fin 30) := [5,9,12,14,18,20,26]
private noncomputable def box279 : List (Fin 30) := [5,9,12,17,18,21,24]
private noncomputable def box280 : List (Fin 30) := [4,6,9,14,19,24,27]
private noncomputable def box281 : List (Fin 30) := [4,9,12,15,19,23,24]
private noncomputable def box282 : List (Fin 30) := [3,5,11,15,19,23,28]
private noncomputable def box283 : List (Fin 30) := [2,6,11,13,21,24,28]
private noncomputable def box284 : List (Fin 30) := [2,7,12,18,20,23,26]
private noncomputable def box285 : List (Fin 30) := [2,4,12,17,21,24,28]
private noncomputable def box286 : List (Fin 30) := [4,7,9,14,18,22,28]
private noncomputable def box287 : List (Fin 30) := [5,7,11,13,19,21,27]
private noncomputable def box288 : List (Fin 30) := [4,7,10,14,20,23,26]
private noncomputable def box289 : List (Fin 30) := [5,7,13,16,19,22,24]
private noncomputable def box290 : List (Fin 30) := [2,5,13,17,20,24,27]
private noncomputable def box291 : List (Fin 30) := [4,7,11,14,18,24,26]
private noncomputable def box292 : List (Fin 30) := [4,6,13,14,18,22,27]
private noncomputable def box293 : List (Fin 30) := [2,7,13,17,20,23,26]
private noncomputable def box294 : List (Fin 30) := [3,6,12,15,20,22,27]
private noncomputable def box295 : List (Fin 30) := [5,7,12,15,17,22,26]
private noncomputable def box296 : List (Fin 30) := [3,6,11,14,19,22,28]
private noncomputable def box297 : List (Fin 30) := [3,9,12,15,20,21,26]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(1230,box277),(3570,box276),(360,box278),(570,box279),(750,box280),(240,box281),(1860,box282),(270,box283),(540,box284),(390,box285),(780,box286),(240,box287),(90,box288),(210,box289),(300,box290),(840,box291),(480,box292),(840,box293),(570,box294),(30,box295),(270,box296),(870,box297)] [] 3570
private theorem checked48 : leaf48.checkCount tally 6 475020 mask35 pos35 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos35 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq35 checked48
private noncomputable def box298 : List (Fin 30) := [2,6,9,13,15,19,27]
private noncomputable def pos49 := box298 :: pos47
private noncomputable def neg49 := box298 :: neg18
private noncomputable def mask49 := fullMask 1 box298 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box298 ||| a) eq47
private noncomputable def box299 : List (Fin 30) := [7,8,11,16,19,21,24]
private noncomputable def box300 : List (Fin 30) := [1,8,12,18,21,23,28]
private noncomputable def box301 : List (Fin 30) := [1,7,10,18,22,24,28]
private noncomputable def box302 : List (Fin 30) := [4,10,11,14,18,21,26]
private noncomputable def box303 : List (Fin 30) := [4,8,11,17,21,22,24]
private noncomputable def box304 : List (Fin 30) := [4,8,12,15,17,22,26]
private noncomputable def box305 : List (Fin 30) := [7,9,11,12,17,24,26]
private noncomputable def box306 : List (Fin 30) := [1,8,11,15,21,25,28]
private noncomputable def box307 : List (Fin 30) := [1,9,10,16,20,26,28]
private noncomputable def box308 : List (Fin 30) := [1,6,11,17,20,26,28]
private noncomputable def box309 : List (Fin 30) := [5,8,11,16,19,22,24]
private noncomputable def box310 : List (Fin 30) := [6,10,11,16,17,23,24]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(30,box29),(600,box83),(630,box298),(30,box299),(240,box206),(30,box300),(210,box301),(150,box302),(210,box303),(270,box304),(90,box305),(60,box306),(60,box307),(30,box308),(30,box309),(30,box310)] [] 630
private theorem checked50 : leaf50.checkCount tally 6 475020 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box311 : List (Fin 30) := [4,9,11,13,15,17,23]
private noncomputable def pos51 := box311 :: pos49
private noncomputable def neg51 := box311 :: neg18
private noncomputable def mask51 := fullMask 1 box311 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box311 ||| a) eq49
private noncomputable def box312 : List (Fin 30) := [2,6,10,17,19,26,27]
private noncomputable def box313 : List (Fin 30) := [2,6,10,14,20,24,28]
private noncomputable def box314 : List (Fin 30) := [2,8,12,17,21,22,26]
private noncomputable def box315 : List (Fin 30) := [1,6,8,18,22,27,28]
private noncomputable def box316 : List (Fin 30) := [1,7,12,19,21,24,27]
private noncomputable def box317 : List (Fin 30) := [2,8,10,12,19,26,28]
private noncomputable def box318 : List (Fin 30) := [5,7,10,15,18,22,26]
private noncomputable def box319 : List (Fin 30) := [2,6,7,16,22,26,28]
private noncomputable def box320 : List (Fin 30) := [1,6,10,16,21,26,28]
private noncomputable def box321 : List (Fin 30) := [3,8,10,16,18,24,26]
private noncomputable def box322 : List (Fin 30) := [2,6,8,16,20,25,28]
private noncomputable def box323 : List (Fin 30) := [2,8,10,16,19,22,28]
private noncomputable def box324 : List (Fin 30) := [2,7,10,16,19,25,27]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(60,box312),(150,box313),(150,box29),(1320,box311),(1110,box83),(270,box314),(420,box315),(750,box316),(180,box317),(300,box318),(180,box319),(90,box320),(150,box321),(150,box322),(90,box323),(30,box324)] [] 1260
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box325 : List (Fin 30) := [1,4,9,17,19,23,27]
private noncomputable def pos53 := box325 :: pos51
private noncomputable def neg53 := box325 :: neg18
private noncomputable def mask53 := fullMask 1 box325 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box325 ||| a) eq51
private noncomputable def box326 : List (Fin 30) := [2,5,10,13,21,25,28]
private noncomputable def box327 : List (Fin 30) := [6,8,10,13,17,21,27]
private noncomputable def box328 : List (Fin 30) := [6,7,11,12,16,22,28]
private noncomputable def box329 : List (Fin 30) := [3,7,12,16,18,22,26]
private noncomputable def box330 : List (Fin 30) := [1,6,11,14,21,26,28]
private noncomputable def box331 : List (Fin 30) := [6,7,11,13,18,22,26]
private noncomputable def box332 : List (Fin 30) := [6,8,12,13,16,23,26]
private noncomputable def box333 : List (Fin 30) := [3,8,13,16,18,22,25]
private noncomputable def box334 : List (Fin 30) := [2,8,12,14,20,24,26]
private noncomputable def box335 : List (Fin 30) := [2,8,11,15,20,21,28]
private noncomputable def box336 : List (Fin 30) := [5,8,11,15,18,21,25]
private noncomputable def box337 : List (Fin 30) := [4,6,10,13,16,24,28]
private noncomputable def box338 : List (Fin 30) := [5,8,12,14,16,22,26]
private noncomputable def box339 : List (Fin 30) := [5,10,13,15,16,21,25]
private noncomputable def box340 : List (Fin 30) := [2,8,13,14,16,24,28]
private noncomputable def box341 : List (Fin 30) := [3,8,12,15,18,22,26]
private noncomputable def box342 : List (Fin 30) := [3,8,12,13,16,23,28]
private noncomputable def box343 : List (Fin 30) := [3,7,10,14,16,24,28]
private noncomputable def box344 : List (Fin 30) := [6,7,10,12,18,21,28]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(150,box326),(510,box29),(540,box83),(60,box327),(990,box325),(270,box328),(150,box329),(60,box330),(390,box331),(90,box332),(60,box333),(180,box334),(120,box335),(210,box336),(60,box337),(60,box338),(90,box339),(90,box340),(120,box341),(60,box342),(120,box343),(120,box344)] [] 1050
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box345 : List (Fin 30) := [1,4,10,13,17,27,28]
private noncomputable def pos55 := box345 :: pos53
private noncomputable def neg55 := box345 :: neg18
private noncomputable def mask55 := fullMask 1 box345 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box345 ||| a) eq53
private noncomputable def box346 : List (Fin 30) := [6,8,11,12,20,22,25]
private noncomputable def box347 : List (Fin 30) := [6,8,12,17,18,21,23]
private noncomputable def box348 : List (Fin 30) := [3,7,10,14,20,23,26]
private noncomputable def box349 : List (Fin 30) := [3,6,11,14,20,23,26]
private noncomputable def box350 : List (Fin 30) := [5,8,11,16,18,21,24]
private noncomputable def box351 : List (Fin 30) := [2,8,12,16,19,22,26]
private noncomputable def box352 : List (Fin 30) := [2,8,12,15,20,22,26]
private noncomputable def box353 : List (Fin 30) := [5,7,10,16,20,22,24]
private noncomputable def box354 : List (Fin 30) := [5,7,9,15,19,23,25]
private noncomputable def box355 : List (Fin 30) := [4,7,9,15,18,23,26]
private noncomputable def box356 : List (Fin 30) := [3,7,9,15,21,23,26]
private noncomputable def box357 : List (Fin 30) := [1,7,9,15,22,25,28]
private noncomputable def box358 : List (Fin 30) := [6,7,12,18,20,21,23]
private noncomputable def box359 : List (Fin 30) := [6,7,11,16,19,21,24]
private noncomputable def box360 : List (Fin 30) := [5,7,12,14,18,21,25]
private noncomputable def box361 : List (Fin 30) := [6,7,12,15,18,21,24]
private noncomputable def box362 : List (Fin 30) := [6,9,11,14,21,22,23]
private noncomputable def box363 : List (Fin 30) := [2,7,8,16,21,23,28]
private noncomputable def box364 : List (Fin 30) := [3,7,11,15,21,22,25]
private noncomputable def box365 : List (Fin 30) := [6,7,9,16,18,23,25]
private noncomputable def box366 : List (Fin 30) := [1,6,12,17,22,23,28]
private noncomputable def box367 : List (Fin 30) := [1,8,12,18,21,23,27]
private noncomputable def box368 : List (Fin 30) := [5,7,9,12,18,23,27]
private noncomputable def box369 : List (Fin 30) := [7,9,12,14,18,22,23]
private noncomputable def box370 : List (Fin 30) := [5,7,11,13,18,22,26]
private noncomputable def box371 : List (Fin 30) := [6,8,10,12,18,22,26]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(3030,box29),(570,box346),(360,box347),(5820,box345),(3270,box83),(30,box348),(1800,box349),(1590,box350),(2670,box351),(270,box352),(270,box353),(240,box354),(480,box355),(390,box356),(30,box357),(90,box358),(360,box359),(300,box360),(1050,box361),(690,box362),(330,box363),(810,box364),(1080,box365),(120,box366),(330,box367),(150,box368),(210,box369),(480,box370),(180,box371)] [] 6300
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box372 : List (Fin 30) := [3,4,8,17,18,26,28]
private noncomputable def box373 : List (Fin 30) := [6,7,10,12,18,21,26]
private noncomputable def box374 : List (Fin 30) := [4,6,8,11,21,24,27]
private noncomputable def box375 : List (Fin 30) := [1,8,13,16,19,22,28]
private noncomputable def box376 : List (Fin 30) := [1,8,12,14,19,24,28]
private noncomputable def box377 : List (Fin 30) := [4,7,10,13,14,23,28]
private noncomputable def box378 : List (Fin 30) := [3,5,12,16,19,22,26]
private noncomputable def box379 : List (Fin 30) := [3,5,12,14,19,22,27]
private noncomputable def box380 : List (Fin 30) := [4,8,10,15,17,21,25]
private noncomputable def box381 : List (Fin 30) := [2,7,11,16,18,23,26]
private noncomputable def box382 : List (Fin 30) := [4,8,11,14,17,20,26]
private noncomputable def box383 : List (Fin 30) := [1,8,12,15,20,24,27]
private noncomputable def box384 : List (Fin 30) := [2,7,10,13,20,23,27]
private noncomputable def box385 : List (Fin 30) := [1,10,13,17,19,22,26]
private noncomputable def box386 : List (Fin 30) := [1,6,12,16,20,25,27]
private noncomputable def box387 : List (Fin 30) := [1,7,12,16,20,24,27]
private noncomputable def box388 : List (Fin 30) := [1,9,11,17,20,23,27]
private noncomputable def box389 : List (Fin 30) := [1,9,12,15,20,23,27]
private noncomputable def box390 : List (Fin 30) := [4,5,9,11,19,24,28]
private noncomputable def box391 : List (Fin 30) := [4,6,9,13,16,22,28]
private noncomputable def box392 : List (Fin 30) := [3,5,9,13,18,24,28]
private noncomputable def box393 : List (Fin 30) := [3,6,10,11,18,24,28]
private noncomputable def box394 : List (Fin 30) := [4,6,11,13,17,20,28]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(30,box372),(2280,box29),(1560,box373),(1020,box374),(1410,box375),(420,box376),(570,box377),(210,box378),(1200,box379),(3810,box83),(1770,box380),(3660,box381),(90,box382),(1350,box383),(150,box384),(540,box385),(510,box386),(150,box387),(1020,box388),(690,box389),(30,box390),(2730,box391),(630,box392),(210,box393),(60,box394)] [] 6090
private theorem checked57 : leaf57.checkCount tally 6 475020 mask55 pos55 neg18 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq55 checked57
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg18 := SignCertificate.splitExcludes box345 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg18 := SignCertificate.splitExcludes box325 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg18 := SignCertificate.splitExcludes box311 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos47 neg18 := SignCertificate.splitExcludes box298 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 29 6 pos35 neg18 := SignCertificate.splitExcludes box276 (by decide) ok49 ok48
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg18 := SignCertificate.splitExcludes box169 (by decide) ok47 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg18 := SignCertificate.splitExcludes box151 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg18 := SignCertificate.splitExcludes box143 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg18 := SignCertificate.splitExcludes box138 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg18 := SignCertificate.splitExcludes box127 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg18 := SignCertificate.splitExcludes box117 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg18 := SignCertificate.splitExcludes box105 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg18 := SignCertificate.splitExcludes box97 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.splitExcludes box84 (by decide) ok21 ok20
private noncomputable def box395 : List (Fin 30) := [4,5,8,10,12,18,28]
private noncomputable def pos58 := box395 :: pos18
private noncomputable def neg58 := box395 :: neg7
private noncomputable def mask58 := fullMask 1 box395 ||| mask18
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box395 ||| a) eq18
private noncomputable def box396 : List (Fin 30) := [8,10,14,17,20,22,23]
private noncomputable def box397 : List (Fin 30) := [3,7,11,17,21,23,26]
private noncomputable def box398 : List (Fin 30) := [3,7,13,17,20,22,26]
private noncomputable def box399 : List (Fin 30) := [3,12,13,14,21,22,26]
private noncomputable def box400 : List (Fin 30) := [6,12,14,17,21,22,23]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(210,box29),(30,box396),(210,box395),(210,box8),(150,box397),(30,box398),(30,box399),(30,box400)] [] 210
private theorem checked59 : leaf59.checkCount tally 6 475020 mask18 pos18 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos18 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq18 checked59
private noncomputable def box401 : List (Fin 30) := [3,8,10,12,16,18,23]
private noncomputable def pos60 := box401 :: pos58
private noncomputable def neg60 := box401 :: neg7
private noncomputable def mask60 := fullMask 1 box401 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box401 ||| a) eq58
private noncomputable def box402 : List (Fin 30) := [1,6,14,19,22,26,27]
private noncomputable def box403 : List (Fin 30) := [5,7,11,14,19,21,27]
private noncomputable def box404 : List (Fin 30) := [5,6,12,14,20,22,27]
private noncomputable def box405 : List (Fin 30) := [3,5,8,14,22,27,28]
private noncomputable def box406 : List (Fin 30) := [1,5,13,17,23,26,28]
private noncomputable def box407 : List (Fin 30) := [4,5,7,18,21,26,28]
private noncomputable def box408 : List (Fin 30) := [1,7,12,19,21,24,28]
private noncomputable def box409 : List (Fin 30) := [1,7,11,17,22,25,28]
private noncomputable def box410 : List (Fin 30) := [1,5,11,19,23,26,28]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(150,box402),(630,box29),(30,box403),(150,box404),(990,box401),(180,box405),(90,box406),(90,box407),(30,box408),(150,box409),(660,box8),(90,box410)] [(540,box0)] 630
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box411 : List (Fin 30) := [1,5,8,13,20,23,26]
private noncomputable def pos62 := box411 :: pos60
private noncomputable def neg62 := box411 :: neg7
private noncomputable def mask62 := fullMask 1 box411 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box411 ||| a) eq60
private noncomputable def box412 : List (Fin 30) := [4,7,11,14,17,22,28]
private noncomputable def box413 : List (Fin 30) := [3,6,11,15,18,25,27]
private noncomputable def box414 : List (Fin 30) := [5,9,12,16,18,21,25]
private noncomputable def box415 : List (Fin 30) := [3,10,12,17,20,22,25]
private noncomputable def box416 : List (Fin 30) := [3,10,12,16,18,21,27]
private noncomputable def box417 : List (Fin 30) := [6,7,10,16,18,21,27]
private noncomputable def box418 : List (Fin 30) := [4,6,10,12,18,25,28]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(210,box29),(240,box411),(180,box412),(90,box413),(30,box414),(30,box415),(60,box416),(30,box417),(30,box418)] [] 210
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box419 : List (Fin 30) := [4,5,7,14,17,21,22]
private noncomputable def pos64 := box419 :: pos62
private noncomputable def neg64 := box419 :: neg7
private noncomputable def mask64 := fullMask 1 box419 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box419 ||| a) eq62
private noncomputable def box420 : List (Fin 30) := [1,6,12,16,23,25,28]
private noncomputable def box421 : List (Fin 30) := [5,9,11,15,17,20,27]
private noncomputable def box422 : List (Fin 30) := [6,8,12,13,20,23,25]
private noncomputable def box423 : List (Fin 30) := [3,9,10,12,17,26,28]
private noncomputable def box424 : List (Fin 30) := [1,10,12,16,19,25,28]
private noncomputable def box425 : List (Fin 30) := [1,8,11,18,22,26,27]
private noncomputable def box426 : List (Fin 30) := [3,8,11,13,23,25,26]
private noncomputable def box427 : List (Fin 30) := [3,8,11,13,18,23,28]
private noncomputable def box428 : List (Fin 30) := [7,8,10,12,18,23,27]
private noncomputable def box429 : List (Fin 30) := [6,8,10,11,19,26,27]
private noncomputable def box430 : List (Fin 30) := [5,9,11,12,16,26,27]
private noncomputable def box431 : List (Fin 30) := [5,8,11,12,20,25,26]
private noncomputable def box432 : List (Fin 30) := [3,8,11,12,20,26,27]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(1380,box420),(7350,box29),(660,box421),(7740,box419),(360,box422),(2580,box423),(1080,box424),(1320,box425),(3570,box8),(1110,box426),(2310,box427),(90,box428),(90,box429),(270,box430),(240,box431),(1350,box432)] [] 7350
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box433 : List (Fin 30) := [1,5,7,11,18,23,28]
private noncomputable def pos66 := box433 :: pos64
private noncomputable def neg66 := box433 :: neg7
private noncomputable def mask66 := fullMask 1 box433 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box433 ||| a) eq64
private noncomputable def box434 : List (Fin 30) := [5,8,10,14,17,22,27]
private noncomputable def box435 : List (Fin 30) := [3,6,13,14,22,25,26]
private noncomputable def box436 : List (Fin 30) := [3,6,10,13,21,26,27]
private noncomputable def box437 : List (Fin 30) := [4,9,12,14,17,21,27]
private noncomputable def box438 : List (Fin 30) := [3,10,14,17,20,21,25]
private noncomputable def box439 : List (Fin 30) := [3,9,13,16,20,22,25]
private noncomputable def box440 : List (Fin 30) := [3,12,14,16,20,21,25]
private noncomputable def box441 : List (Fin 30) := [5,10,13,15,17,20,26]
private noncomputable def box442 : List (Fin 30) := [6,8,12,13,17,21,27]
private noncomputable def box443 : List (Fin 30) := [3,8,13,15,20,22,26]
private noncomputable def box444 : List (Fin 30) := [3,6,10,14,20,25,27]
private noncomputable def box445 : List (Fin 30) := [3,6,12,16,17,25,27]
private noncomputable def box446 : List (Fin 30) := [5,8,12,13,17,24,26]
private noncomputable def box447 : List (Fin 30) := [4,7,10,16,21,22,26]
private noncomputable def box448 : List (Fin 30) := [4,6,11,18,20,22,26]
private noncomputable def box449 : List (Fin 30) := [4,8,13,16,20,21,25]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(5460,box29),(510,box434),(1290,box435),(5460,box433),(30,box436),(2610,box437),(150,box438),(210,box439),(90,box440),(60,box441),(360,box442),(1740,box443),(810,box444),(1140,box445),(630,box446),(1080,box447),(630,box448),(1140,box449)] [] 5460
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box450 : List (Fin 30) := [5,7,11,12,14,17,23]
private noncomputable def pos68 := box450 :: pos66
private noncomputable def neg68 := box450 :: neg7
private noncomputable def mask68 := fullMask 1 box450 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box450 ||| a) eq66
private noncomputable def box451 : List (Fin 30) := [1,6,11,17,22,25,28]
private noncomputable def box452 : List (Fin 30) := [5,8,11,15,17,22,26]
private noncomputable def box453 : List (Fin 30) := [3,4,8,18,21,26,28]
private noncomputable def box454 : List (Fin 30) := [3,4,10,16,21,25,28]
private noncomputable def box455 : List (Fin 30) := [3,8,14,16,20,22,25]
private noncomputable def box456 : List (Fin 30) := [1,9,10,19,22,26,27]
private noncomputable def box457 : List (Fin 30) := [3,9,10,18,20,22,26]
private noncomputable def box458 : List (Fin 30) := [3,6,10,18,21,22,27]
private noncomputable def box459 : List (Fin 30) := [1,8,13,16,22,25,27]
private noncomputable def box460 : List (Fin 30) := [1,4,13,18,22,27,28]
private noncomputable def box461 : List (Fin 30) := [4,8,10,13,20,22,27]
private noncomputable def box462 : List (Fin 30) := [4,6,10,13,21,22,28]
private noncomputable def box463 : List (Fin 30) := [4,8,10,15,20,22,26]
private noncomputable def box464 : List (Fin 30) := [1,7,10,17,22,25,28]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(30,box451),(1890,box29),(30,box452),(1860,box450),(1230,box453),(90,box454),(30,box455),(90,box456),(330,box457),(210,box458),(180,box459),(30,box460),(1350,box8),(30,box461),(300,box462),(210,box463),(210,box464)] [] 1890
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box465 : List (Fin 30) := [3,5,11,12,14,20,26]
private noncomputable def pos70 := box465 :: pos68
private noncomputable def neg70 := box465 :: neg7
private noncomputable def mask70 : Nat := unionDigits% 30 1 1 mask16 [0,3,5,14,20,25,29] [4,5,8,10,12,18,28] [3,8,10,12,16,18,23] [1,5,8,13,20,23,26] [4,5,7,14,17,21,22] [1,5,7,11,18,23,28] [5,7,11,12,14,17,23] [3,5,11,12,14,20,26]
private theorem cached70 : fullMask 1 box465 ||| mask68 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box465 ||| a) eq68).trans cached70
private noncomputable def box466 : List (Fin 30) := [5,8,10,17,18,23,25]
private noncomputable def box467 : List (Fin 30) := [1,7,10,16,22,25,28]
private noncomputable def box468 : List (Fin 30) := [1,8,13,17,21,23,28]
private noncomputable def box469 : List (Fin 30) := [4,6,8,17,21,22,28]
private noncomputable def box470 : List (Fin 30) := [4,7,10,16,18,23,26]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(210,box29),(240,box465),(60,box466),(60,box467),(60,box468),(90,box469),(90,box8),(90,box470)] [] 210
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box471 : List (Fin 30) := [1,5,12,16,18,21,26]
private noncomputable def pos72 := box471 :: pos70
private noncomputable def neg72 := box471 :: neg7
private noncomputable def mask72 := fullMask 1 box471 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box471 ||| a) eq70
private noncomputable def box472 : List (Fin 30) := [4,7,10,13,17,25,27]
private noncomputable def box473 : List (Fin 30) := [3,6,11,13,17,25,28]
private noncomputable def box474 : List (Fin 30) := [4,7,8,13,21,23,28]
private noncomputable def box475 : List (Fin 30) := [3,7,11,14,19,23,27]
private noncomputable def box476 : List (Fin 30) := [3,6,10,14,22,23,27]
private noncomputable def box477 : List (Fin 30) := [4,7,8,11,22,25,28]
private noncomputable def box478 : List (Fin 30) := [3,7,10,14,19,22,28]
private noncomputable def box479 : List (Fin 30) := [4,8,11,14,20,23,25]
private noncomputable def box480 : List (Fin 30) := [4,7,8,16,20,23,27]
private noncomputable def box481 : List (Fin 30) := [6,8,10,13,17,22,27]
private noncomputable def box482 : List (Fin 30) := [3,6,9,14,20,23,28]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(210,box29),(210,box471),(60,box472),(60,box473),(30,box474),(30,box475),(30,box476),(30,box477),(30,box478),(60,box479),(30,box480),(60,box481),(30,box482),(30,box296)] [] 210
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box483 : List (Fin 30) := [1,6,10,13,18,22,27]
private noncomputable def pos74 := box483 :: pos72
private noncomputable def neg74 := box483 :: neg7
private noncomputable def mask74 := fullMask 1 box483 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box483 ||| a) eq72
private noncomputable def box484 : List (Fin 30) := [5,8,10,14,17,23,26]
private noncomputable def box485 : List (Fin 30) := [4,7,12,14,20,23,25]
private noncomputable def box486 : List (Fin 30) := [4,6,8,11,21,25,28]
private noncomputable def box487 : List (Fin 30) := [4,5,11,12,19,25,28]
private noncomputable def box488 : List (Fin 30) := [4,8,12,16,19,21,25]
private noncomputable def box489 : List (Fin 30) := [3,4,8,15,21,26,28]
private noncomputable def box490 : List (Fin 30) := [3,7,12,15,17,21,28]
private noncomputable def box491 : List (Fin 30) := [4,7,12,17,18,21,26]
private noncomputable def box492 : List (Fin 30) := [3,7,12,16,17,25,26]
private noncomputable def box493 : List (Fin 30) := [3,5,11,14,20,23,28]
private noncomputable def box494 : List (Fin 30) := [5,8,11,12,20,23,26]
private noncomputable def box495 : List (Fin 30) := [4,7,11,17,19,21,26]
private noncomputable def box496 : List (Fin 30) := [5,7,12,14,19,21,26]
private noncomputable def box497 : List (Fin 30) := [4,7,10,15,17,25,26]
private noncomputable def box498 : List (Fin 30) := [2,5,8,16,21,25,28]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(840,box29),(330,box484),(270,box485),(30,box486),(840,box483),(60,box487),(120,box488),(150,box489),(210,box490),(30,box491),(90,box492),(210,box493),(30,box494),(90,box495),(30,box496),(90,box497),(180,box498)] [] 840
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box499 : List (Fin 30) := [1,5,8,13,16,25,28]
private noncomputable def pos76 := box499 :: pos74
private noncomputable def neg76 := box499 :: neg7
private noncomputable def mask76 := fullMask 1 box499 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box499 ||| a) eq74
private noncomputable def box500 : List (Fin 30) := [4,7,10,14,20,21,27]
private noncomputable def box501 : List (Fin 30) := [6,9,11,12,18,21,27]
private noncomputable def box502 : List (Fin 30) := [3,7,12,15,18,23,26]
private noncomputable def box503 : List (Fin 30) := [4,11,12,18,20,22,23]
private noncomputable def box504 : List (Fin 30) := [3,6,12,17,20,22,26]
private noncomputable def box505 : List (Fin 30) := [4,10,11,12,18,22,27]
private noncomputable def box506 : List (Fin 30) := [3,6,11,14,20,23,27]
private noncomputable def box507 : List (Fin 30) := [4,6,11,14,18,23,27]
private noncomputable def box508 : List (Fin 30) := [3,9,11,14,17,22,27]
private noncomputable def box509 : List (Fin 30) := [5,7,11,15,18,21,26]
private noncomputable def box510 : List (Fin 30) := [6,7,10,14,18,22,26]
private noncomputable def box511 : List (Fin 30) := [4,8,11,15,17,22,26]
private noncomputable def box512 : List (Fin 30) := [3,7,10,16,19,23,26]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(420,box29),(420,box499),(180,box500),(30,box501),(90,box502),(120,box503),(150,box504),(30,box505),(90,box506),(60,box507),(30,box508),(30,box509),(60,box510),(30,box511),(60,box512)] [] 420
private theorem checked77 : leaf77.checkCount tally 6 475020 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box513 : List (Fin 30) := [0,1,7,16,23,27,28]
private noncomputable def pos78 := box513 :: pos76
private noncomputable def neg78 := box513 :: neg7
private noncomputable def mask78 := fullMask 1 box513 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box513 ||| a) eq76
private noncomputable def box514 : List (Fin 30) := [3,5,11,16,18,24,27]
private noncomputable def box515 : List (Fin 30) := [3,6,10,12,17,22,29]
private noncomputable def box516 : List (Fin 30) := [5,8,10,12,17,22,27]
private noncomputable def box517 : List (Fin 30) := [4,6,12,14,20,23,25]
private noncomputable def box518 : List (Fin 30) := [3,7,12,14,20,23,25]
private noncomputable def box519 : List (Fin 30) := [4,9,10,13,18,22,26]
private noncomputable def box520 : List (Fin 30) := [5,9,11,13,16,22,26]
private noncomputable def box521 : List (Fin 30) := [5,8,11,13,18,21,26]
private noncomputable def box522 : List (Fin 30) := [4,10,11,16,18,20,25]
private noncomputable def box523 : List (Fin 30) := [3,8,11,15,18,22,26]
private noncomputable def box524 : List (Fin 30) := [3,7,11,16,20,22,25]
private noncomputable def box525 : List (Fin 30) := [3,6,11,17,19,22,26]
private noncomputable def box526 : List (Fin 30) := [3,8,10,14,17,21,28]
private noncomputable def box527 : List (Fin 30) := [4,6,10,14,17,23,27]
private noncomputable def box528 : List (Fin 30) := [3,6,10,13,18,23,28]
private noncomputable def box529 : List (Fin 30) := [3,6,12,14,17,22,28]
private noncomputable def box530 : List (Fin 30) := [4,6,10,13,20,22,27]
private noncomputable def box531 : List (Fin 30) := [5,8,12,14,17,21,25]
private noncomputable def box532 : List (Fin 30) := [4,8,12,13,18,20,27]
private noncomputable def box533 : List (Fin 30) := [4,7,11,13,18,21,27]
private noncomputable def box534 : List (Fin 30) := [2,4,10,17,21,25,27]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(30,box514),(1020,box513),(30,box515),(180,box516),(330,box517),(120,box518),(1440,box29),(30,box519),(30,box520),(780,box521),(330,box522),(420,box523),(210,box524),(210,box525),(90,box526),(330,box527),(210,box528),(150,box529),(210,box530),(450,box531),(90,box532),(120,box533),(30,box534)] [(540,box0)] 1470
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box535 : List (Fin 30) := [3,5,8,12,18,22,28]
private noncomputable def pos80 := box535 :: pos78
private noncomputable def neg80 := box535 :: neg7
private noncomputable def mask80 := fullMask 1 box535 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box535 ||| a) eq78
private noncomputable def box536 : List (Fin 30) := [3,4,10,13,23,26,27]
private noncomputable def box537 : List (Fin 30) := [4,6,10,12,17,26,27]
private noncomputable def box538 : List (Fin 30) := [4,8,11,14,17,22,25]
private noncomputable def box539 : List (Fin 30) := [5,9,10,13,17,23,25]
private noncomputable def box540 : List (Fin 30) := [1,10,13,18,20,23,26]
private noncomputable def box541 : List (Fin 30) := [1,7,14,17,21,23,27]
private noncomputable def box542 : List (Fin 30) := [4,7,12,13,19,21,26]
private noncomputable def box543 : List (Fin 30) := [4,7,11,14,16,23,26]
private noncomputable def box544 : List (Fin 30) := [1,6,11,16,21,25,28]
private noncomputable def box545 : List (Fin 30) := [1,7,12,17,20,25,27]
private noncomputable def box546 : List (Fin 30) := [3,6,10,16,20,22,26]
private noncomputable def box547 : List (Fin 30) := [4,6,10,16,18,22,26]
private noncomputable def box548 : List (Fin 30) := [4,6,9,12,20,23,27]
private noncomputable def box549 : List (Fin 30) := [4,10,11,14,17,21,25]
private noncomputable def box550 : List (Fin 30) := [4,9,11,14,17,20,26]
private noncomputable def box551 : List (Fin 30) := [5,8,11,13,17,21,26]
private noncomputable def box552 : List (Fin 30) := [6,7,10,11,21,23,26]
private noncomputable def box553 : List (Fin 30) := [1,7,10,17,21,26,27]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(5040,box29),(30,box536),(90,box537),(90,box538),(420,box539),(4620,box535),(90,box540),(1470,box541),(630,box542),(1530,box543),(420,box544),(480,box545),(2370,box8),(390,box546),(330,box547),(390,box548),(1260,box549),(690,box550),(330,box551),(720,box552),(210,box553)] [] 5040
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box554 : List (Fin 30) := [1,6,9,11,23,27,28]
private noncomputable def box555 : List (Fin 30) := [4,5,8,15,21,22,28]
private noncomputable def box556 : List (Fin 30) := [0,6,10,18,22,25,28]
private noncomputable def box557 : List (Fin 30) := [1,4,5,14,24,28,29]
private noncomputable def box558 : List (Fin 30) := [3,7,11,12,20,23,26]
private noncomputable def box559 : List (Fin 30) := [4,8,11,13,18,19,26]
private noncomputable def box560 : List (Fin 30) := [4,7,12,14,17,19,26]
private noncomputable def box561 : List (Fin 30) := [4,7,10,13,19,20,26]
private noncomputable def box562 : List (Fin 30) := [4,7,11,13,18,19,27]
private noncomputable def box563 : List (Fin 30) := [3,6,10,14,17,22,28]
private noncomputable def box564 : List (Fin 30) := [2,3,9,14,23,25,28]
private noncomputable def box565 : List (Fin 30) := [1,3,8,17,23,26,28]
private noncomputable def box566 : List (Fin 30) := [2,3,10,18,21,23,28]
private noncomputable def box567 : List (Fin 30) := [4,8,10,13,17,22,25]
private noncomputable def box568 : List (Fin 30) := [4,6,13,14,16,23,25]
private noncomputable def box569 : List (Fin 30) := [5,8,11,14,18,21,23]
private noncomputable def box570 : List (Fin 30) := [5,7,10,13,17,21,25]
private noncomputable def box571 : List (Fin 30) := [1,5,7,15,22,27,28]
private noncomputable def box572 : List (Fin 30) := [1,5,10,16,22,25,27]
private noncomputable def box573 : List (Fin 30) := [1,5,11,16,21,25,27]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(90,box554),(780,box555),(120,box556),(120,box557),(3000,box558),(6090,box559),(1950,box560),(540,box561),(1770,box562),(13110,box29),(6000,box563),(30,box564),(1650,box565),(1320,box566),(780,box567),(1200,box568),(3930,box569),(2850,box570),(3120,box571),(4440,box572),(3810,box573)] [] 13230
private theorem checked82 : leaf82.checkCount tally 6 475020 mask80 pos80 neg7 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq80 checked82
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg7 := SignCertificate.splitExcludes box535 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg7 := SignCertificate.splitExcludes box513 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg7 := SignCertificate.splitExcludes box499 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg7 := SignCertificate.splitExcludes box483 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg7 := SignCertificate.splitExcludes box471 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg7 := SignCertificate.splitExcludes box465 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg7 := SignCertificate.splitExcludes box450 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg7 := SignCertificate.splitExcludes box433 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg7 := SignCertificate.splitExcludes box419 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg7 := SignCertificate.splitExcludes box411 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg7 := SignCertificate.splitExcludes box401 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos18 neg7 := SignCertificate.splitExcludes box395 (by decide) ok60 ok59
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg7 := SignCertificate.splitExcludes box83 (by decide) ok58 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg7 := SignCertificate.splitExcludes box67 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg7 := SignCertificate.splitExcludes box54 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg7 := SignCertificate.splitExcludes box45 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg7 := SignCertificate.splitExcludes box37 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.splitExcludes box30 (by decide) ok10 ok9
private noncomputable def box574 : List (Fin 30) := [0,4,9,19,23,24,27]
private noncomputable def pos83 := box574 :: pos7
private noncomputable def neg83 := box574 :: neg0
private noncomputable def mask83 := fullMask 1 box574 ||| mask7
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box574 ||| a) eq7
private noncomputable def box575 : List (Fin 30) := [3,7,10,11,14,17,21]
private noncomputable def pos84 := box575 :: pos7
private noncomputable def neg84 := box575 :: neg83
private noncomputable def mask84 := fullMask 1 box575 ||| mask7
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box575 ||| a) eq7
private noncomputable def box576 : List (Fin 30) := [2,11,14,18,19,22,27]
private noncomputable def box577 : List (Fin 30) := [2,11,14,16,22,23,26]
private noncomputable def box578 : List (Fin 30) := [5,6,12,15,19,20,29]
private noncomputable def box579 : List (Fin 30) := [1,5,15,18,21,25,29]
private noncomputable def box580 : List (Fin 30) := [1,5,13,18,22,25,29]
private noncomputable def box581 : List (Fin 30) := [2,6,12,17,18,26,28]
private noncomputable def box582 : List (Fin 30) := [2,6,13,16,18,26,28]
private noncomputable def box583 : List (Fin 30) := [1,9,12,15,19,26,29]
private noncomputable def box584 : List (Fin 30) := [1,7,13,15,20,26,29]
private noncomputable def box585 : List (Fin 30) := [1,8,12,16,22,26,28]
private noncomputable def box586 : List (Fin 30) := [2,8,12,18,22,24,26]
private noncomputable def box587 : List (Fin 30) := [2,6,8,15,22,25,29]
private noncomputable def box588 : List (Fin 30) := [2,5,8,16,22,26,29]
private noncomputable def box589 : List (Fin 30) := [2,5,14,15,20,26,28]
private noncomputable def box590 : List (Fin 30) := [2,5,12,15,20,24,29]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(60,box576),(90,box577),(10830,box574),(13890,box575),(150,box578),(210,box579),(1890,box580),(2400,box581),(930,box582),(90,box583),(2250,box584),(720,box585),(5850,box8),(60,box586),(1590,box587),(3330,box588),(1050,box589),(1410,box590)] [] 10920
private theorem checked85 : leaf85.checkCount tally 6 475020 mask7 pos7 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos7 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq7 checked85
private noncomputable def box591 : List (Fin 30) := [1,3,8,14,18,21,26]
private noncomputable def pos86 := box591 :: pos84
private noncomputable def neg86 := box591 :: neg83
private noncomputable def mask86 := fullMask 1 box591 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box591 ||| a) eq84
private noncomputable def box592 : List (Fin 30) := [5,8,10,12,17,22,29]
private noncomputable def box593 : List (Fin 30) := [5,6,11,12,17,24,29]
private noncomputable def box594 : List (Fin 30) := [4,10,11,12,16,23,29]
private noncomputable def box595 : List (Fin 30) := [6,9,12,16,17,24,25]
private noncomputable def box596 : List (Fin 30) := [6,11,12,15,17,23,25]
private noncomputable def box597 : List (Fin 30) := [6,7,11,13,17,22,28]
private noncomputable def box598 : List (Fin 30) := [5,7,10,11,20,23,29]
private noncomputable def box599 : List (Fin 30) := [2,7,9,13,23,24,29]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(60,box574),(390,box591),(30,box592),(90,box593),(30,box594),(30,box595),(30,box596),(150,box8),(30,box597),(30,box598),(30,box599)] [] 210
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box600 : List (Fin 30) := [1,6,10,14,17,20,22]
private noncomputable def pos88 := box600 :: pos86
private noncomputable def neg88 := box600 :: neg83
private noncomputable def mask88 := fullMask 1 box600 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box600 ||| a) eq86
private noncomputable def box601 : List (Fin 30) := [4,5,8,12,20,27,29]
private noncomputable def box602 : List (Fin 30) := [2,5,8,16,23,25,29]
private noncomputable def box603 : List (Fin 30) := [5,6,12,13,16,23,29]
private noncomputable def box604 : List (Fin 30) := [3,5,11,13,18,25,29]
private noncomputable def box605 : List (Fin 30) := [3,5,9,13,19,26,29]
private noncomputable def box606 : List (Fin 30) := [2,7,12,14,16,27,29]
private noncomputable def box607 : List (Fin 30) := [3,8,11,14,16,23,29]
private noncomputable def box608 : List (Fin 30) := [3,5,8,15,22,27,28]
private noncomputable def box609 : List (Fin 30) := [3,8,12,13,16,26,28]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(90,box601),(60,box602),(390,box574),(30,box603),(720,box600),(120,box604),(30,box605),(60,box606),(30,box607),(30,box8),(30,box608),(210,box609)] [] 420
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box610 : List (Fin 30) := [0,4,9,14,22,23,29]
private noncomputable def pos90 := box610 :: pos88
private noncomputable def neg90 := box610 :: neg83
private noncomputable def mask90 : Nat := unionDigits% 30 1 1 seedMask [1,5,9,12,17,19,24] [2,5,8,11,15,19,23] [1,4,7,10,14,22,28] [0,2,9,15,19,24,29] [3,7,10,11,14,17,21] [1,3,8,14,18,21,26] [1,6,10,14,17,20,22] [0,4,9,14,22,23,29]
private theorem cached90 : fullMask 1 box610 ||| mask88 = mask90 := by decide +kernel
private theorem eq90 : fullUnion 1 pos90 = mask90 := (congrArg (fun a => fullMask 1 box610 ||| a) eq88).trans cached90
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg83 := SignCertificate.splitExcludes box610 (by decide) region25 region24
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg83 := SignCertificate.splitExcludes box600 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg83 := SignCertificate.splitExcludes box591 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos7 neg83 := SignCertificate.splitExcludes box575 (by decide) ok86 ok85
private theorem ok83 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box574 (by decide) region27 ok84
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box29 (by decide) ok83 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box22 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box15 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box9 (by decide) ok3 ok2
private noncomputable def box611 : List (Fin 30) := [0,3,10,15,19,25,29]
private noncomputable def pos94 := box611 :: pos0
private noncomputable def neg94 := box611 :: seedNeg
private noncomputable def mask94 := fullMask 1 box611 ||| mask0
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box611 ||| a) eq0
private noncomputable def box612 : List (Fin 30) := [1,5,8,12,16,22,27]
private noncomputable def pos95 := box612 :: pos0
private noncomputable def neg95 := box612 :: neg94
private noncomputable def mask95 := fullMask 1 box612 ||| mask0
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box612 ||| a) eq0
private noncomputable def box613 : List (Fin 30) := [5,11,14,17,19,23,24]
private noncomputable def box614 : List (Fin 30) := [4,7,13,14,19,24,26]
private noncomputable def box615 : List (Fin 30) := [4,7,14,18,20,21,26]
private noncomputable def box616 : List (Fin 30) := [4,10,11,17,20,21,26]
private noncomputable def box617 : List (Fin 30) := [4,6,10,17,22,24,26]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(210,box611),(60,box613),(30,box614),(420,box612),(90,box615),(60,box616),(30,box617)] [] 210
private theorem checked96 : leaf96.checkCount tally 6 475020 mask0 pos0 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos0 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq0 checked96
private noncomputable def box618 : List (Fin 30) := [2,5,8,13,16,20,23]
private noncomputable def pos97 := box618 :: pos95
private noncomputable def neg97 := box618 :: neg94
private noncomputable def mask97 := fullMask 1 box618 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box618 ||| a) eq95
private noncomputable def box619 : List (Fin 30) := [1,7,12,18,23,26,28]
private noncomputable def box620 : List (Fin 30) := [1,8,11,19,22,27,28]
private noncomputable def box621 : List (Fin 30) := [5,9,10,12,18,26,27]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(210,box611),(450,box618),(120,box619),(90,box620),(30,box621)] [] 210
private theorem checked98 : leaf98.checkCount tally 6 475020 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq95 checked98
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg94 := SignCertificate.splitExcludes box618 (by decide) region28 ok98
private theorem ok95 : SignCertificate.Excludes 29 6 pos0 neg94 := SignCertificate.splitExcludes box612 (by decide) ok97 ok96
private noncomputable def box622 : List (Fin 30) := [0,7,9,11,22,26,28]
private noncomputable def pos100 := box622 :: pos94
private noncomputable def neg100 := box622 :: seedNeg
private noncomputable def mask100 := fullMask 1 box622 ||| mask94
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box622 ||| a) eq94
private noncomputable def box623 : List (Fin 30) := [3,4,6,13,16,19,21]
private noncomputable def pos101 := box623 :: pos94
private noncomputable def neg101 := box623 :: neg100
private noncomputable def mask101 := fullMask 1 box623 ||| mask94
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box623 ||| a) eq94
private noncomputable def box624 : List (Fin 30) := [1,5,13,18,23,25,29]
private noncomputable def box625 : List (Fin 30) := [2,8,13,17,18,24,27]
private noncomputable def box626 : List (Fin 30) := [2,9,12,15,18,25,27]
private noncomputable def box627 : List (Fin 30) := [1,7,10,17,23,25,29]
private noncomputable def box628 : List (Fin 30) := [1,9,12,17,20,24,29]
private noncomputable def box629 : List (Fin 30) := [1,9,12,15,23,24,29]
private noncomputable def box630 : List (Fin 30) := [1,5,15,17,23,25,29]
private noncomputable def box631 : List (Fin 30) := [2,7,11,17,20,24,27]
private noncomputable def box632 : List (Fin 30) := [2,8,13,15,19,24,27]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(270,box623),(210,box622),(60,box624),(30,box625),(90,box626),(30,box627),(60,box628),(30,box629),(30,box630),(30,box631),(60,box632)] [] 210
private theorem checked102 : leaf102.checkCount tally 6 475020 mask94 pos94 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos94 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq94 checked102
private noncomputable def box633 : List (Fin 30) := [2,4,6,15,17,20,24]
private noncomputable def pos103 := box633 :: pos101
private noncomputable def neg103 := box633 :: neg100
private noncomputable def mask103 := fullMask 1 box633 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box633 ||| a) eq101
private noncomputable def box634 : List (Fin 30) := [1,7,14,17,22,23,29]
private noncomputable def box635 : List (Fin 30) := [1,10,12,14,19,27,29]
private noncomputable def box636 : List (Fin 30) := [3,10,11,13,18,23,27]
private noncomputable def box637 : List (Fin 30) := [5,10,12,13,16,22,27]
private noncomputable def box638 : List (Fin 30) := [7,11,12,13,19,22,25]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(60,box634),(390,box633),(210,box622),(150,box635),(30,box636),(30,box637),(30,box638)] [] 210
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box639 : List (Fin 30) := [2,5,10,13,15,19,23]
private noncomputable def pos105 := box639 :: pos103
private noncomputable def neg105 := box639 :: neg100
private noncomputable def mask105 := fullMask 1 box639 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box639 ||| a) eq103
private noncomputable def box640 : List (Fin 30) := [3,6,8,18,22,25,27]
private noncomputable def box641 : List (Fin 30) := [1,7,8,17,24,27,29]
private noncomputable def box642 : List (Fin 30) := [1,4,17,18,21,27,29]
private noncomputable def box643 : List (Fin 30) := [1,4,16,20,23,25,29]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(30,box640),(210,box622),(450,box639),(60,box641),(120,box642),(30,box643)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box644 : List (Fin 30) := [1,5,10,13,18,20,24]
private noncomputable def pos107 := box644 :: pos105
private noncomputable def neg107 := box644 :: neg100
private noncomputable def mask107 := fullMask 1 box644 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box644 ||| a) eq105
private noncomputable def box645 : List (Fin 30) := [4,6,9,15,16,23,29]
private noncomputable def box646 : List (Fin 30) := [3,6,8,14,17,26,29]
private noncomputable def box647 : List (Fin 30) := [3,8,13,15,17,22,27]
private noncomputable def box648 : List (Fin 30) := [3,4,7,16,23,27,29]
private noncomputable def box649 : List (Fin 30) := [4,8,12,15,17,21,27]
private noncomputable def box650 : List (Fin 30) := [2,4,14,17,19,25,29]
private noncomputable def box651 : List (Fin 30) := [3,4,11,15,19,25,29]
private noncomputable def box652 : List (Fin 30) := [2,4,15,17,21,23,29]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(210,box622),(30,box645),(360,box644),(30,box646),(90,box647),(60,box648),(30,box649),(30,box650),(30,box651),(30,box652)] [] 210
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg100 := SignCertificate.splitExcludes box644 (by decide) region29 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg100 := SignCertificate.splitExcludes box639 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg100 := SignCertificate.splitExcludes box633 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos94 neg100 := SignCertificate.splitExcludes box623 (by decide) ok103 ok102
private noncomputable def box653 : List (Fin 30) := [0,10,14,18,20,23,27]
private noncomputable def pos110 := box653 :: pos100
private noncomputable def neg110 := box653 :: seedNeg
private noncomputable def mask110 := fullMask 1 box653 ||| mask100
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box653 ||| a) eq100
private noncomputable def box654 : List (Fin 30) := [1,4,8,11,15,22,26]
private noncomputable def pos111 := box654 :: pos100
private noncomputable def neg111 := box654 :: neg110
private noncomputable def mask111 := fullMask 1 box654 ||| mask100
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box654 ||| a) eq100
private noncomputable def box655 : List (Fin 30) := [2,9,12,18,19,20,29]
private noncomputable def box656 : List (Fin 30) := [5,6,7,16,18,25,29]
private noncomputable def box657 : List (Fin 30) := [3,5,13,17,18,21,29]
private noncomputable def box658 : List (Fin 30) := [3,5,7,17,21,25,29]
private noncomputable def box659 : List (Fin 30) := [6,7,12,16,17,24,25]
private noncomputable def box660 : List (Fin 30) := [3,7,13,18,19,24,25]
private noncomputable def box661 : List (Fin 30) := [5,7,9,13,19,21,28]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(30,box655),(30,box656),(1260,box653),(2490,box654),(480,box657),(540,box658),(120,box659),(240,box660),(210,box661)] [] 1260
private theorem checked112 : leaf112.checkCount tally 6 475020 mask100 pos100 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos100 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq100 checked112
private noncomputable def box662 : List (Fin 30) := [2,5,8,11,13,17,24]
private noncomputable def pos113 := box662 :: pos111
private noncomputable def neg113 := box662 :: neg110
private noncomputable def mask113 := fullMask 1 box662 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box662 ||| a) eq111
private noncomputable def box663 : List (Fin 30) := [1,7,15,18,22,24,28]
private noncomputable def box664 : List (Fin 30) := [1,4,12,23,25,26,29]
private noncomputable def box665 : List (Fin 30) := [1,4,16,20,21,28,29]
private noncomputable def box666 : List (Fin 30) := [1,6,9,19,22,27,29]
private noncomputable def box667 : List (Fin 30) := [1,4,16,21,22,26,29]
private noncomputable def box668 : List (Fin 30) := [4,6,7,15,21,26,28]
private noncomputable def box669 : List (Fin 30) := [3,6,7,16,21,24,29]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(30,box663),(390,box662),(30,box664),(210,box653),(90,box665),(30,box666),(30,box667),(60,box668),(30,box669)] [] 210
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box670 : List (Fin 30) := [0,3,8,18,22,27,28]
private noncomputable def pos115 := box670 :: pos113
private noncomputable def neg115 := box670 :: neg110
private noncomputable def mask115 := fullMask 1 box670 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box670 ||| a) eq113
private noncomputable def box671 : List (Fin 30) := [1,5,11,14,17,20,24]
private noncomputable def pos116 := box671 :: pos113
private noncomputable def neg116 := box671 :: neg115
private noncomputable def mask116 := fullMask 1 box671 ||| mask113
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box671 ||| a) eq113
private noncomputable def box672 : List (Fin 30) := [2,9,10,12,22,23,29]
private noncomputable def box673 : List (Fin 30) := [4,6,10,15,20,23,26]
private noncomputable def box674 : List (Fin 30) := [5,8,9,13,16,21,29]
private noncomputable def box675 : List (Fin 30) := [4,7,9,13,16,25,28]
private noncomputable def box676 : List (Fin 30) := [7,8,10,13,18,22,26]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(30,box672),(210,box670),(60,box673),(390,box671),(30,box674),(150,box675),(30,box676)] [] 210
private theorem checked117 : leaf117.checkCount tally 6 475020 mask113 pos113 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos113 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq113 checked117
private noncomputable def box677 : List (Fin 30) := [2,4,7,10,14,20,26]
private noncomputable def pos118 := box677 :: pos116
private noncomputable def neg118 := box677 :: neg115
private noncomputable def mask118 := fullMask 1 box677 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box677 ||| a) eq116
private noncomputable def box678 : List (Fin 30) := [1,11,13,17,18,24,29]
private noncomputable def box679 : List (Fin 30) := [1,6,13,16,23,24,29]
private noncomputable def box680 : List (Fin 30) := [1,6,13,19,22,25,28]
private noncomputable def box681 : List (Fin 30) := [5,6,13,16,19,23,25]
private noncomputable def box682 : List (Fin 30) := [6,8,12,13,19,22,25]
private noncomputable def box683 : List (Fin 30) := [6,9,12,13,17,24,25]
private noncomputable def box684 : List (Fin 30) := [5,9,12,15,17,22,25]
private noncomputable def box685 : List (Fin 30) := [1,9,12,17,19,24,29]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(210,box670),(630,box677),(30,box678),(150,box679),(30,box680),(210,box653),(120,box681),(30,box682),(30,box683),(150,box684),(210,box685)] [] 420
private theorem checked119 : leaf119.checkCount tally 6 475020 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box686 : List (Fin 30) := [1,2,6,13,16,21,29]
private noncomputable def pos120 := box686 :: pos118
private noncomputable def neg120 := box686 :: neg115
private noncomputable def mask120 : Nat := unionDigits% 30 1 1 seedMask [0,6,13,16,20,25,27] [0,3,10,15,19,25,29] [0,7,9,11,22,26,28] [1,4,8,11,15,22,26] [2,5,8,11,13,17,24] [1,5,11,14,17,20,24] [2,4,7,10,14,20,26] [1,2,6,13,16,21,29]
private theorem cached120 : fullMask 1 box686 ||| mask118 = mask120 := by decide +kernel
private theorem eq120 : fullUnion 1 pos120 = mask120 := (congrArg (fun a => fullMask 1 box686 ||| a) eq118).trans cached120
private noncomputable def box687 : List (Fin 30) := [5,7,10,15,17,23,26]
private noncomputable def box688 : List (Fin 30) := [4,9,11,13,17,20,28]
private noncomputable def box689 : List (Fin 30) := [4,9,11,14,18,24,25]
private noncomputable def box690 : List (Fin 30) := [3,7,12,16,20,24,25]
private noncomputable def box691 : List (Fin 30) := [4,7,12,15,20,22,25]
private noncomputable def box692 : List (Fin 30) := [5,9,11,12,18,23,26]
private noncomputable def box693 : List (Fin 30) := [3,8,10,12,17,24,28]
private noncomputable def box694 : List (Fin 30) := [5,8,11,12,19,23,26]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(210,box686),(150,box670),(120,box687),(60,box653),(30,box688),(30,box278),(120,box689),(30,box690),(60,box691),(30,box692),(30,box693),(30,box694)] [] 210
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box695 : List (Fin 30) := [4,7,9,11,14,15,20]
private noncomputable def pos122 := box695 :: pos120
private noncomputable def neg122 := box695 :: neg115
private noncomputable def mask122 := fullMask 1 box695 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box695 ||| a) eq120
private noncomputable def box696 : List (Fin 30) := [1,6,10,17,22,25,29]
private noncomputable def box697 : List (Fin 30) := [1,12,16,19,21,25,26]
private noncomputable def box698 : List (Fin 30) := [1,5,12,18,21,25,29]
private noncomputable def box699 : List (Fin 30) := [2,6,13,17,23,24,26]
private noncomputable def box700 : List (Fin 30) := [2,5,10,16,18,25,29]
private noncomputable def box701 : List (Fin 30) := [1,9,12,16,19,24,29]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(210,box670),(270,box695),(30,box696),(30,box697),(120,box698),(180,box699),(30,box700),(30,box701)] [] 210
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box702 : List (Fin 30) := [2,5,8,12,15,21,25]
private noncomputable def pos124 := box702 :: pos122
private noncomputable def neg124 := box702 :: neg115
private noncomputable def mask124 := fullMask 1 box702 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box702 ||| a) eq122
private noncomputable def box703 : List (Fin 30) := [1,7,11,17,20,24,29]
private noncomputable def box704 : List (Fin 30) := [4,7,11,14,18,19,29]
private noncomputable def box705 : List (Fin 30) := [1,8,16,18,19,24,28]
private noncomputable def box706 : List (Fin 30) := [1,10,13,17,19,24,28]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(150,box703),(150,box670),(420,box702),(60,box653),(60,box704),(30,box705),(30,box706)] [] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box707 : List (Fin 30) := [0,5,9,17,23,24,28]
private noncomputable def pos126 := box707 :: pos124
private noncomputable def neg126 := box707 :: neg115
private noncomputable def mask126 := fullMask 1 box707 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box707 ||| a) eq124
private noncomputable def box708 : List (Fin 30) := [1,4,7,11,14,20,29]
private noncomputable def pos127 := box708 :: pos124
private noncomputable def neg127 := box708 :: neg126
private noncomputable def mask127 := fullMask 1 box708 ||| mask124
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box708 ||| a) eq124
private noncomputable def box709 : List (Fin 30) := [5,6,12,15,18,22,26]
private noncomputable def box710 : List (Fin 30) := [3,9,10,13,19,25,26]
private noncomputable def box711 : List (Fin 30) := [2,10,12,15,19,24,26]
private noncomputable def box712 : List (Fin 30) := [2,10,13,16,21,24,25]
private noncomputable def box713 : List (Fin 30) := [3,6,12,16,17,23,27]
private noncomputable def box714 : List (Fin 30) := [2,6,13,17,19,23,27]
private noncomputable def box715 : List (Fin 30) := [5,8,12,15,18,21,25]
private noncomputable def box716 : List (Fin 30) := [6,8,10,16,19,21,25]
private noncomputable def box717 : List (Fin 30) := [2,9,13,16,21,22,26]
private noncomputable def box718 : List (Fin 30) := [3,6,10,16,19,22,27]
private noncomputable def leaf128 : SignCertificate.Tree 30 := .leaf [(90,box670),(30,box709),(210,box708),(30,box710),(90,box711),(30,box712),(120,box707),(60,box713),(30,box714),(90,box715),(30,box716),(60,box717),(30,box718)] [] 210
private theorem checked128 : leaf128.checkCount tally 6 475020 mask124 pos124 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 29 6 pos124 neg127 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf128 thresholdOK eq124 checked128
private noncomputable def box719 : List (Fin 30) := [3,6,8,11,15,18,22]
private noncomputable def pos129 := box719 :: pos127
private noncomputable def neg129 := box719 :: neg126
private noncomputable def mask129 := fullMask 1 box719 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box719 ||| a) eq127
private noncomputable def box720 : List (Fin 30) := [1,5,13,17,20,25,29]
private noncomputable def box721 : List (Fin 30) := [2,12,13,14,20,23,26]
private noncomputable def box722 : List (Fin 30) := [1,7,12,13,21,26,29]
private noncomputable def box723 : List (Fin 30) := [1,7,11,16,21,26,28]
private noncomputable def box724 : List (Fin 30) := [2,9,13,14,20,21,28]
private noncomputable def box725 : List (Fin 30) := [2,5,12,15,21,26,27]
private noncomputable def box726 : List (Fin 30) := [2,11,14,16,18,21,27]
private noncomputable def box727 : List (Fin 30) := [1,10,14,16,20,25,27]
private noncomputable def box728 : List (Fin 30) := [2,4,13,15,19,25,29]
private noncomputable def box729 : List (Fin 30) := [2,4,12,13,21,26,29]
private noncomputable def box730 : List (Fin 30) := [1,4,13,17,21,26,29]
private noncomputable def box731 : List (Fin 30) := [2,4,10,19,20,26,28]
private noncomputable def box732 : List (Fin 30) := [1,4,14,19,20,26,29]
private noncomputable def box733 : List (Fin 30) := [2,7,10,14,20,25,27]
private noncomputable def leaf130 : SignCertificate.Tree 30 := .leaf [(30,box670),(1620,box719),(60,box720),(30,box721),(390,box722),(60,box723),(1050,box707),(60,box724),(150,box725),(120,box726),(330,box727),(180,box653),(240,box728),(150,box729),(330,box730),(60,box731),(90,box732),(450,box733)] [] 1260
private theorem checked130 : leaf130.checkCount tally 6 475020 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 29 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box734 : List (Fin 30) := [1,6,9,12,19,21,24]
private noncomputable def pos131 := box734 :: pos129
private noncomputable def neg131 := box734 :: neg126
private noncomputable def mask131 := fullMask 1 box734 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box734 ||| a) eq129
private noncomputable def box735 : List (Fin 30) := [2,5,12,15,17,25,29]
private noncomputable def box736 : List (Fin 30) := [4,7,12,14,16,25,26]
private noncomputable def box737 : List (Fin 30) := [4,8,11,15,16,23,26]
private noncomputable def box738 : List (Fin 30) := [4,7,10,15,16,20,29]
private noncomputable def box739 : List (Fin 30) := [3,5,11,14,17,23,29]
private noncomputable def box740 : List (Fin 30) := [2,5,11,16,18,26,28]
private noncomputable def box741 : List (Fin 30) := [2,5,10,14,17,27,29]
private noncomputable def box742 : List (Fin 30) := [4,9,13,15,17,20,26]
private noncomputable def leaf132 : SignCertificate.Tree 30 := .leaf [(150,box670),(300,box734),(60,box735),(30,box707),(60,box736),(60,box737),(60,box738),(60,box739),(30,box740),(30,box741),(30,box742),(30,box653)] [] 210
private theorem checked132 : leaf132.checkCount tally 6 475020 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 29 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box743 : List (Fin 30) := [1,9,11,14,15,17,23]
private noncomputable def pos133 := box743 :: pos131
private noncomputable def neg133 := box743 :: neg126
private noncomputable def mask133 := fullMask 1 box743 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box743 ||| a) eq131
private noncomputable def box744 : List (Fin 30) := [3,5,12,13,20,25,27]
private noncomputable def box745 : List (Fin 30) := [2,5,7,17,20,26,29]
private noncomputable def box746 : List (Fin 30) := [4,5,7,13,21,24,29]
private noncomputable def box747 : List (Fin 30) := [2,6,10,20,21,25,26]
private noncomputable def box748 : List (Fin 30) := [4,6,8,11,19,24,29]
private noncomputable def box749 : List (Fin 30) := [3,6,7,13,19,26,29]
private noncomputable def box750 : List (Fin 30) := [6,7,11,13,19,21,26]
private noncomputable def box751 : List (Fin 30) := [5,7,10,12,20,23,26]
private noncomputable def box752 : List (Fin 30) := [4,6,12,17,20,22,25]
private noncomputable def box753 : List (Fin 30) := [4,6,11,17,20,21,26]
private noncomputable def box754 : List (Fin 30) := [4,6,11,12,18,24,27]
private noncomputable def box755 : List (Fin 30) := [2,5,8,15,20,25,29]
private noncomputable def box756 : List (Fin 30) := [5,6,11,13,19,23,26]
private noncomputable def leaf134 : SignCertificate.Tree 30 := .leaf [(960,box670),(1560,box743),(60,box744),(120,box745),(570,box746),(390,box747),(90,box707),(60,box748),(270,box749),(30,box750),(60,box751),(90,box752),(60,box753),(30,box754),(30,box755),(120,box756)] [] 1050
private theorem checked134 : leaf134.checkCount tally 6 475020 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 29 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box757 : List (Fin 30) := [2,5,7,12,16,20,26]
private noncomputable def pos135 := box757 :: pos133
private noncomputable def neg135 := box757 :: neg126
private noncomputable def mask135 := fullMask 1 box757 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box757 ||| a) eq133
private noncomputable def box758 : List (Fin 30) := [1,4,11,18,22,25,29]
private noncomputable def box759 : List (Fin 30) := [1,8,11,14,21,24,29]
private noncomputable def box760 : List (Fin 30) := [1,9,13,15,19,23,29]
private noncomputable def box761 : List (Fin 30) := [4,10,13,14,19,22,24]
private noncomputable def box762 : List (Fin 30) := [1,9,10,15,19,25,29]
private noncomputable def box763 : List (Fin 30) := [4,9,13,15,17,21,25]
private noncomputable def box764 : List (Fin 30) := [4,7,11,14,19,23,25]
private noncomputable def box765 : List (Fin 30) := [4,10,11,15,17,22,25]
private noncomputable def box766 : List (Fin 30) := [4,6,11,14,15,22,29]
private noncomputable def box767 : List (Fin 30) := [1,11,13,15,19,24,28]
private noncomputable def leaf136 : SignCertificate.Tree 30 := .leaf [(120,box670),(300,box757),(30,box758),(60,box759),(30,box760),(30,box761),(60,box762),(90,box707),(30,box763),(60,box764),(30,box653),(30,box765),(30,box766),(30,box767)] [(30,box622)] 210
private theorem checked136 : leaf136.checkCount tally 6 475020 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 29 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box768 : List (Fin 30) := [4,6,7,10,13,17,25]
private noncomputable def pos137 := box768 :: pos135
private noncomputable def neg137 := box768 :: neg126
private noncomputable def mask137 : Nat := unionDigits% 30 1 1 mask120 [4,7,9,11,14,15,20] [2,5,8,12,15,21,25] [1,4,7,11,14,20,29] [3,6,8,11,15,18,22] [1,6,9,12,19,21,24] [1,9,11,14,15,17,23] [2,5,7,12,16,20,26] [4,6,7,10,13,17,25]
private theorem cached137 : fullMask 1 box768 ||| mask135 = mask137 := by decide +kernel
private theorem eq137 : fullUnion 1 pos137 = mask137 := (congrArg (fun a => fullMask 1 box768 ||| a) eq135).trans cached137
private noncomputable def box769 : List (Fin 30) := [2,11,15,18,21,23,24]
private noncomputable def box770 : List (Fin 30) := [2,11,15,16,20,21,26]
private noncomputable def box771 : List (Fin 30) := [1,9,11,14,20,24,29]
private noncomputable def box772 : List (Fin 30) := [1,5,11,16,23,24,29]
private noncomputable def box773 : List (Fin 30) := [1,9,14,15,20,22,29]
private noncomputable def box774 : List (Fin 30) := [1,12,13,14,19,23,29]
private noncomputable def box775 : List (Fin 30) := [1,5,12,20,21,23,29]
private noncomputable def box776 : List (Fin 30) := [2,5,11,14,19,23,29]
private noncomputable def box777 : List (Fin 30) := [2,9,12,15,19,23,26]
private noncomputable def box778 : List (Fin 30) := [1,5,12,18,20,24,29]
private noncomputable def box779 : List (Fin 30) := [1,11,13,18,21,24,26]
private noncomputable def box780 : List (Fin 30) := [2,9,12,16,20,22,26]
private noncomputable def leaf138 : SignCertificate.Tree 30 := .leaf [(1890,box670),(2430,box768),(30,box769),(1110,box770),(630,box771),(570,box772),(300,box773),(120,box774),(120,box775),(90,box776),(450,box777),(60,box778),(510,box707),(90,box779),(210,box780)] [(510,box622)] 1890
private theorem checked138 : leaf138.checkCount tally 6 475020 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 29 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box781 : List (Fin 30) := [2,7,10,13,15,19,23]
private noncomputable def pos139 := box781 :: pos137
private noncomputable def neg139 := box781 :: neg126
private noncomputable def mask139 := fullMask 1 box781 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box781 ||| a) eq137
private noncomputable def box782 : List (Fin 30) := [1,5,11,16,21,25,29]
private noncomputable def box783 : List (Fin 30) := [1,6,8,17,21,26,29]
private noncomputable def box784 : List (Fin 30) := [5,6,9,12,18,25,27]
private noncomputable def box785 : List (Fin 30) := [4,6,12,14,17,24,26]
private noncomputable def box786 : List (Fin 30) := [4,6,10,16,19,22,26]
private noncomputable def leaf140 : SignCertificate.Tree 30 := .leaf [(180,box670),(330,box781),(150,box782),(60,box783),(30,box784),(90,box785),(30,box707),(30,box786)] [] 210
private theorem checked140 : leaf140.checkCount tally 6 475020 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 29 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box787 : List (Fin 30) := [1,3,9,14,17,23,25]
private noncomputable def pos141 := box787 :: pos139
private noncomputable def neg141 := box787 :: neg126
private noncomputable def mask141 := fullMask 1 box787 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box787 ||| a) eq139
private noncomputable def box788 : List (Fin 30) := [2,6,11,13,21,23,28]
private noncomputable def box789 : List (Fin 30) := [6,10,11,13,20,22,24]
private noncomputable def box790 : List (Fin 30) := [9,11,12,13,16,20,26]
private noncomputable def box791 : List (Fin 30) := [5,7,10,13,16,20,29]
private noncomputable def box792 : List (Fin 30) := [6,7,11,13,16,19,29]
private noncomputable def box793 : List (Fin 30) := [5,7,12,13,16,19,29]
private noncomputable def box794 : List (Fin 30) := [2,8,12,13,19,21,29]
private noncomputable def box795 : List (Fin 30) := [6,7,11,12,16,20,29]
private noncomputable def box796 : List (Fin 30) := [2,7,12,16,19,21,28]
private noncomputable def box797 : List (Fin 30) := [6,7,11,12,20,22,26]
private noncomputable def box798 : List (Fin 30) := [5,6,12,15,18,21,26]
private noncomputable def leaf142 : SignCertificate.Tree 30 := .leaf [(60,box788),(510,box670),(1020,box787),(60,box789),(30,box790),(120,box653),(150,box791),(150,box792),(60,box793),(120,box794),(150,box795),(60,box796),(60,box797),(150,box798)] [] 630
private theorem checked142 : leaf142.checkCount tally 6 475020 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 29 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box799 : List (Fin 30) := [0,10,12,18,21,22,25]
private noncomputable def pos143 := box799 :: pos141
private noncomputable def neg143 := box799 :: neg126
private noncomputable def mask143 := fullMask 1 box799 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box799 ||| a) eq141
private noncomputable def box800 : List (Fin 30) := [1,2,6,13,19,24,29]
private noncomputable def pos144 := box800 :: pos141
private noncomputable def neg144 := box800 :: neg143
private noncomputable def mask144 := fullMask 1 box800 ||| mask141
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box800 ||| a) eq141
private noncomputable def box801 : List (Fin 30) := [4,5,9,16,20,25,26]
private noncomputable def box802 : List (Fin 30) := [4,9,11,15,17,22,25]
private noncomputable def box803 : List (Fin 30) := [4,7,10,15,16,22,27]
private noncomputable def box804 : List (Fin 30) := [4,6,11,15,16,23,27]
private noncomputable def box805 : List (Fin 30) := [5,8,9,12,16,25,27]
private noncomputable def box806 : List (Fin 30) := [5,8,10,14,17,21,26]
private noncomputable def box807 : List (Fin 30) := [5,8,9,14,17,23,26]
private noncomputable def box808 : List (Fin 30) := [3,7,10,15,20,22,26]
private noncomputable def box809 : List (Fin 30) := [3,9,12,16,19,20,26]
private noncomputable def box810 : List (Fin 30) := [3,8,11,15,19,21,26]
private noncomputable def box811 : List (Fin 30) := [3,9,11,12,16,23,28]
private noncomputable def box812 : List (Fin 30) := [3,10,12,15,16,23,26]
private noncomputable def box813 : List (Fin 30) := [5,7,11,15,17,21,26]
private noncomputable def box814 : List (Fin 30) := [4,7,12,14,16,20,28]
private noncomputable def box815 : List (Fin 30) := [5,9,11,15,18,20,25]
private noncomputable def box816 : List (Fin 30) := [4,7,11,12,20,23,26]
private noncomputable def box817 : List (Fin 30) := [3,8,11,14,18,23,26]
private noncomputable def box818 : List (Fin 30) := [3,9,11,14,17,21,27]
private noncomputable def box819 : List (Fin 30) := [3,5,11,16,18,23,27]
private noncomputable def leaf145 : SignCertificate.Tree 30 := .leaf [(3870,box670),(510,box801),(4140,box799),(1230,box802),(10920,box800),(2640,box803),(1470,box804),(510,box805),(2520,box806),(1620,box807),(1020,box808),(540,box809),(1620,box810),(60,box811),(600,box812),(720,box813),(4080,box814),(1620,box815),(2910,box707),(990,box816),(780,box817),(1920,box818),(510,box819)] [] 10920
private theorem checked145 : leaf145.checkCount tally 6 475020 mask141 pos141 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 29 6 pos141 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf145 thresholdOK eq141 checked145
private noncomputable def box820 : List (Fin 30) := [2,7,10,12,14,20,26]
private noncomputable def pos146 := box820 :: pos144
private noncomputable def neg146 := box820 :: neg143
private noncomputable def mask146 := fullMask 1 box820 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box820 ||| a) eq144
private noncomputable def box821 : List (Fin 30) := [1,6,13,16,19,26,28]
private noncomputable def box822 : List (Fin 30) := [1,6,13,17,18,24,29]
private noncomputable def box823 : List (Fin 30) := [1,6,14,16,19,23,29]
private noncomputable def box824 : List (Fin 30) := [1,6,11,17,18,25,29]
private noncomputable def box825 : List (Fin 30) := [1,5,9,16,22,25,29]
private noncomputable def box826 : List (Fin 30) := [1,8,9,17,21,23,29]
private noncomputable def box827 : List (Fin 30) := [1,7,9,16,21,24,29]
private noncomputable def box828 : List (Fin 30) := [4,6,11,16,19,22,25]
private noncomputable def box829 : List (Fin 30) := [1,8,11,16,19,23,29]
private noncomputable def box830 : List (Fin 30) := [1,9,11,17,19,22,29]
private noncomputable def box831 : List (Fin 30) := [4,8,9,15,17,19,29]
private noncomputable def leaf147 : SignCertificate.Tree 30 := .leaf [(30,box821),(90,box822),(120,box823),(210,box824),(750,box670),(1920,box820),(360,box825),(30,box826),(90,box827),(870,box707),(420,box828),(60,box799),(30,box829),(60,box830),(60,box831)] [(600,box622)] 1050
private theorem checked147 : leaf147.checkCount tally 6 475020 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 29 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box832 : List (Fin 30) := [1,3,6,12,17,25,28]
private noncomputable def pos148 := box832 :: pos146
private noncomputable def neg148 := box832 :: neg143
private noncomputable def mask148 := fullMask 1 box832 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box832 ||| a) eq146
private noncomputable def box833 : List (Fin 30) := [2,5,14,15,20,23,27]
private noncomputable def box834 : List (Fin 30) := [4,7,11,16,19,23,24]
private noncomputable def box835 : List (Fin 30) := [5,7,9,14,16,22,27]
private noncomputable def box836 : List (Fin 30) := [2,7,9,15,20,24,27]
private noncomputable def box837 : List (Fin 30) := [4,8,11,15,16,20,27]
private noncomputable def box838 : List (Fin 30) := [5,9,11,14,18,21,24]
private noncomputable def box839 : List (Fin 30) := [2,5,9,14,18,24,29]
private noncomputable def box840 : List (Fin 30) := [2,7,9,14,17,23,29]
private noncomputable def box841 : List (Fin 30) := [2,7,8,15,18,23,29]
private noncomputable def box842 : List (Fin 30) := [2,6,8,14,20,23,29]
private noncomputable def box843 : List (Fin 30) := [4,7,11,15,19,20,26]
private noncomputable def box844 : List (Fin 30) := [5,7,10,14,16,23,26]
private noncomputable def box845 : List (Fin 30) := [4,8,10,13,16,22,27]
private noncomputable def box846 : List (Fin 30) := [4,7,11,13,16,22,27]
private noncomputable def leaf149 : SignCertificate.Tree 30 := .leaf [(90,box833),(930,box832),(660,box799),(120,box834),(60,box835),(120,box836),(480,box837),(180,box838),(210,box839),(210,box707),(60,box840),(120,box841),(150,box842),(30,box843),(90,box844),(90,box845),(30,box846)] [(30,box8)] 840
private theorem checked149 : leaf149.checkCount tally 6 475020 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 29 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box847 : List (Fin 30) := [3,5,9,12,16,20,24]
private noncomputable def pos150 := box847 :: pos148
private noncomputable def neg150 := box847 :: neg143
private noncomputable def mask150 := fullMask 1 box847 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box847 ||| a) eq148
private noncomputable def box848 : List (Fin 30) := [2,7,14,15,19,23,26]
private noncomputable def box849 : List (Fin 30) := [1,7,13,15,17,25,29]
private noncomputable def box850 : List (Fin 30) := [1,5,11,15,19,26,29]
private noncomputable def box851 : List (Fin 30) := [2,7,11,14,19,23,27]
private noncomputable def box852 : List (Fin 30) := [2,6,10,14,19,23,28]
private noncomputable def box853 : List (Fin 30) := [2,6,8,14,17,26,29]
private noncomputable def box854 : List (Fin 30) := [1,8,11,14,21,25,28]
private noncomputable def box855 : List (Fin 30) := [1,7,11,15,20,25,28]
private noncomputable def box856 : List (Fin 30) := [1,4,8,17,23,26,29]
private noncomputable def box857 : List (Fin 30) := [2,6,9,15,17,23,29]
private noncomputable def leaf151 : SignCertificate.Tree 30 := .leaf [(120,box670),(270,box847),(90,box799),(30,box848),(60,box849),(60,box850),(90,box851),(30,box852),(30,box853),(30,box854),(30,box855),(30,box856),(30,box857)] [] 210
private theorem checked151 : leaf151.checkCount tally 6 475020 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 29 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box858 : List (Fin 30) := [3,6,7,10,12,16,29]
private noncomputable def pos152 := box858 :: pos150
private noncomputable def neg152 := box858 :: neg143
private noncomputable def mask152 := fullMask 1 box858 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box858 ||| a) eq150
private noncomputable def box859 : List (Fin 30) := [1,9,15,19,21,23,25]
private noncomputable def box860 : List (Fin 30) := [2,4,13,17,20,23,27]
private noncomputable def box861 : List (Fin 30) := [2,4,12,17,19,25,27]
private noncomputable def box862 : List (Fin 30) := [1,5,12,17,20,25,28]
private noncomputable def box863 : List (Fin 30) := [1,8,14,17,20,24,26]
private noncomputable def box864 : List (Fin 30) := [2,5,9,14,19,25,28]
private noncomputable def box865 : List (Fin 30) := [2,5,14,15,21,22,27]
private noncomputable def box866 : List (Fin 30) := [2,5,9,15,20,26,27]
private noncomputable def box867 : List (Fin 30) := [1,4,13,19,21,24,28]
private noncomputable def box868 : List (Fin 30) := [1,8,11,15,20,24,28]
private noncomputable def box869 : List (Fin 30) := [4,5,9,15,18,23,27]
private noncomputable def box870 : List (Fin 30) := [2,8,11,15,19,23,26]
private noncomputable def box871 : List (Fin 30) := [1,9,13,15,20,22,28]
private noncomputable def box872 : List (Fin 30) := [4,9,11,15,18,20,25]
private noncomputable def box873 : List (Fin 30) := [1,4,14,16,22,25,28]
private noncomputable def box874 : List (Fin 30) := [1,5,11,19,22,25,27]
private noncomputable def box875 : List (Fin 30) := [1,4,11,17,21,27,28]
private noncomputable def leaf153 : SignCertificate.Tree 30 := .leaf [(720,box670),(3990,box858),(2400,box799),(150,box859),(660,box860),(300,box861),(870,box707),(120,box862),(1980,box863),(720,box864),(300,box865),(750,box866),(1110,box867),(30,box868),(1050,box869),(1260,box870),(360,box871),(90,box872),(30,box873),(180,box874),(30,box875)] [] 3990
private theorem checked153 : leaf153.checkCount tally 6 475020 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 29 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box876 : List (Fin 30) := [3,4,7,9,15,23,27]
private noncomputable def pos154 := box876 :: pos152
private noncomputable def neg154 := box876 :: neg143
private noncomputable def mask154 : Nat := unionDigits% 30 1 1 mask137 [2,7,10,13,15,19,23] [1,3,9,14,17,23,25] [1,2,6,13,19,24,29] [2,7,10,12,14,20,26] [1,3,6,12,17,25,28] [3,5,9,12,16,20,24] [3,6,7,10,12,16,29] [3,4,7,9,15,23,27]
private theorem cached154 : fullMask 1 box876 ||| mask152 = mask154 := by decide +kernel
private theorem eq154 : fullUnion 1 pos154 = mask154 := (congrArg (fun a => fullMask 1 box876 ||| a) eq152).trans cached154
private noncomputable def box877 : List (Fin 30) := [1,5,11,13,20,26,29]
private noncomputable def box878 : List (Fin 30) := [2,11,14,16,19,20,26]
private noncomputable def box879 : List (Fin 30) := [2,6,10,13,17,23,29]
private noncomputable def box880 : List (Fin 30) := [1,7,12,14,18,24,29]
private noncomputable def box881 : List (Fin 30) := [1,5,12,17,20,24,28]
private noncomputable def box882 : List (Fin 30) := [1,6,11,16,20,24,28]
private noncomputable def box883 : List (Fin 30) := [1,5,8,16,20,26,29]
private noncomputable def box884 : List (Fin 30) := [1,8,12,17,19,21,29]
private noncomputable def box885 : List (Fin 30) := [4,6,13,14,16,20,28]
private noncomputable def box886 : List (Fin 30) := [5,6,12,14,19,20,26]
private noncomputable def box887 : List (Fin 30) := [2,6,8,14,17,25,29]
private noncomputable def box888 : List (Fin 30) := [2,6,8,13,17,26,29]
private noncomputable def box889 : List (Fin 30) := [1,6,13,14,17,26,29]
private noncomputable def box890 : List (Fin 30) := [2,5,11,14,19,23,28]
private noncomputable def box891 : List (Fin 30) := [5,8,12,13,16,19,27]
private noncomputable def box892 : List (Fin 30) := [2,6,13,18,19,20,28]
private noncomputable def box893 : List (Fin 30) := [5,8,10,14,17,20,26]
private noncomputable def box894 : List (Fin 30) := [5,7,12,15,17,19,26]
private noncomputable def leaf155 : SignCertificate.Tree 30 := .leaf [(810,box670),(34470,box876),(90,box877),(7320,box878),(31200,box799),(5490,box879),(1320,box880),(1440,box881),(10020,box882),(9120,box883),(4080,box884),(810,box885),(1830,box886),(4080,box887),(5160,box888),(5940,box889),(11280,box890),(2430,box891),(3270,box375),(1950,box892),(2700,box893),(3120,box894),(3270,box707)] [] 35280
private theorem checked155 : leaf155.checkCount tally 6 475020 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 29 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box895 : List (Fin 30) := [0,1,8,16,23,26,29]
private noncomputable def pos156 := box895 :: pos154
private noncomputable def neg156 := box895 :: neg143
private noncomputable def mask156 := fullMask 1 box895 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box895 ||| a) eq154
private noncomputable def box896 : List (Fin 30) := [2,4,11,15,18,25,28]
private noncomputable def box897 : List (Fin 30) := [5,10,12,13,18,19,25]
private noncomputable def box898 : List (Fin 30) := [3,9,10,13,19,24,25]
private noncomputable def box899 : List (Fin 30) := [3,10,13,14,17,21,25]
private noncomputable def box900 : List (Fin 30) := [3,6,11,15,20,21,26]
private noncomputable def box901 : List (Fin 30) := [5,9,11,14,17,19,25]
private noncomputable def box902 : List (Fin 30) := [3,7,12,15,20,22,24]
private noncomputable def box903 : List (Fin 30) := [4,9,12,14,17,21,24]
private noncomputable def box904 : List (Fin 30) := [4,6,10,13,20,24,25]
private noncomputable def box905 : List (Fin 30) := [4,7,10,13,18,20,27]
private noncomputable def box906 : List (Fin 30) := [2,7,12,17,20,22,25]
private noncomputable def box907 : List (Fin 30) := [3,6,12,13,17,21,28]
private noncomputable def box908 : List (Fin 30) := [5,6,10,17,18,21,25]
private noncomputable def box909 : List (Fin 30) := [5,7,11,14,17,21,25]
private noncomputable def box910 : List (Fin 30) := [2,5,9,14,19,24,28]
private noncomputable def box911 : List (Fin 30) := [3,5,11,13,18,24,27]
private noncomputable def box912 : List (Fin 30) := [3,6,12,15,17,21,27]
private noncomputable def box913 : List (Fin 30) := [2,6,11,15,19,22,27]
private noncomputable def box914 : List (Fin 30) := [4,6,12,15,17,22,25]
private noncomputable def box915 : List (Fin 30) := [3,6,9,12,20,22,28]
private noncomputable def box916 : List (Fin 30) := [4,9,11,15,16,21,25]
private noncomputable def leaf157 : SignCertificate.Tree 30 := .leaf [(6450,box896),(47880,box895),(900,box897),(2700,box898),(6330,box899),(840,box900),(3660,box901),(11280,box902),(4560,box903),(1590,box904),(26250,box905),(810,box906),(8760,box907),(4290,box799),(5190,box908),(10380,box909),(22950,box910),(4800,box911),(2610,box912),(17670,box913),(4110,box914),(10560,box915),(4920,box916)] [(840,box622),(3450,box8)] 47880
private theorem checked157 : leaf157.checkCount tally 6 475020 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 29 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box917 : List (Fin 30) := [4,7,12,14,16,19,21]
private noncomputable def pos158 := box917 :: pos156
private noncomputable def neg158 := box917 :: neg143
private noncomputable def mask158 := fullMask 1 box917 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box917 ||| a) eq156
private noncomputable def box918 : List (Fin 30) := [3,6,11,15,17,23,26]
private noncomputable def box919 : List (Fin 30) := [1,9,11,17,21,23,26]
private noncomputable def box920 : List (Fin 30) := [1,9,11,15,20,23,27]
private noncomputable def box921 : List (Fin 30) := [2,6,9,13,17,23,29]
private noncomputable def box922 : List (Fin 30) := [1,6,9,15,18,25,29]
private noncomputable def box923 : List (Fin 30) := [1,5,10,14,20,25,29]
private noncomputable def box924 : List (Fin 30) := [1,6,10,13,20,24,29]
private noncomputable def box925 : List (Fin 30) := [2,7,10,15,19,23,26]
private noncomputable def box926 : List (Fin 30) := [2,6,11,15,18,25,26]
private noncomputable def box927 : List (Fin 30) := [2,8,10,13,20,24,26]
private noncomputable def box928 : List (Fin 30) := [1,5,11,13,20,25,29]
private noncomputable def box929 : List (Fin 30) := [3,5,11,15,19,22,26]
private noncomputable def box930 : List (Fin 30) := [2,5,11,15,20,22,27]
private noncomputable def box931 : List (Fin 30) := [2,5,10,15,18,25,27]
private noncomputable def box932 : List (Fin 30) := [3,7,10,15,17,22,26]
private noncomputable def box933 : List (Fin 30) := [1,6,10,16,22,25,27]
private noncomputable def box934 : List (Fin 30) := [2,6,10,11,17,25,29]
private noncomputable def box935 : List (Fin 30) := [3,9,11,14,16,22,26]
private noncomputable def box936 : List (Fin 30) := [1,5,9,13,21,26,29]
private noncomputable def box937 : List (Fin 30) := [2,5,9,14,21,24,27]
private noncomputable def box938 : List (Fin 30) := [1,4,9,15,22,25,29]
private noncomputable def box939 : List (Fin 30) := [1,6,9,12,23,25,29]
private noncomputable def box940 : List (Fin 30) := [1,3,9,17,23,26,29]
private noncomputable def leaf159 : SignCertificate.Tree 30 := .leaf [(3120,box670),(810,box918),(150,box919),(630,box920),(30,box799),(4860,box917),(780,box921),(2130,box707),(180,box922),(30,box923),(1230,box924),(150,box925),(1200,box926),(1590,box927),(1650,box928),(240,box929),(150,box930),(720,box931),(780,box932),(360,box933),(360,box934),(60,box935),(30,box936),(300,box937),(390,box938),(360,box939),(240,box940)] [(30,box8)] 5250
private theorem checked159 : leaf159.checkCount tally 6 475020 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 29 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box941 : List (Fin 30) := [1,4,12,14,20,24,27]
private noncomputable def pos160 := box941 :: pos158
private noncomputable def neg160 := box941 :: neg143
private noncomputable def mask160 := fullMask 1 box941 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box941 ||| a) eq158
private noncomputable def box942 : List (Fin 30) := [3,7,11,13,19,21,26]
private noncomputable def box943 : List (Fin 30) := [3,6,8,13,18,20,29]
private noncomputable def box944 : List (Fin 30) := [2,6,8,16,19,25,26]
private noncomputable def box945 : List (Fin 30) := [2,6,9,15,19,24,26]
private noncomputable def box946 : List (Fin 30) := [2,6,10,11,17,23,29]
private noncomputable def box947 : List (Fin 30) := [4,6,8,14,17,24,26]
private noncomputable def box948 : List (Fin 30) := [5,7,10,15,16,20,26]
private noncomputable def box949 : List (Fin 30) := [3,7,11,15,16,22,26]
private noncomputable def box950 : List (Fin 30) := [1,6,10,16,19,23,28]
private noncomputable def box951 : List (Fin 30) := [1,6,9,15,18,23,29]
private noncomputable def box952 : List (Fin 30) := [5,8,11,14,17,19,25]
private noncomputable def box953 : List (Fin 30) := [2,4,10,14,19,23,28]
private noncomputable def box954 : List (Fin 30) := [5,6,9,11,16,22,28]
private noncomputable def box955 : List (Fin 30) := [2,5,8,13,19,22,29]
private noncomputable def box956 : List (Fin 30) := [2,6,9,13,16,23,29]
private noncomputable def box957 : List (Fin 30) := [1,4,11,13,19,26,29]
private noncomputable def box958 : List (Fin 30) := [2,5,9,13,17,25,28]
private noncomputable def box959 : List (Fin 30) := [3,6,11,15,19,21,25]
private noncomputable def box960 : List (Fin 30) := [2,7,11,15,19,21,26]
private noncomputable def box961 : List (Fin 30) := [4,7,10,15,17,21,25]
private noncomputable def box962 : List (Fin 30) := [3,6,10,12,17,20,29]
private noncomputable def box963 : List (Fin 30) := [3,6,8,12,17,23,28]
private noncomputable def box964 : List (Fin 30) := [1,7,10,14,16,25,29]
private noncomputable def box965 : List (Fin 30) := [4,8,10,14,16,21,26]
private noncomputable def box966 : List (Fin 30) := [5,7,10,12,17,21,26]
private noncomputable def box967 : List (Fin 30) := [3,7,10,14,16,19,29]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(36270,box670),(31230,box799),(12570,box942),(19530,box943),(5730,box944),(1680,box945),(8010,box946),(660,box947),(65160,box941),(16290,box948),(33930,box707),(21840,box949),(8760,box950),(14400,box951),(19050,box952),(1830,box953),(1440,box954),(10650,box955),(32640,box956),(8700,box957),(17340,box958),(6270,box959),(23550,box960),(17400,box961),(450,box962),(1860,box963),(4410,box964),(7680,box965),(2730,box966),(2640,box967)] [] 101430
private theorem checked161 : leaf161.checkCount tally 6 475020 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box968 : List (Fin 30) := [1,6,10,13,21,25,27]
private noncomputable def box969 : List (Fin 30) := [2,4,5,16,21,25,28]
private noncomputable def box970 : List (Fin 30) := [1,4,5,15,20,28,29]
private noncomputable def box971 : List (Fin 30) := [2,6,7,15,19,23,26]
private noncomputable def box972 : List (Fin 30) := [1,7,10,15,20,24,26]
private noncomputable def box973 : List (Fin 30) := [1,7,10,16,19,23,26]
private noncomputable def box974 : List (Fin 30) := [3,11,12,15,18,19,22]
private noncomputable def box975 : List (Fin 30) := [0,7,8,16,21,26,29]
private noncomputable def box976 : List (Fin 30) := [0,7,9,13,19,28,29]
private noncomputable def box977 : List (Fin 30) := [0,6,14,15,20,25,29]
private noncomputable def box978 : List (Fin 30) := [2,4,13,16,17,23,26]
private noncomputable def box979 : List (Fin 30) := [5,8,9,12,16,17,27]
private noncomputable def box980 : List (Fin 30) := [4,5,10,14,18,22,24]
private noncomputable def box981 : List (Fin 30) := [2,5,9,11,14,24,29]
private noncomputable def box982 : List (Fin 30) := [2,9,11,14,17,22,24]
private noncomputable def box983 : List (Fin 30) := [2,9,10,13,19,22,24]
private noncomputable def box984 : List (Fin 30) := [3,6,8,13,17,19,28]
private noncomputable def box985 : List (Fin 30) := [0,3,8,18,22,27,29]
private noncomputable def box986 : List (Fin 30) := [3,6,8,14,17,20,27]
private noncomputable def box987 : List (Fin 30) := [3,4,8,13,17,22,28]
private noncomputable def leaf162 : SignCertificate.Tree 30 := .leaf [(4920,box968),(6030,box969),(1170,box970),(3600,box971),(5640,box972),(4440,box973),(4170,box974),(1590,box975),(5880,box976),(1590,box977),(900,box978),(3210,box979),(4890,box980),(1590,box981),(3540,box982),(510,box983),(3630,box799),(780,box984),(3480,box985),(4560,box986),(3180,box987)] [] 16170
private theorem checked162 : leaf162.checkCount tally 6 475020 mask160 pos160 neg143 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 29 6 pos160 neg143 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf162 thresholdOK eq160 checked162
private theorem ok160 : SignCertificate.Excludes 29 6 pos158 neg143 := SignCertificate.splitExcludes box941 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 29 6 pos156 neg143 := SignCertificate.splitExcludes box917 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 29 6 pos154 neg143 := SignCertificate.splitExcludes box895 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 29 6 pos152 neg143 := SignCertificate.splitExcludes box876 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 29 6 pos150 neg143 := SignCertificate.splitExcludes box858 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 29 6 pos148 neg143 := SignCertificate.splitExcludes box847 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 29 6 pos146 neg143 := SignCertificate.splitExcludes box832 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 29 6 pos144 neg143 := SignCertificate.splitExcludes box820 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 29 6 pos141 neg143 := SignCertificate.splitExcludes box800 (by decide) ok146 ok145
private noncomputable def box988 : List (Fin 30) := [3,6,10,14,16,19,21]
private noncomputable def pos163 := box988 :: pos143
private noncomputable def neg163 := box988 :: neg126
private noncomputable def mask163 := fullMask 1 box988 ||| mask143
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box988 ||| a) eq143
private noncomputable def box989 : List (Fin 30) := [1,7,9,13,20,26,29]
private noncomputable def box990 : List (Fin 30) := [1,5,9,16,21,25,29]
private noncomputable def box991 : List (Fin 30) := [1,5,11,13,23,25,29]
private noncomputable def box992 : List (Fin 30) := [1,4,11,15,23,25,29]
private noncomputable def box993 : List (Fin 30) := [2,8,11,12,21,24,27]
private noncomputable def box994 : List (Fin 30) := [2,8,12,15,18,24,26]
private noncomputable def box995 : List (Fin 30) := [2,5,9,12,18,26,29]
private noncomputable def box996 : List (Fin 30) := [2,4,11,13,18,26,29]
private noncomputable def box997 : List (Fin 30) := [1,4,12,15,20,26,29]
private noncomputable def box998 : List (Fin 30) := [1,7,12,15,22,26,27]
private noncomputable def box999 : List (Fin 30) := [1,7,11,17,21,25,27]
private noncomputable def box1000 : List (Fin 30) := [2,6,11,13,20,25,27]
private noncomputable def leaf164 : SignCertificate.Tree 30 := .leaf [(120,box989),(180,box670),(540,box988),(30,box990),(240,box707),(120,box991),(60,box992),(30,box993),(180,box994),(30,box995),(30,box996),(30,box997),(30,box998),(30,box999),(150,box1000)] [] 420
private theorem checked164 : leaf164.checkCount tally 6 475020 mask143 pos143 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 29 6 pos143 neg163 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf164 thresholdOK eq143 checked164
private noncomputable def box1001 : List (Fin 30) := [1,6,9,12,15,18,29]
private noncomputable def pos165 := box1001 :: pos163
private noncomputable def neg165 := box1001 :: neg126
private noncomputable def mask165 := fullMask 1 box1001 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1001 ||| a) eq163
private noncomputable def box1002 : List (Fin 30) := [4,7,11,14,19,22,25]
private noncomputable def box1003 : List (Fin 30) := [4,7,10,13,17,21,27]
private noncomputable def box1004 : List (Fin 30) := [4,8,13,14,16,21,26]
private noncomputable def box1005 : List (Fin 30) := [3,5,11,14,20,22,27]
private noncomputable def box1006 : List (Fin 30) := [3,7,10,13,20,23,26]
private noncomputable def box1007 : List (Fin 30) := [2,7,11,14,20,25,26]
private noncomputable def box1008 : List (Fin 30) := [2,7,10,16,21,23,26]
private noncomputable def box1009 : List (Fin 30) := [4,7,11,15,19,21,25]
private noncomputable def box1010 : List (Fin 30) := [2,4,12,16,20,25,27]
private noncomputable def box1011 : List (Fin 30) := [2,5,13,16,21,22,27]
private noncomputable def box1012 : List (Fin 30) := [3,8,11,14,21,22,25]
private noncomputable def box1013 : List (Fin 30) := [3,7,12,13,20,22,26]
private noncomputable def box1014 : List (Fin 30) := [2,5,11,17,21,25,26]
private noncomputable def box1015 : List (Fin 30) := [2,8,11,14,20,24,26]
private noncomputable def box1016 : List (Fin 30) := [4,7,10,14,19,21,26]
private noncomputable def box1017 : List (Fin 30) := [3,8,13,15,17,21,26]
private noncomputable def leaf166 : SignCertificate.Tree 30 := .leaf [(180,box670),(120,box1002),(420,box1001),(300,box707),(30,box1003),(30,box1004),(60,box1005),(30,box1006),(30,box1007),(90,box1008),(90,box1009),(120,box1010),(30,box1011),(30,box1012),(60,box1013),(30,box1014),(120,box1015),(30,box1016),(60,box1017)] [(60,box622)] 420
private theorem checked166 : leaf166.checkCount tally 6 475020 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 29 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box1018 : List (Fin 30) := [2,4,7,12,15,19,29]
private noncomputable def pos167 := box1018 :: pos165
private noncomputable def neg167 := box1018 :: neg126
private noncomputable def mask167 := fullMask 1 box1018 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1018 ||| a) eq165
private noncomputable def box1019 : List (Fin 30) := [6,8,10,13,17,20,26]
private noncomputable def box1020 : List (Fin 30) := [3,6,11,17,20,22,25]
private noncomputable def box1021 : List (Fin 30) := [3,5,11,16,20,22,26]
private noncomputable def box1022 : List (Fin 30) := [3,6,10,13,21,23,26]
private noncomputable def box1023 : List (Fin 30) := [1,10,14,16,21,23,26]
private noncomputable def box1024 : List (Fin 30) := [1,9,11,14,22,25,27]
private noncomputable def box1025 : List (Fin 30) := [6,8,11,14,16,21,25]
private noncomputable def box1026 : List (Fin 30) := [5,9,11,13,17,21,25]
private noncomputable def box1027 : List (Fin 30) := [1,8,11,17,20,24,27]
private noncomputable def box1028 : List (Fin 30) := [1,9,11,15,20,25,27]
private noncomputable def box1029 : List (Fin 30) := [5,8,10,15,18,20,25]
private noncomputable def box1030 : List (Fin 30) := [3,6,10,14,18,24,26]
private noncomputable def box1031 : List (Fin 30) := [5,8,12,13,16,22,25]
private noncomputable def box1032 : List (Fin 30) := [3,8,13,14,20,21,25]
private noncomputable def box1033 : List (Fin 30) := [1,9,13,18,20,22,27]
private noncomputable def box1034 : List (Fin 30) := [5,9,10,13,20,22,24]
private noncomputable def box1035 : List (Fin 30) := [1,6,12,18,20,25,27]
private noncomputable def box1036 : List (Fin 30) := [1,8,13,17,21,24,26]
private noncomputable def box1037 : List (Fin 30) := [1,10,13,17,20,22,27]
private noncomputable def leaf168 : SignCertificate.Tree 30 := .leaf [(4650,box670),(11130,box1018),(5160,box707),(900,box1019),(1320,box882),(780,box1020),(1680,box1021),(1470,box1022),(3180,box1023),(1440,box1024),(2640,box1025),(2250,box1026),(30,box1027),(1320,box653),(990,box1028),(570,box1029),(2430,box1030),(750,box1031),(120,box1032),(570,box1033),(720,box1034),(1590,box1035),(1470,box1036),(540,box1037)] [] 11130
private theorem checked168 : leaf168.checkCount tally 6 475020 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 29 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1038 : List (Fin 30) := [1,4,12,13,19,22,26]
private noncomputable def pos169 := box1038 :: pos167
private noncomputable def neg169 := box1038 :: neg126
private noncomputable def mask169 := fullMask 1 box1038 ||| mask167
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1038 ||| a) eq167
private noncomputable def box1039 : List (Fin 30) := [3,7,11,16,20,23,24]
private noncomputable def box1040 : List (Fin 30) := [1,6,8,12,24,26,29]
private noncomputable def box1041 : List (Fin 30) := [2,7,10,14,16,23,29]
private noncomputable def box1042 : List (Fin 30) := [5,9,11,15,16,20,25]
private noncomputable def box1043 : List (Fin 30) := [4,8,9,16,19,21,25]
private noncomputable def box1044 : List (Fin 30) := [6,7,10,15,16,18,29]
private noncomputable def box1045 : List (Fin 30) := [3,7,9,13,19,20,29]
private noncomputable def box1046 : List (Fin 30) := [2,6,9,14,20,24,27]
private noncomputable def box1047 : List (Fin 30) := [2,6,7,13,20,24,29]
private noncomputable def box1048 : List (Fin 30) := [2,6,10,15,18,21,29]
private noncomputable def box1049 : List (Fin 30) := [3,5,8,14,17,23,29]
private noncomputable def box1050 : List (Fin 30) := [3,7,8,11,16,25,29]
private noncomputable def box1051 : List (Fin 30) := [3,7,11,14,17,21,27]
private noncomputable def box1052 : List (Fin 30) := [2,7,8,15,20,24,27]
private noncomputable def box1053 : List (Fin 30) := [2,7,8,14,20,25,27]
private noncomputable def box1054 : List (Fin 30) := [7,8,10,14,16,21,25]
private noncomputable def leaf170 : SignCertificate.Tree 30 := .leaf [(120,box1039),(30,box1040),(4260,box670),(11100,box1038),(570,box1041),(5940,box1042),(30,box1043),(90,box1044),(360,box1045),(810,box1046),(990,box1047),(6210,box1048),(1320,box1049),(6870,box707),(1560,box1050),(3510,box1051),(330,box1052),(2220,box1053),(1380,box1054)] [] 11130
private theorem checked170 : leaf170.checkCount tally 6 475020 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 29 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1055 : List (Fin 30) := [2,7,11,13,16,20,26]
private noncomputable def pos171 := box1055 :: pos169
private noncomputable def neg171 := box1055 :: neg126
private noncomputable def mask171 : Nat := unionDigits% 30 1 1 mask137 [2,7,10,13,15,19,23] [1,3,9,14,17,23,25] [0,10,12,18,21,22,25] [3,6,10,14,16,19,21] [1,6,9,12,15,18,29] [2,4,7,12,15,19,29] [1,4,12,13,19,22,26] [2,7,11,13,16,20,26]
private theorem cached171 : fullMask 1 box1055 ||| mask169 = mask171 := by decide +kernel
private theorem eq171 : fullUnion 1 pos171 = mask171 := (congrArg (fun a => fullMask 1 box1055 ||| a) eq169).trans cached171
private noncomputable def box1056 : List (Fin 30) := [3,6,10,16,19,23,25]
private noncomputable def box1057 : List (Fin 30) := [3,9,11,14,18,21,25]
private noncomputable def box1058 : List (Fin 30) := [1,7,11,14,19,23,29]
private noncomputable def box1059 : List (Fin 30) := [1,4,9,14,24,25,29]
private noncomputable def box1060 : List (Fin 30) := [1,5,11,15,19,24,29]
private noncomputable def box1061 : List (Fin 30) := [1,6,11,15,19,23,29]
private noncomputable def box1062 : List (Fin 30) := [1,4,12,15,21,24,29]
private noncomputable def box1063 : List (Fin 30) := [4,6,10,15,18,22,25]
private noncomputable def box1064 : List (Fin 30) := [3,5,10,14,19,22,27]
private noncomputable def box1065 : List (Fin 30) := [1,5,9,14,21,25,29]
private noncomputable def box1066 : List (Fin 30) := [4,8,11,12,17,23,25]
private noncomputable def box1067 : List (Fin 30) := [4,6,10,12,19,21,27]
private noncomputable def box1068 : List (Fin 30) := [4,6,8,12,17,24,27]
private noncomputable def box1069 : List (Fin 30) := [3,8,10,13,17,21,27]
private noncomputable def box1070 : List (Fin 30) := [1,4,9,17,21,24,29]
private noncomputable def box1071 : List (Fin 30) := [4,9,13,14,18,19,25]
private noncomputable def box1072 : List (Fin 30) := [4,8,12,14,17,19,26]
private noncomputable def box1073 : List (Fin 30) := [4,8,10,14,18,22,24]
private noncomputable def leaf172 : SignCertificate.Tree 30 := .leaf [(3420,box670),(330,box1056),(960,box1057),(6510,box1055),(3510,box707),(420,box1058),(240,box1059),(810,box1060),(2040,box1061),(810,box1062),(2850,box1063),(180,box1064),(2010,box1065),(90,box1066),(930,box1067),(360,box1068),(1620,box1069),(180,box1070),(30,box1071),(420,box1072),(600,box1073)] [(420,box622)] 6510
private theorem checked172 : leaf172.checkCount tally 6 475020 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 29 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1074 : List (Fin 30) := [6,10,11,13,15,17,21]
private noncomputable def pos173 := box1074 :: pos171
private noncomputable def neg173 := box1074 :: neg126
private noncomputable def mask173 := fullMask 1 box1074 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1074 ||| a) eq171
private noncomputable def box1075 : List (Fin 30) := [4,8,11,14,17,20,25]
private noncomputable def box1076 : List (Fin 30) := [4,8,12,14,15,21,26]
private noncomputable def box1077 : List (Fin 30) := [1,4,10,14,20,25,29]
private noncomputable def box1078 : List (Fin 30) := [1,4,9,16,19,25,29]
private noncomputable def box1079 : List (Fin 30) := [2,4,7,12,19,26,29]
private noncomputable def box1080 : List (Fin 30) := [2,4,9,16,20,24,27]
private noncomputable def box1081 : List (Fin 30) := [2,4,7,14,20,24,29]
private noncomputable def box1082 : List (Fin 30) := [2,8,9,16,19,23,26]
private noncomputable def box1083 : List (Fin 30) := [3,7,9,12,20,23,26]
private noncomputable def box1084 : List (Fin 30) := [3,7,8,13,20,23,26]
private noncomputable def box1085 : List (Fin 30) := [2,5,10,16,20,24,26]
private noncomputable def box1086 : List (Fin 30) := [2,5,12,14,19,23,27]
private noncomputable def box1087 : List (Fin 30) := [2,5,12,15,19,24,26]
private noncomputable def box1088 : List (Fin 30) := [1,7,13,16,20,25,26]
private noncomputable def box1089 : List (Fin 30) := [2,7,12,16,20,22,25]
private noncomputable def box1090 : List (Fin 30) := [1,7,14,17,20,23,26]
private noncomputable def box1091 : List (Fin 30) := [3,7,9,14,18,22,26]
private noncomputable def box1092 : List (Fin 30) := [1,5,8,14,21,24,29]
private noncomputable def box1093 : List (Fin 30) := [5,6,8,12,18,23,26]
private noncomputable def box1094 : List (Fin 30) := [1,6,12,16,20,24,27]
private noncomputable def box1095 : List (Fin 30) := [2,6,11,14,21,23,26]
private noncomputable def box1096 : List (Fin 30) := [4,7,10,14,16,23,25]
private noncomputable def leaf174 : SignCertificate.Tree 30 := .leaf [(450,box1075),(480,box1076),(26070,box670),(14880,box707),(31710,box1074),(8850,box1077),(16620,box1078),(6840,box1079),(1140,box1080),(2490,box1081),(90,box1082),(1710,box1083),(6660,box1084),(1950,box1085),(8160,box1086),(8760,box1087),(2580,box1088),(8370,box1089),(1170,box1090),(6510,box1091),(6150,box1092),(540,box381),(1050,box1093),(5580,box1094),(2610,box1095),(4080,box1096)] [] 40950
private theorem checked174 : leaf174.checkCount tally 6 475020 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 29 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1097 : List (Fin 30) := [1,9,12,14,20,24,26]
private noncomputable def box1098 : List (Fin 30) := [1,9,11,16,18,25,26]
private noncomputable def box1099 : List (Fin 30) := [5,6,11,13,17,21,25]
private noncomputable def box1100 : List (Fin 30) := [4,6,9,12,16,23,26]
private noncomputable def box1101 : List (Fin 30) := [4,6,10,13,17,21,26]
private noncomputable def box1102 : List (Fin 30) := [5,8,11,13,16,21,24]
private noncomputable def box1103 : List (Fin 30) := [6,8,12,13,16,20,24]
private noncomputable def box1104 : List (Fin 30) := [2,5,10,13,19,23,27]
private noncomputable def box1105 : List (Fin 30) := [2,5,10,16,20,21,27]
private noncomputable def box1106 : List (Fin 30) := [2,6,12,15,20,22,25]
private noncomputable def box1107 : List (Fin 30) := [2,7,14,15,19,21,25]
private noncomputable def box1108 : List (Fin 30) := [1,7,9,14,20,22,29]
private noncomputable def box1109 : List (Fin 30) := [2,7,10,14,17,20,29]
private noncomputable def box1110 : List (Fin 30) := [1,7,11,14,16,23,29]
private noncomputable def box1111 : List (Fin 30) := [1,7,9,12,20,23,29]
private noncomputable def box1112 : List (Fin 30) := [4,7,10,15,17,20,25]
private noncomputable def box1113 : List (Fin 30) := [4,7,12,15,16,20,25]
private noncomputable def box1114 : List (Fin 30) := [3,9,10,15,18,19,26]
private noncomputable def box1115 : List (Fin 30) := [1,4,10,14,19,24,29]
private noncomputable def box1116 : List (Fin 30) := [2,6,9,12,18,24,27]
private noncomputable def box1117 : List (Fin 30) := [2,9,12,15,17,21,26]
private noncomputable def box1118 : List (Fin 30) := [3,5,9,12,18,24,26]
private noncomputable def box1119 : List (Fin 30) := [1,5,7,12,20,26,29]
private noncomputable def box1120 : List (Fin 30) := [2,3,9,12,19,25,29]
private noncomputable def leaf175 : SignCertificate.Tree 30 := .leaf [(240,box1097),(420,box1098),(3990,box670),(720,box1099),(660,box1100),(1860,box1101),(900,box1102),(780,box1103),(1170,box1104),(390,box1105),(1530,box1106),(1230,box1107),(150,box1108),(120,box1109),(1680,box707),(2010,box1110),(150,box1111),(720,box1112),(510,box1113),(1110,box1114),(1920,box1115),(120,box1116),(570,box1117),(30,box1118),(780,box1119),(540,box1120)] [] 5670
private theorem checked175 : leaf175.checkCount tally 6 475020 mask173 pos173 neg126 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 29 6 pos173 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf175 thresholdOK eq173 checked175
private theorem ok173 : SignCertificate.Excludes 29 6 pos171 neg126 := SignCertificate.splitExcludes box1074 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 29 6 pos169 neg126 := SignCertificate.splitExcludes box1055 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 29 6 pos167 neg126 := SignCertificate.splitExcludes box1038 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 29 6 pos165 neg126 := SignCertificate.splitExcludes box1018 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 29 6 pos163 neg126 := SignCertificate.splitExcludes box1001 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 29 6 pos143 neg126 := SignCertificate.splitExcludes box988 (by decide) ok165 ok164
private theorem ok143 : SignCertificate.Excludes 29 6 pos141 neg126 := SignCertificate.splitExcludes box799 (by decide) ok163 ok144
private theorem ok141 : SignCertificate.Excludes 29 6 pos139 neg126 := SignCertificate.splitExcludes box787 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 29 6 pos137 neg126 := SignCertificate.splitExcludes box781 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 29 6 pos135 neg126 := SignCertificate.splitExcludes box768 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 29 6 pos133 neg126 := SignCertificate.splitExcludes box757 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 29 6 pos131 neg126 := SignCertificate.splitExcludes box743 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 29 6 pos129 neg126 := SignCertificate.splitExcludes box734 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 29 6 pos127 neg126 := SignCertificate.splitExcludes box719 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.splitExcludes box708 (by decide) ok129 ok128
private noncomputable def box1121 : List (Fin 30) := [1,5,8,10,13,19,29]
private noncomputable def pos176 := box1121 :: pos126
private noncomputable def neg176 := box1121 :: neg115
private noncomputable def mask176 := fullMask 1 box1121 ||| mask126
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1121 ||| a) eq126
private noncomputable def box1122 : List (Fin 30) := [4,6,12,15,17,23,26]
private noncomputable def box1123 : List (Fin 30) := [2,6,12,17,21,24,26]
private noncomputable def box1124 : List (Fin 30) := [2,6,13,15,17,24,28]
private noncomputable def box1125 : List (Fin 30) := [4,7,11,16,20,21,25]
private noncomputable def box1126 : List (Fin 30) := [4,6,11,15,19,24,25]
private noncomputable def box1127 : List (Fin 30) := [4,7,13,15,19,21,25]
private noncomputable def box1128 : List (Fin 30) := [2,7,12,16,21,23,26]
private noncomputable def box1129 : List (Fin 30) := [3,6,14,16,20,23,25]
private noncomputable def box1130 : List (Fin 30) := [2,7,11,16,21,24,26]
private noncomputable def box1131 : List (Fin 30) := [2,7,12,14,17,24,28]
private noncomputable def leaf177 : SignCertificate.Tree 30 := .leaf [(150,box670),(210,box1121),(60,box1122),(30,box1123),(30,box1124),(30,box1125),(30,box1126),(30,box1127),(60,box653),(90,box1128),(60,box1129),(30,box1130),(60,box802),(30,box1131)] [] 210
private theorem checked177 : leaf177.checkCount tally 6 475020 mask126 pos126 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 29 6 pos126 neg176 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf177 thresholdOK eq126 checked177
private noncomputable def box1132 : List (Fin 30) := [1,4,9,12,19,21,26]
private noncomputable def pos178 := box1132 :: pos176
private noncomputable def neg178 := box1132 :: neg115
private noncomputable def mask178 := fullMask 1 box1132 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1132 ||| a) eq176
private noncomputable def box1133 : List (Fin 30) := [5,6,13,16,17,24,25]
private noncomputable def box1134 : List (Fin 30) := [5,6,8,17,19,20,29]
private noncomputable def box1135 : List (Fin 30) := [6,10,11,16,18,20,24]
private noncomputable def box1136 : List (Fin 30) := [5,7,11,14,17,23,25]
private noncomputable def box1137 : List (Fin 30) := [5,8,11,13,17,23,25]
private noncomputable def box1138 : List (Fin 30) := [3,7,11,15,20,23,25]
private noncomputable def box1139 : List (Fin 30) := [2,7,11,15,16,23,29]
private noncomputable def box1140 : List (Fin 30) := [3,8,11,14,16,20,29]
private noncomputable def box1141 : List (Fin 30) := [2,6,12,15,16,24,29]
private noncomputable def box1142 : List (Fin 30) := [6,7,10,14,17,24,25]
private noncomputable def box1143 : List (Fin 30) := [2,6,10,13,17,25,29]
private noncomputable def box1144 : List (Fin 30) := [3,6,10,12,16,24,29]
private noncomputable def leaf179 : SignCertificate.Tree 30 := .leaf [(600,box670),(1110,box1132),(60,box1133),(30,box1134),(30,box1135),(240,box653),(450,box1136),(30,box1137),(30,box1138),(120,box1139),(180,box1140),(420,box1141),(240,box1142),(30,box1143),(30,box1144)] [] 840
private theorem checked179 : leaf179.checkCount tally 6 475020 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 29 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1145 : List (Fin 30) := [2,7,9,12,15,19,23]
private noncomputable def pos180 := box1145 :: pos178
private noncomputable def neg180 := box1145 :: neg115
private noncomputable def mask180 := fullMask 1 box1145 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1145 ||| a) eq178
private noncomputable def box1146 : List (Fin 30) := [1,5,11,19,20,25,29]
private noncomputable def box1147 : List (Fin 30) := [5,6,11,13,17,24,26]
private noncomputable def box1148 : List (Fin 30) := [1,6,13,17,19,24,29]
private noncomputable def box1149 : List (Fin 30) := [3,6,14,17,19,21,26]
private noncomputable def box1150 : List (Fin 30) := [1,4,13,17,22,25,29]
private noncomputable def box1151 : List (Fin 30) := [1,5,11,16,20,26,29]
private noncomputable def box1152 : List (Fin 30) := [4,6,13,14,19,23,25]
private noncomputable def leaf181 : SignCertificate.Tree 30 := .leaf [(210,box670),(30,box1146),(330,box1145),(90,box1147),(60,box1148),(30,box1149),(30,box1150),(90,box1151),(30,box1152)] [] 210
private theorem checked181 : leaf181.checkCount tally 6 475020 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 29 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1153 : List (Fin 30) := [0,5,11,17,18,24,29]
private noncomputable def pos182 := box1153 :: pos180
private noncomputable def neg182 := box1153 :: neg115
private noncomputable def mask182 := fullMask 1 box1153 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1153 ||| a) eq180
private noncomputable def box1154 : List (Fin 30) := [4,5,7,12,16,17,23]
private noncomputable def pos183 := box1154 :: pos180
private noncomputable def neg183 := box1154 :: neg182
private noncomputable def mask183 := fullMask 1 box1154 ||| mask180
private theorem eq183 : fullUnion 1 pos183 = mask183 := congrArg (fun a => fullMask 1 box1154 ||| a) eq180
private noncomputable def box1155 : List (Fin 30) := [3,10,11,14,18,21,26]
private noncomputable def box1156 : List (Fin 30) := [2,10,12,15,20,22,26]
private noncomputable def box1157 : List (Fin 30) := [2,9,12,14,19,21,28]
private noncomputable def box1158 : List (Fin 30) := [1,9,11,14,21,25,28]
private noncomputable def box1159 : List (Fin 30) := [1,3,16,20,21,26,29]
private noncomputable def box1160 : List (Fin 30) := [1,6,11,15,19,26,29]
private noncomputable def box1161 : List (Fin 30) := [1,5,12,15,20,26,29]
private noncomputable def box1162 : List (Fin 30) := [1,11,12,19,21,25,26]
private noncomputable def box1163 : List (Fin 30) := [1,11,13,15,20,25,27]
private noncomputable def box1164 : List (Fin 30) := [3,10,11,15,20,21,25]
private noncomputable def box1165 : List (Fin 30) := [2,10,14,15,19,24,25]
private noncomputable def box1166 : List (Fin 30) := [2,9,11,14,20,24,26]
private noncomputable def box1167 : List (Fin 30) := [2,6,10,14,21,25,27]
private noncomputable def box1168 : List (Fin 30) := [1,6,9,15,21,26,29]
private noncomputable def box1169 : List (Fin 30) := [1,7,10,14,21,25,29]
private noncomputable def box1170 : List (Fin 30) := [1,9,12,13,20,24,29]
private noncomputable def box1171 : List (Fin 30) := [1,9,10,13,21,25,29]
private noncomputable def leaf184 : SignCertificate.Tree 30 := .leaf [(1830,box670),(2640,box1154),(30,box1155),(480,box1156),(180,box1157),(300,box1158),(150,box1159),(240,box1160),(240,box1161),(30,box1162),(150,box1163),(300,box1164),(540,box1165),(780,box1166),(330,box1167),(480,box1153),(360,box1168),(150,box1169),(210,box1170),(480,box1171)] [] 2310
private theorem checked184 : leaf184.checkCount tally 6 475020 mask180 pos180 neg183 := by decide +kernel
private theorem ok184 : SignCertificate.Excludes 29 6 pos180 neg183 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf184 thresholdOK eq180 checked184
private noncomputable def box1172 : List (Fin 30) := [1,3,5,14,16,24,28]
private noncomputable def pos185 := box1172 :: pos183
private noncomputable def neg185 := box1172 :: neg182
private noncomputable def mask185 : Nat := unionDigits% 30 1 1 mask120 [4,7,9,11,14,15,20] [2,5,8,12,15,21,25] [0,5,9,17,23,24,28] [1,5,8,10,13,19,29] [1,4,9,12,19,21,26] [2,7,9,12,15,19,23] [4,5,7,12,16,17,23] [1,3,5,14,16,24,28]
private theorem cached185 : fullMask 1 box1172 ||| mask183 = mask185 := by decide +kernel
private theorem eq185 : fullUnion 1 pos185 = mask185 := (congrArg (fun a => fullMask 1 box1172 ||| a) eq183).trans cached185
private noncomputable def box1173 : List (Fin 30) := [2,9,11,15,19,23,26]
private noncomputable def box1174 : List (Fin 30) := [2,8,11,15,20,23,26]
private noncomputable def box1175 : List (Fin 30) := [4,7,10,12,17,23,27]
private noncomputable def box1176 : List (Fin 30) := [2,9,10,13,20,21,29]
private noncomputable def box1177 : List (Fin 30) := [2,7,10,13,19,22,29]
private noncomputable def box1178 : List (Fin 30) := [6,8,9,13,17,21,27]
private noncomputable def box1179 : List (Fin 30) := [7,8,9,13,19,20,27]
private noncomputable def box1180 : List (Fin 30) := [2,7,12,15,19,22,27]
private noncomputable def box1181 : List (Fin 30) := [6,9,11,15,19,22,23]
private noncomputable def box1182 : List (Fin 30) := [4,8,9,13,21,22,26]
private noncomputable def box1183 : List (Fin 30) := [6,8,10,12,20,21,26]
private noncomputable def box1184 : List (Fin 30) := [2,7,9,16,21,23,27]
private noncomputable def box1185 : List (Fin 30) := [4,8,9,15,19,23,25]
private noncomputable def box1186 : List (Fin 30) := [2,8,9,16,20,23,27]
private noncomputable def box1187 : List (Fin 30) := [4,8,10,13,19,23,25]
private noncomputable def box1188 : List (Fin 30) := [4,9,10,13,20,22,25]
private noncomputable def leaf186 : SignCertificate.Tree 30 := .leaf [(3780,box1172),(900,box653),(90,box1173),(870,box1174),(750,box1175),(540,box1176),(360,box1177),(2880,box1153),(30,box1178),(180,box1179),(1380,box1180),(180,box1181),(1410,box1182),(720,box542),(690,box1183),(390,box1184),(360,box1185),(150,box1186),(90,box1187),(450,box1188)] [] 3780
private theorem checked186 : leaf186.checkCount tally 6 475020 mask183 pos183 neg185 := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 29 6 pos183 neg185 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf186 thresholdOK eq183 checked186
private noncomputable def box1189 : List (Fin 30) := [1,4,7,13,19,22,28]
private noncomputable def pos187 := box1189 :: pos185
private noncomputable def neg187 := box1189 :: neg182
private noncomputable def mask187 := fullMask 1 box1189 ||| mask185
private theorem eq187 : fullUnion 1 pos187 = mask187 := congrArg (fun a => fullMask 1 box1189 ||| a) eq185
private noncomputable def box1190 : List (Fin 30) := [8,9,10,15,16,21,25]
private noncomputable def box1191 : List (Fin 30) := [3,9,12,14,16,23,26]
private noncomputable def box1192 : List (Fin 30) := [2,7,9,14,20,25,27]
private noncomputable def box1193 : List (Fin 30) := [3,6,9,12,20,25,27]
private noncomputable def box1194 : List (Fin 30) := [2,9,10,15,21,23,26]
private noncomputable def box1195 : List (Fin 30) := [2,6,10,15,21,23,27]
private noncomputable def box1196 : List (Fin 30) := [3,7,10,16,20,21,26]
private noncomputable def box1197 : List (Fin 30) := [3,6,10,15,16,25,27]
private noncomputable def box1198 : List (Fin 30) := [3,8,12,15,16,21,27]
private noncomputable def box1199 : List (Fin 30) := [6,9,11,14,16,21,25]
private noncomputable def box1200 : List (Fin 30) := [2,8,12,14,20,23,26]
private noncomputable def box1201 : List (Fin 30) := [3,6,9,14,20,25,26]
private noncomputable def leaf188 : SignCertificate.Tree 30 := .leaf [(30,box1190),(210,box1189),(210,box1153),(30,box1191),(30,box1192),(30,box1193),(30,box1194),(60,box1195),(30,box1196),(60,box1197),(30,box1198),(30,box1199),(90,box1200),(30,box1201)] [] 210
private theorem checked188 : leaf188.checkCount tally 6 475020 mask185 pos185 neg187 := by decide +kernel
private theorem ok188 : SignCertificate.Excludes 29 6 pos185 neg187 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf188 thresholdOK eq185 checked188
private noncomputable def box1202 : List (Fin 30) := [2,6,10,13,16,20,25]
private noncomputable def pos189 := box1202 :: pos187
private noncomputable def neg189 := box1202 :: neg182
private noncomputable def mask189 := fullMask 1 box1202 ||| mask187
private theorem eq189 : fullUnion 1 pos189 = mask189 := congrArg (fun a => fullMask 1 box1202 ||| a) eq187
private noncomputable def box1203 : List (Fin 30) := [4,9,12,16,18,22,23]
private noncomputable def box1204 : List (Fin 30) := [1,7,11,15,17,27,29]
private noncomputable def box1205 : List (Fin 30) := [5,7,9,12,19,23,26]
private noncomputable def box1206 : List (Fin 30) := [1,5,9,15,23,26,29]
private noncomputable def box1207 : List (Fin 30) := [4,7,12,15,18,22,24]
private noncomputable def box1208 : List (Fin 30) := [1,12,14,15,19,24,27]
private noncomputable def box1209 : List (Fin 30) := [1,8,13,15,21,23,28]
private noncomputable def box1210 : List (Fin 30) := [1,8,13,17,21,23,27]
private noncomputable def box1211 : List (Fin 30) := [4,9,12,15,17,21,24]
private noncomputable def box1212 : List (Fin 30) := [4,7,9,13,19,21,27]
private noncomputable def box1213 : List (Fin 30) := [4,7,9,12,20,23,26]
private noncomputable def box1214 : List (Fin 30) := [1,9,11,15,21,26,27]
private noncomputable def leaf190 : SignCertificate.Tree 30 := .leaf [(60,box1203),(90,box1204),(1890,box670),(3900,box1202),(90,box1205),(840,box1206),(240,box1207),(630,box1208),(1590,box1153),(630,box1209),(30,box1210),(60,box1211),(540,box1212),(870,box1213),(30,box1214)] [(690,box8)] 2520
private theorem checked190 : leaf190.checkCount tally 6 475020 mask187 pos187 neg189 := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 29 6 pos187 neg189 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf190 thresholdOK eq187 checked190
private noncomputable def box1215 : List (Fin 30) := [1,7,10,13,17,21,26]
private noncomputable def pos191 := box1215 :: pos189
private noncomputable def neg191 := box1215 :: neg182
private noncomputable def mask191 := fullMask 1 box1215 ||| mask189
private theorem eq191 : fullUnion 1 pos191 = mask191 := congrArg (fun a => fullMask 1 box1215 ||| a) eq189
private noncomputable def box1216 : List (Fin 30) := [2,5,12,14,21,24,27]
private noncomputable def box1217 : List (Fin 30) := [4,8,11,14,16,23,25]
private noncomputable def box1218 : List (Fin 30) := [2,5,9,16,19,24,28]
private noncomputable def box1219 : List (Fin 30) := [4,6,9,12,16,23,28]
private noncomputable def box1220 : List (Fin 30) := [4,6,9,15,16,20,29]
private noncomputable def box1221 : List (Fin 30) := [3,6,12,14,20,23,25]
private noncomputable def box1222 : List (Fin 30) := [2,8,12,15,20,24,25]
private noncomputable def box1223 : List (Fin 30) := [2,4,11,15,19,23,29]
private noncomputable def box1224 : List (Fin 30) := [2,5,9,15,19,25,28]
private noncomputable def leaf192 : SignCertificate.Tree 30 := .leaf [(60,box1216),(120,box670),(60,box1217),(240,box1215),(30,box1218),(30,box1219),(90,box1220),(90,box1153),(90,box1221),(30,box1222),(30,box1223),(30,box1224)] [] 210
private theorem checked192 : leaf192.checkCount tally 6 475020 mask189 pos189 neg191 := by decide +kernel
private theorem ok192 : SignCertificate.Excludes 29 6 pos189 neg191 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf192 thresholdOK eq189 checked192
private noncomputable def box1225 : List (Fin 30) := [4,6,9,13,15,20,23]
private noncomputable def pos193 := box1225 :: pos191
private noncomputable def neg193 := box1225 :: neg182
private noncomputable def mask193 := fullMask 1 box1225 ||| mask191
private theorem eq193 : fullUnion 1 pos193 = mask193 := congrArg (fun a => fullMask 1 box1225 ||| a) eq191
private noncomputable def box1226 : List (Fin 30) := [1,9,12,16,21,25,26]
private noncomputable def box1227 : List (Fin 30) := [2,7,10,14,19,24,27]
private noncomputable def box1228 : List (Fin 30) := [2,6,10,12,19,25,28]
private noncomputable def box1229 : List (Fin 30) := [2,8,10,14,16,25,28]
private noncomputable def box1230 : List (Fin 30) := [2,7,13,14,17,24,27]
private noncomputable def box1231 : List (Fin 30) := [1,7,12,15,17,25,29]
private noncomputable def box1232 : List (Fin 30) := [1,3,14,16,21,26,29]
private noncomputable def box1233 : List (Fin 30) := [1,7,14,17,21,25,26]
private noncomputable def box1234 : List (Fin 30) := [2,5,12,15,17,24,28]
private noncomputable def box1235 : List (Fin 30) := [1,7,12,16,21,25,27]
private noncomputable def box1236 : List (Fin 30) := [1,5,10,14,22,25,29]
private noncomputable def leaf194 : SignCertificate.Tree 30 := .leaf [(390,box670),(540,box1225),(210,box1226),(300,box1153),(120,box1007),(120,box1227),(30,box1228),(30,box1229),(30,box1230),(60,box1231),(30,box1232),(60,box1233),(90,box1234),(30,box1235),(30,box1236)] [(150,box8),(120,box707)] 420
private theorem checked194 : leaf194.checkCount tally 6 475020 mask191 pos191 neg193 := by decide +kernel
private theorem ok194 : SignCertificate.Excludes 29 6 pos191 neg193 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf194 thresholdOK eq191 checked194
private noncomputable def box1237 : List (Fin 30) := [3,7,9,10,16,19,26]
private noncomputable def pos195 := box1237 :: pos193
private noncomputable def neg195 := box1237 :: neg182
private noncomputable def mask195 := fullMask 1 box1237 ||| mask193
private theorem eq195 : fullUnion 1 pos195 = mask195 := congrArg (fun a => fullMask 1 box1237 ||| a) eq193
private noncomputable def box1238 : List (Fin 30) := [2,4,12,15,21,23,27]
private noncomputable def box1239 : List (Fin 30) := [2,4,12,14,20,23,28]
private noncomputable def box1240 : List (Fin 30) := [1,6,8,15,20,25,29]
private noncomputable def box1241 : List (Fin 30) := [1,6,14,17,22,24,26]
private noncomputable def box1242 : List (Fin 30) := [1,10,14,17,20,23,25]
private noncomputable def box1243 : List (Fin 30) := [1,8,14,17,22,24,25]
private noncomputable def box1244 : List (Fin 30) := [5,6,12,15,20,21,24]
private noncomputable def box1245 : List (Fin 30) := [1,6,13,17,21,23,27]
private noncomputable def box1246 : List (Fin 30) := [4,6,12,13,21,22,25]
private noncomputable def box1247 : List (Fin 30) := [2,6,13,18,20,22,25]
private noncomputable def box1248 : List (Fin 30) := [1,8,13,14,20,25,27]
private noncomputable def box1249 : List (Fin 30) := [1,11,12,14,21,22,28]
private noncomputable def box1250 : List (Fin 30) := [2,6,9,13,21,24,27]
private noncomputable def box1251 : List (Fin 30) := [2,5,8,15,22,24,27]
private noncomputable def box1252 : List (Fin 30) := [1,8,13,15,20,22,28]
private noncomputable def box1253 : List (Fin 30) := [1,7,12,15,20,23,28]
private noncomputable def box1254 : List (Fin 30) := [1,5,12,16,21,24,28]
private noncomputable def box1255 : List (Fin 30) := [1,6,12,15,22,23,28]
private noncomputable def box1256 : List (Fin 30) := [2,6,8,14,21,24,27]
private noncomputable def box1257 : List (Fin 30) := [2,6,14,15,21,23,25]
private noncomputable def leaf196 : SignCertificate.Tree 30 := .leaf [(810,box1238),(930,box1239),(330,box1240),(330,box670),(2700,box1237),(30,box1241),(150,box1242),(60,box1243),(2400,box1153),(120,box1244),(90,box1245),(690,box1246),(30,box1247),(600,box1248),(210,box1249),(30,box1250),(180,box1251),(540,box1252),(30,box1253),(30,box1254),(660,box1255),(690,box1256),(60,box1257)] [] 2730
private theorem checked196 : leaf196.checkCount tally 6 475020 mask193 pos193 neg195 := by decide +kernel
private theorem ok196 : SignCertificate.Excludes 29 6 pos193 neg195 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf196 thresholdOK eq193 checked196
private noncomputable def box1258 : List (Fin 30) := [1,2,9,14,19,24,29]
private noncomputable def pos197 := box1258 :: pos195
private noncomputable def neg197 := box1258 :: neg182
private noncomputable def mask197 := fullMask 1 box1258 ||| mask195
private theorem eq197 : fullUnion 1 pos197 = mask197 := congrArg (fun a => fullMask 1 box1258 ||| a) eq195
private noncomputable def box1259 : List (Fin 30) := [5,7,12,14,16,21,25]
private noncomputable def box1260 : List (Fin 30) := [4,9,11,12,17,21,26]
private noncomputable def box1261 : List (Fin 30) := [5,6,11,12,17,21,27]
private noncomputable def box1262 : List (Fin 30) := [6,7,11,13,17,20,26]
private noncomputable def box1263 : List (Fin 30) := [2,6,11,13,20,25,26]
private noncomputable def box1264 : List (Fin 30) := [5,6,10,13,17,23,26]
private noncomputable def box1265 : List (Fin 30) := [5,8,11,13,16,20,26]
private noncomputable def box1266 : List (Fin 30) := [1,10,12,15,20,23,26]
private noncomputable def box1267 : List (Fin 30) := [4,5,12,16,20,21,25]
private noncomputable def box1268 : List (Fin 30) := [4,7,10,13,16,20,28]
private noncomputable def box1269 : List (Fin 30) := [4,7,10,13,18,23,25]
private noncomputable def box1270 : List (Fin 30) := [4,6,12,13,18,23,25]
private noncomputable def box1271 : List (Fin 30) := [4,6,10,13,16,23,27]
private noncomputable def box1272 : List (Fin 30) := [4,8,11,13,16,23,25]
private noncomputable def box1273 : List (Fin 30) := [3,7,11,15,19,21,25]
private noncomputable def box1274 : List (Fin 30) := [6,9,11,15,16,21,23]
private noncomputable def box1275 : List (Fin 30) := [4,7,12,14,17,21,25]
private noncomputable def box1276 : List (Fin 30) := [2,6,9,16,20,23,26]
private noncomputable def box1277 : List (Fin 30) := [4,7,11,15,17,20,26]
private noncomputable def box1278 : List (Fin 30) := [2,6,12,15,20,22,26]
private noncomputable def leaf198 : SignCertificate.Tree 30 := .leaf [(360,box1153),(1320,box670),(1320,box1258),(360,box1259),(90,box1260),(150,box1261),(90,box1262),(30,box1263),(540,box1264),(150,box1265),(360,box1266),(150,box1063),(120,box1267),(360,box1268),(60,box1269),(30,box1270),(210,box1271),(210,box1272),(360,box1273),(150,box1274),(360,box1275),(120,box1276),(90,box1277),(210,box1278)] [] 1680
private theorem checked198 : leaf198.checkCount tally 6 475020 mask195 pos195 neg197 := by decide +kernel
private theorem ok198 : SignCertificate.Excludes 29 6 pos195 neg197 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf198 thresholdOK eq195 checked198
private noncomputable def box1279 : List (Fin 30) := [2,5,8,10,16,22,29]
private noncomputable def pos199 := box1279 :: pos197
private noncomputable def neg199 := box1279 :: neg182
private noncomputable def mask199 := fullMask 1 box1279 ||| mask197
private theorem eq199 : fullUnion 1 pos199 = mask199 := congrArg (fun a => fullMask 1 box1279 ||| a) eq197
private noncomputable def box1280 : List (Fin 30) := [1,9,12,16,19,23,26]
private noncomputable def box1281 : List (Fin 30) := [2,4,12,15,20,24,26]
private noncomputable def box1282 : List (Fin 30) := [2,4,11,15,20,25,26]
private noncomputable def box1283 : List (Fin 30) := [1,9,13,15,21,23,25]
private noncomputable def box1284 : List (Fin 30) := [1,7,13,15,20,25,26]
private noncomputable def box1285 : List (Fin 30) := [4,6,10,14,20,21,25]
private noncomputable def box1286 : List (Fin 30) := [3,6,11,13,16,21,28]
private noncomputable def box1287 : List (Fin 30) := [2,7,12,15,19,22,25]
private noncomputable def box1288 : List (Fin 30) := [2,7,11,14,20,23,25]
private noncomputable def box1289 : List (Fin 30) := [3,7,11,15,19,21,24]
private noncomputable def box1290 : List (Fin 30) := [4,7,12,15,16,21,25]
private noncomputable def box1291 : List (Fin 30) := [4,7,10,12,17,19,28]
private noncomputable def box1292 : List (Fin 30) := [4,6,9,11,15,23,28]
private noncomputable def box1293 : List (Fin 30) := [4,7,10,13,17,23,25]
private noncomputable def box1294 : List (Fin 30) := [3,6,12,14,17,20,27]
private noncomputable def box1295 : List (Fin 30) := [4,7,9,13,19,21,26]
private noncomputable def box1296 : List (Fin 30) := [2,6,9,13,20,23,27]
private noncomputable def box1297 : List (Fin 30) := [2,6,10,14,19,24,26]
private noncomputable def box1298 : List (Fin 30) := [1,4,12,16,21,26,27]
private noncomputable def box1299 : List (Fin 30) := [1,7,11,14,19,24,28]
private noncomputable def leaf200 : SignCertificate.Tree 30 := .leaf [(1680,box1279),(1680,box670),(840,box1280),(390,box1281),(60,box1282),(1080,box1283),(660,box1284),(1680,box1153),(540,box1285),(270,box1286),(150,box1287),(120,box1288),(90,box1289),(480,box1290),(90,box1291),(450,box1292),(270,box1293),(1320,box1294),(810,box1295),(270,box1296),(510,box1297),(90,box1298),(180,box953),(690,box1299)] [] 3360
private theorem checked200 : leaf200.checkCount tally 6 475020 mask197 pos197 neg199 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 29 6 pos197 neg199 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf200 thresholdOK eq197 checked200
private noncomputable def box1300 : List (Fin 30) := [1,8,12,16,19,22,25]
private noncomputable def box1301 : List (Fin 30) := [1,8,12,15,16,20,29]
private noncomputable def box1302 : List (Fin 30) := [1,7,13,14,21,24,25]
private noncomputable def box1303 : List (Fin 30) := [2,7,13,14,19,21,24]
private noncomputable def box1304 : List (Fin 30) := [4,6,8,11,17,22,27]
private noncomputable def box1305 : List (Fin 30) := [4,6,8,10,18,25,26]
private noncomputable def box1306 : List (Fin 30) := [2,4,5,12,21,26,29]
private noncomputable def box1307 : List (Fin 30) := [2,4,5,15,19,26,29]
private noncomputable def box1308 : List (Fin 30) := [1,3,5,16,22,27,29]
private noncomputable def box1309 : List (Fin 30) := [0,7,10,16,20,26,29]
private noncomputable def box1310 : List (Fin 30) := [3,4,11,14,16,23,27]
private noncomputable def box1311 : List (Fin 30) := [3,10,12,14,16,18,25]
private noncomputable def box1312 : List (Fin 30) := [3,5,11,14,15,21,28]
private noncomputable def box1313 : List (Fin 30) := [5,9,12,14,15,18,23]
private noncomputable def box1314 : List (Fin 30) := [1,6,10,17,20,21,28]
private noncomputable def box1315 : List (Fin 30) := [2,3,9,18,20,23,27]
private noncomputable def box1316 : List (Fin 30) := [2,6,9,11,17,23,29]
private noncomputable def box1317 : List (Fin 30) := [2,6,9,13,19,23,26]
private noncomputable def box1318 : List (Fin 30) := [2,6,10,15,16,25,26]
private noncomputable def leaf201 : SignCertificate.Tree 30 := .leaf [(390,box1300),(390,box1301),(1950,box1302),(600,box1303),(750,box1304),(780,box1305),(780,box1306),(30,box1307),(570,box1308),(720,box1309),(900,box1310),(1980,box1311),(570,box1312),(1500,box1313),(1740,box1314),(90,box1315),(2730,box670),(1590,box1153),(960,box1316),(2490,box1317),(90,box1318)] [] 5040
private theorem checked201 : leaf201.checkCount tally 6 475020 mask199 pos199 neg182 := by decide +kernel
private theorem ok201 : SignCertificate.Excludes 29 6 pos199 neg182 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf201 thresholdOK eq199 checked201
private theorem ok199 : SignCertificate.Excludes 29 6 pos197 neg182 := SignCertificate.splitExcludes box1279 (by decide) ok201 ok200
private theorem ok197 : SignCertificate.Excludes 29 6 pos195 neg182 := SignCertificate.splitExcludes box1258 (by decide) ok199 ok198
private theorem ok195 : SignCertificate.Excludes 29 6 pos193 neg182 := SignCertificate.splitExcludes box1237 (by decide) ok197 ok196
private theorem ok193 : SignCertificate.Excludes 29 6 pos191 neg182 := SignCertificate.splitExcludes box1225 (by decide) ok195 ok194
private theorem ok191 : SignCertificate.Excludes 29 6 pos189 neg182 := SignCertificate.splitExcludes box1215 (by decide) ok193 ok192
private theorem ok189 : SignCertificate.Excludes 29 6 pos187 neg182 := SignCertificate.splitExcludes box1202 (by decide) ok191 ok190
private theorem ok187 : SignCertificate.Excludes 29 6 pos185 neg182 := SignCertificate.splitExcludes box1189 (by decide) ok189 ok188
private theorem ok185 : SignCertificate.Excludes 29 6 pos183 neg182 := SignCertificate.splitExcludes box1172 (by decide) ok187 ok186
private theorem ok183 : SignCertificate.Excludes 29 6 pos180 neg182 := SignCertificate.splitExcludes box1154 (by decide) ok185 ok184
private noncomputable def box1319 : List (Fin 30) := [1,5,10,12,19,23,25]
private noncomputable def pos202 := box1319 :: pos182
private noncomputable def neg202 := box1319 :: neg115
private noncomputable def mask202 : Nat := unionDigits% 30 1 1 mask120 [4,7,9,11,14,15,20] [2,5,8,12,15,21,25] [0,5,9,17,23,24,28] [1,5,8,10,13,19,29] [1,4,9,12,19,21,26] [2,7,9,12,15,19,23] [0,5,11,17,18,24,29] [1,5,10,12,19,23,25]
private theorem cached202 : fullMask 1 box1319 ||| mask182 = mask202 := by decide +kernel
private theorem eq202 : fullUnion 1 pos202 = mask202 := (congrArg (fun a => fullMask 1 box1319 ||| a) eq182).trans cached202
private noncomputable def box1320 : List (Fin 30) := [2,7,12,15,17,21,29]
private noncomputable def box1321 : List (Fin 30) := [4,7,9,16,19,21,26]
private noncomputable def box1322 : List (Fin 30) := [4,6,7,13,17,24,29]
private noncomputable def box1323 : List (Fin 30) := [4,6,11,13,16,20,29]
private noncomputable def box1324 : List (Fin 30) := [4,6,9,16,17,24,26]
private noncomputable def box1325 : List (Fin 30) := [6,9,11,16,17,20,24]
private noncomputable def box1326 : List (Fin 30) := [4,9,13,15,17,21,24]
private noncomputable def box1327 : List (Fin 30) := [4,9,11,14,16,21,26]
private noncomputable def box1328 : List (Fin 30) := [6,7,9,14,16,20,28]
private noncomputable def box1329 : List (Fin 30) := [4,9,13,14,16,20,26]
private noncomputable def box1330 : List (Fin 30) := [2,7,10,14,16,24,29]
private noncomputable def box1331 : List (Fin 30) := [2,7,9,15,17,23,29]
private noncomputable def box1332 : List (Fin 30) := [5,7,11,15,16,21,26]
private noncomputable def leaf203 : SignCertificate.Tree 30 := .leaf [(1050,box670),(1440,box1319),(420,box1320),(60,box1321),(90,box1322),(240,box1323),(30,box1324),(60,box1325),(240,box1326),(150,box1327),(60,box1328),(240,box1329),(30,box1330),(210,box1331),(180,box1332)] [] 1050
private theorem checked203 : leaf203.checkCount tally 6 475020 mask182 pos182 neg202 := by decide +kernel
private theorem ok203 : SignCertificate.Excludes 29 6 pos182 neg202 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf203 thresholdOK eq182 checked203
private noncomputable def box1333 : List (Fin 30) := [0,1,5,13,23,28,29]
private noncomputable def pos204 := box1333 :: pos202
private noncomputable def neg204 := box1333 :: neg115
private noncomputable def mask204 := fullMask 1 box1333 ||| mask202
private theorem eq204 : fullUnion 1 pos204 = mask204 := congrArg (fun a => fullMask 1 box1333 ||| a) eq202
private noncomputable def box1334 : List (Fin 30) := [2,6,10,15,19,24,27]
private noncomputable def box1335 : List (Fin 30) := [3,7,10,16,18,20,27]
private noncomputable def box1336 : List (Fin 30) := [3,9,12,14,18,20,26]
private noncomputable def box1337 : List (Fin 30) := [3,9,12,16,17,21,25]
private noncomputable def box1338 : List (Fin 30) := [3,9,11,15,18,21,25]
private noncomputable def box1339 : List (Fin 30) := [4,8,11,14,16,21,26]
private noncomputable def box1340 : List (Fin 30) := [4,8,11,14,18,21,25]
private noncomputable def box1341 : List (Fin 30) := [4,8,10,14,18,20,26]
private noncomputable def box1342 : List (Fin 30) := [2,7,12,17,20,22,26]
private noncomputable def box1343 : List (Fin 30) := [3,9,11,16,19,22,24]
private noncomputable def box1344 : List (Fin 30) := [3,8,11,16,20,22,24]
private noncomputable def box1345 : List (Fin 30) := [3,7,9,12,19,24,27]
private noncomputable def box1346 : List (Fin 30) := [4,6,9,14,17,22,27]
private noncomputable def box1347 : List (Fin 30) := [2,7,9,16,20,23,27]
private noncomputable def box1348 : List (Fin 30) := [2,8,9,15,19,24,27]
private noncomputable def box1349 : List (Fin 30) := [6,8,9,12,18,22,26]
private noncomputable def box1350 : List (Fin 30) := [6,9,12,16,17,19,24]
private noncomputable def box1351 : List (Fin 30) := [4,7,12,15,17,21,25]
private noncomputable def box1352 : List (Fin 30) := [3,7,11,15,19,22,25]
private noncomputable def box1353 : List (Fin 30) := [4,8,9,15,19,22,25]
private noncomputable def box1354 : List (Fin 30) := [4,7,9,16,17,22,26]
private noncomputable def leaf205 : SignCertificate.Tree 30 := .leaf [(660,box1334),(1050,box1333),(210,box1335),(150,box1336),(240,box1337),(60,box1338),(180,box1339),(330,box1340),(180,box1341),(330,box1342),(120,box909),(90,box1343),(150,box1344),(30,box1345),(90,box1346),(30,box1347),(30,box1348),(120,box1349),(60,box1350),(120,box1351),(120,box1352),(60,box1353),(90,box1354)] [] 1050
private theorem checked205 : leaf205.checkCount tally 6 475020 mask202 pos202 neg204 := by decide +kernel
private theorem ok205 : SignCertificate.Excludes 29 6 pos202 neg204 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf205 thresholdOK eq202 checked205
private noncomputable def box1355 : List (Fin 30) := [4,5,9,11,14,19,24]
private noncomputable def pos206 := box1355 :: pos204
private noncomputable def neg206 := box1355 :: neg115
private noncomputable def mask206 := fullMask 1 box1355 ||| mask204
private theorem eq206 : fullUnion 1 pos206 = mask206 := congrArg (fun a => fullMask 1 box1355 ||| a) eq204
private noncomputable def box1356 : List (Fin 30) := [2,11,12,15,20,21,26]
private noncomputable def box1357 : List (Fin 30) := [1,10,13,17,21,24,26]
private noncomputable def box1358 : List (Fin 30) := [1,7,11,16,17,26,29]
private noncomputable def box1359 : List (Fin 30) := [2,7,12,13,16,25,28]
private noncomputable def box1360 : List (Fin 30) := [2,7,10,15,20,25,26]
private noncomputable def box1361 : List (Fin 30) := [2,6,12,16,21,23,26]
private noncomputable def box1362 : List (Fin 30) := [2,7,14,15,23,24,25]
private noncomputable def box1363 : List (Fin 30) := [2,7,12,15,20,23,26]
private noncomputable def box1364 : List (Fin 30) := [2,7,14,16,21,23,25]
private noncomputable def box1365 : List (Fin 30) := [1,7,13,16,20,22,29]
private noncomputable def box1366 : List (Fin 30) := [1,6,10,15,20,25,29]
private noncomputable def box1367 : List (Fin 30) := [2,7,13,16,17,20,29]
private noncomputable def leaf207 : SignCertificate.Tree 30 := .leaf [(420,box857),(1890,box670),(2430,box1355),(300,box1356),(780,box1357),(300,box1358),(30,box1359),(90,box1360),(330,box1361),(90,box1362),(90,box1363),(210,box1364),(750,box1365),(60,box1366),(330,box1367)] [] 1890
private theorem checked207 : leaf207.checkCount tally 6 475020 mask204 pos204 neg206 := by decide +kernel
private theorem ok207 : SignCertificate.Excludes 29 6 pos204 neg206 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf207 thresholdOK eq204 checked207
private noncomputable def box1368 : List (Fin 30) := [1,4,11,15,19,21,26]
private noncomputable def pos208 := box1368 :: pos206
private noncomputable def neg208 := box1368 :: neg115
private noncomputable def mask208 := fullMask 1 box1368 ||| mask206
private theorem eq208 : fullUnion 1 pos208 = mask208 := congrArg (fun a => fullMask 1 box1368 ||| a) eq206
private noncomputable def box1369 : List (Fin 30) := [6,9,12,13,16,22,24]
private noncomputable def box1370 : List (Fin 30) := [4,10,12,16,17,20,24]
private noncomputable def box1371 : List (Fin 30) := [2,5,9,15,17,24,29]
private noncomputable def box1372 : List (Fin 30) := [2,6,9,14,16,24,29]
private noncomputable def box1373 : List (Fin 30) := [2,7,9,12,17,24,29]
private noncomputable def box1374 : List (Fin 30) := [6,7,12,13,19,20,25]
private noncomputable def box1375 : List (Fin 30) := [4,7,12,13,17,23,25]
private noncomputable def box1376 : List (Fin 30) := [5,7,10,13,18,22,25]
private noncomputable def box1377 : List (Fin 30) := [3,7,10,14,20,23,25]
private noncomputable def box1378 : List (Fin 30) := [5,7,10,14,20,22,24]
private noncomputable def box1379 : List (Fin 30) := [6,8,10,14,17,20,25]
private noncomputable def box1380 : List (Fin 30) := [8,9,10,13,17,20,25]
private noncomputable def box1381 : List (Fin 30) := [5,6,10,12,16,20,29]
private noncomputable def box1382 : List (Fin 30) := [2,6,10,14,16,23,29]
private noncomputable def box1383 : List (Fin 30) := [2,5,10,13,20,24,28]
private noncomputable def leaf209 : SignCertificate.Tree 30 := .leaf [(570,box670),(30,box1369),(60,box1370),(630,box1368),(30,box1371),(330,box1372),(90,box1373),(60,box1374),(330,box1375),(60,box1376),(60,box1377),(30,box1378),(30,box1379),(90,box1380),(60,box1381),(120,box1382),(60,box653),(60,box1383)] [] 630
private theorem checked209 : leaf209.checkCount tally 6 475020 mask206 pos206 neg208 := by decide +kernel
private theorem ok209 : SignCertificate.Excludes 29 6 pos206 neg208 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf209 thresholdOK eq206 checked209
private noncomputable def box1384 : List (Fin 30) := [2,7,11,13,16,19,24]
private noncomputable def pos210 := box1384 :: pos208
private noncomputable def neg210 := box1384 :: neg115
private noncomputable def mask210 := fullMask 1 box1384 ||| mask208
private theorem eq210 : fullUnion 1 pos210 = mask210 := congrArg (fun a => fullMask 1 box1384 ||| a) eq208
private noncomputable def box1385 : List (Fin 30) := [1,6,12,17,19,23,29]
private noncomputable def box1386 : List (Fin 30) := [1,6,13,14,21,23,29]
private noncomputable def box1387 : List (Fin 30) := [4,7,10,14,15,20,28]
private noncomputable def box1388 : List (Fin 30) := [5,9,10,12,17,22,25]
private noncomputable def box1389 : List (Fin 30) := [1,5,10,15,20,26,29]
private noncomputable def box1390 : List (Fin 30) := [1,5,10,16,20,25,29]
private noncomputable def box1391 : List (Fin 30) := [1,5,9,15,21,26,29]
private noncomputable def box1392 : List (Fin 30) := [1,4,12,15,22,25,29]
private noncomputable def box1393 : List (Fin 30) := [4,6,11,15,17,23,25]
private noncomputable def box1394 : List (Fin 30) := [4,6,10,12,19,23,26]
private noncomputable def box1395 : List (Fin 30) := [4,9,10,13,17,20,26]
private noncomputable def box1396 : List (Fin 30) := [3,6,10,15,20,23,25]
private noncomputable def box1397 : List (Fin 30) := [4,6,10,14,19,21,26]
private noncomputable def box1398 : List (Fin 30) := [4,6,12,14,20,21,25]
private noncomputable def leaf211 : SignCertificate.Tree 30 := .leaf [(60,box1385),(210,box1386),(1020,box670),(30,box1387),(1050,box1384),(300,box1388),(120,box1389),(120,box1390),(510,box1391),(30,box1392),(330,box1393),(90,box1394),(240,box1395),(30,box653),(30,box1396),(90,box1397),(240,box1398)] [] 1050
private theorem checked211 : leaf211.checkCount tally 6 475020 mask208 pos208 neg210 := by decide +kernel
private theorem ok211 : SignCertificate.Excludes 29 6 pos208 neg210 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf211 thresholdOK eq208 checked211
private noncomputable def box1399 : List (Fin 30) := [1,7,12,14,17,21,26]
private noncomputable def pos212 := box1399 :: pos210
private noncomputable def neg212 := box1399 :: neg115
private noncomputable def mask212 := fullMask 1 box1399 ||| mask210
private theorem eq212 : fullUnion 1 pos212 = mask212 := congrArg (fun a => fullMask 1 box1399 ||| a) eq210
private noncomputable def box1400 : List (Fin 30) := [4,9,11,14,16,21,25]
private noncomputable def box1401 : List (Fin 30) := [2,6,10,11,18,23,29]
private noncomputable def box1402 : List (Fin 30) := [2,6,10,13,16,23,29]
private noncomputable def box1403 : List (Fin 30) := [2,6,9,12,16,24,29]
private noncomputable def box1404 : List (Fin 30) := [2,5,6,16,19,25,29]
private noncomputable def box1405 : List (Fin 30) := [2,4,9,13,19,24,29]
private noncomputable def box1406 : List (Fin 30) := [4,6,9,15,20,22,25]
private noncomputable def box1407 : List (Fin 30) := [4,7,10,15,16,24,25]
private noncomputable def box1408 : List (Fin 30) := [5,8,11,14,16,20,25]
private noncomputable def box1409 : List (Fin 30) := [5,6,11,14,19,23,24]
private noncomputable def box1410 : List (Fin 30) := [3,5,9,11,16,24,29]
private noncomputable def box1411 : List (Fin 30) := [1,5,10,16,20,24,29]
private noncomputable def box1412 : List (Fin 30) := [5,10,11,13,16,20,25]
private noncomputable def box1413 : List (Fin 30) := [2,5,9,14,17,23,29]
private noncomputable def box1414 : List (Fin 30) := [4,6,10,14,16,23,26]
private noncomputable def box1415 : List (Fin 30) := [2,5,10,14,18,23,28]
private noncomputable def box1416 : List (Fin 30) := [2,4,10,15,19,24,28]
private noncomputable def box1417 : List (Fin 30) := [3,5,11,16,20,24,25]
private noncomputable def leaf213 : SignCertificate.Tree 30 := .leaf [(570,box670),(30,box1400),(600,box1399),(90,box1401),(90,box1402),(30,box1403),(30,box1404),(300,box1405),(210,box1406),(30,box1407),(60,box653),(60,box1408),(150,box1409),(30,box1410),(30,box1411),(240,box1412),(30,box1413),(30,box1414),(30,box1415),(30,box1416),(30,box1417)] [] 630
private theorem checked213 : leaf213.checkCount tally 6 475020 mask210 pos210 neg212 := by decide +kernel
private theorem ok213 : SignCertificate.Excludes 29 6 pos210 neg212 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf213 thresholdOK eq210 checked213
private noncomputable def box1418 : List (Fin 30) := [2,4,6,11,15,23,29]
private noncomputable def pos214 := box1418 :: pos212
private noncomputable def neg214 := box1418 :: neg115
private noncomputable def mask214 := fullMask 1 box1418 ||| mask212
private theorem eq214 : fullUnion 1 pos214 = mask214 := congrArg (fun a => fullMask 1 box1418 ||| a) eq212
private noncomputable def box1419 : List (Fin 30) := [2,12,14,16,19,21,24]
private noncomputable def box1420 : List (Fin 30) := [5,9,10,13,16,19,26]
private noncomputable def box1421 : List (Fin 30) := [6,7,12,14,17,19,25]
private noncomputable def box1422 : List (Fin 30) := [5,7,10,14,17,20,25]
private noncomputable def box1423 : List (Fin 30) := [4,7,11,14,18,20,25]
private noncomputable def box1424 : List (Fin 30) := [4,9,12,13,17,21,24]
private noncomputable def box1425 : List (Fin 30) := [5,9,11,13,16,21,24]
private noncomputable def box1426 : List (Fin 30) := [1,9,12,16,21,24,26]
private noncomputable def box1427 : List (Fin 30) := [3,9,11,13,19,21,25]
private noncomputable def box1428 : List (Fin 30) := [3,9,13,15,18,20,24]
private noncomputable def box1429 : List (Fin 30) := [1,7,13,16,20,21,29]
private noncomputable def box1430 : List (Fin 30) := [1,11,13,18,19,23,26]
private noncomputable def box1431 : List (Fin 30) := [1,8,12,17,19,22,28]
private noncomputable def box1432 : List (Fin 30) := [2,11,13,15,19,21,25]
private noncomputable def leaf215 : SignCertificate.Tree 30 := .leaf [(780,box670),(30,box1419),(150,box1420),(750,box1418),(90,box1421),(630,box1422),(30,box1423),(60,box1424),(60,box1425),(510,box1426),(30,box1427),(30,box1428),(90,box1429),(180,box1430),(60,box653),(60,box1431),(60,box1432)] [] 840
private theorem checked215 : leaf215.checkCount tally 6 475020 mask212 pos212 neg214 := by decide +kernel
private theorem ok215 : SignCertificate.Excludes 29 6 pos212 neg214 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf215 thresholdOK eq212 checked215
private noncomputable def box1433 : List (Fin 30) := [1,13,14,16,20,21,26]
private noncomputable def box1434 : List (Fin 30) := [5,6,9,15,17,22,24]
private noncomputable def box1435 : List (Fin 30) := [0,7,14,17,21,25,29]
private noncomputable def box1436 : List (Fin 30) := [2,4,12,14,18,24,27]
private noncomputable def box1437 : List (Fin 30) := [1,6,8,13,22,25,28]
private noncomputable def box1438 : List (Fin 30) := [4,7,11,14,16,20,25]
private noncomputable def box1439 : List (Fin 30) := [1,7,11,15,16,24,29]
private noncomputable def box1440 : List (Fin 30) := [1,6,7,16,20,24,29]
private noncomputable def box1441 : List (Fin 30) := [5,8,12,13,16,20,23]
private noncomputable def box1442 : List (Fin 30) := [5,8,10,13,17,20,23]
private noncomputable def box1443 : List (Fin 30) := [1,6,9,13,19,24,29]
private noncomputable def box1444 : List (Fin 30) := [1,6,9,12,20,24,29]
private noncomputable def box1445 : List (Fin 30) := [1,4,10,14,21,24,29]
private noncomputable def box1446 : List (Fin 30) := [4,8,12,13,17,21,23]
private noncomputable def box1447 : List (Fin 30) := [4,6,10,12,17,21,26]
private noncomputable def box1448 : List (Fin 30) := [1,6,13,16,21,25,26]
private noncomputable def box1449 : List (Fin 30) := [2,5,7,14,19,23,29]
private noncomputable def box1450 : List (Fin 30) := [3,7,11,14,17,21,25]
private noncomputable def box1451 : List (Fin 30) := [4,9,10,14,16,19,25]
private noncomputable def box1452 : List (Fin 30) := [2,7,10,15,17,24,26]
private noncomputable def box1453 : List (Fin 30) := [2,8,13,15,16,21,27]
private noncomputable def box1454 : List (Fin 30) := [2,10,13,15,17,21,25]
private noncomputable def box1455 : List (Fin 30) := [1,11,14,16,19,23,25]
private noncomputable def box1456 : List (Fin 30) := [5,7,12,15,18,19,23]
private noncomputable def box1457 : List (Fin 30) := [2,5,11,14,21,23,26]
private noncomputable def box1458 : List (Fin 30) := [1,5,11,16,21,24,27]
private noncomputable def box1459 : List (Fin 30) := [1,5,9,16,19,25,28]
private noncomputable def box1460 : List (Fin 30) := [2,5,12,15,19,23,26]
private noncomputable def leaf216 : SignCertificate.Tree 30 := .leaf [(1320,box1433),(3570,box1434),(4320,box1435),(270,box1436),(750,box1437),(144570,box670),(74910,box1438),(34200,box1439),(5940,box1440),(3900,box1441),(32940,box1442),(56820,box1443),(29880,box1444),(5970,box1445),(7170,box1446),(47160,box1447),(4770,box1448),(11760,box1449),(4320,box1450),(13410,box1451),(9390,box1452),(1200,box1453),(40020,box1454),(2820,box1455),(4050,box1456),(29790,box1457),(2850,box1458),(3570,box1459),(56460,box1460)] [] 148890
private theorem checked216 : leaf216.checkCount tally 6 475020 mask214 pos214 neg115 := by decide +kernel
private theorem ok216 : SignCertificate.Excludes 29 6 pos214 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf216 thresholdOK eq214 checked216
private theorem ok214 : SignCertificate.Excludes 29 6 pos212 neg115 := SignCertificate.splitExcludes box1418 (by decide) ok216 ok215
private theorem ok212 : SignCertificate.Excludes 29 6 pos210 neg115 := SignCertificate.splitExcludes box1399 (by decide) ok214 ok213
private theorem ok210 : SignCertificate.Excludes 29 6 pos208 neg115 := SignCertificate.splitExcludes box1384 (by decide) ok212 ok211
private theorem ok208 : SignCertificate.Excludes 29 6 pos206 neg115 := SignCertificate.splitExcludes box1368 (by decide) ok210 ok209
private theorem ok206 : SignCertificate.Excludes 29 6 pos204 neg115 := SignCertificate.splitExcludes box1355 (by decide) ok208 ok207
private theorem ok204 : SignCertificate.Excludes 29 6 pos202 neg115 := SignCertificate.splitExcludes box1333 (by decide) ok206 ok205
private theorem ok202 : SignCertificate.Excludes 29 6 pos182 neg115 := SignCertificate.splitExcludes box1319 (by decide) ok204 ok203
private theorem ok182 : SignCertificate.Excludes 29 6 pos180 neg115 := SignCertificate.splitExcludes box1153 (by decide) ok202 ok183
private theorem ok180 : SignCertificate.Excludes 29 6 pos178 neg115 := SignCertificate.splitExcludes box1145 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 29 6 pos176 neg115 := SignCertificate.splitExcludes box1132 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 29 6 pos126 neg115 := SignCertificate.splitExcludes box1121 (by decide) ok178 ok177
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 neg115 := SignCertificate.splitExcludes box707 (by decide) ok176 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 neg115 := SignCertificate.splitExcludes box702 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 neg115 := SignCertificate.splitExcludes box695 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 neg115 := SignCertificate.splitExcludes box686 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos116 neg115 := SignCertificate.splitExcludes box677 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.splitExcludes box671 (by decide) ok118 ok117
private noncomputable def box1461 : List (Fin 30) := [1,3,5,8,16,21,29]
private noncomputable def pos217 := box1461 :: pos115
private noncomputable def neg217 := box1461 :: neg110
private noncomputable def mask217 := fullMask 1 box1461 ||| mask115
private theorem eq217 : fullUnion 1 pos217 = mask217 := congrArg (fun a => fullMask 1 box1461 ||| a) eq115
private noncomputable def box1462 : List (Fin 30) := [4,6,11,15,17,25,26]
private noncomputable def box1463 : List (Fin 30) := [4,6,11,15,19,22,26]
private noncomputable def box1464 : List (Fin 30) := [2,7,12,17,20,24,26]
private noncomputable def box1465 : List (Fin 30) := [2,6,12,13,19,25,28]
private noncomputable def box1466 : List (Fin 30) := [4,7,10,15,19,24,25]
private noncomputable def box1467 : List (Fin 30) := [5,9,11,12,15,23,28]
private noncomputable def box1468 : List (Fin 30) := [6,9,10,13,17,22,26]
private noncomputable def box1469 : List (Fin 30) := [2,7,9,14,19,25,28]
private noncomputable def box1470 : List (Fin 30) := [2,9,12,15,20,24,26]
private noncomputable def box1471 : List (Fin 30) := [4,7,9,13,17,22,28]
private noncomputable def leaf218 : SignCertificate.Tree 30 := .leaf [(30,box1462),(30,box1463),(210,box1461),(210,box653),(60,box1464),(90,box1465),(60,box1466),(30,box1467),(30,box1468),(30,box251),(30,box1469),(30,box1470),(60,box1471)] [] 210
private theorem checked218 : leaf218.checkCount tally 6 475020 mask115 pos115 neg217 := by decide +kernel
private theorem ok218 : SignCertificate.Excludes 29 6 pos115 neg217 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf218 thresholdOK eq115 checked218
private theorem ok217 : SignCertificate.Excludes 29 6 pos115 neg110 := SignCertificate.splitExcludes box1461 (by decide) region30 ok218
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg110 := SignCertificate.splitExcludes box670 (by decide) ok217 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg110 := SignCertificate.splitExcludes box662 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos100 neg110 := SignCertificate.splitExcludes box654 (by decide) ok113 ok112
private theorem ok110 : SignCertificate.Excludes 29 6 pos100 seedNeg := SignCertificate.splitExcludes box653 (by decide) region31 ok111
private theorem ok100 : SignCertificate.Excludes 29 6 pos94 seedNeg := SignCertificate.splitExcludes box622 (by decide) ok110 ok101
private theorem ok94 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box611 (by decide) ok100 ok95
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box8 (by decide) ok94 ok1

theorem region32 : SignCertificate.Excludes 29 6 [[0,8,12,16,18,23,27],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [] := ok0

end MMSConjecture.N30K7
