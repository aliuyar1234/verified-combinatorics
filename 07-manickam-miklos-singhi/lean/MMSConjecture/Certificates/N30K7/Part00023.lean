import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00021
import MMSConjecture.Certificates.N30K7.Part00022

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,6,10,14,20,24,28]
private noncomputable def box1 : List (Fin 30) := [1,4,7,14,17,21,26]
private noncomputable def box2 : List (Fin 30) := [1,4,6,10,15,22,28]
private noncomputable def box3 : List (Fin 30) := [3,4,7,10,14,20,25]
private noncomputable def box4 : List (Fin 30) := [0,7,12,15,19,25,26]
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
private noncomputable def box15 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box15]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [0,7,12,15,19,25,26] [3,4,7,10,14,20,25] [1,4,6,10,15,22,28] [1,4,7,14,17,21,26] [0,6,10,14,20,24,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box16 : List (Fin 30) := [0,4,7,17,18,24,29]
private noncomputable def pos0 := box16 :: seedPos
private noncomputable def neg0 := box16 :: seedNeg
private noncomputable def mask0 := fullMask 1 box16 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 30) := [2,8,10,11,13,16,23]
private noncomputable def pos1 := box17 :: seedPos
private noncomputable def neg1 := box17 :: neg0
private noncomputable def mask1 := fullMask 1 box17 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 30) := [1,6,15,19,21,26,28]
private noncomputable def box19 : List (Fin 30) := [4,5,9,18,21,26,27]
private noncomputable def box20 : List (Fin 30) := [3,5,9,16,22,25,28]
private noncomputable def box21 : List (Fin 30) := [3,5,13,15,21,25,27]
private noncomputable def box22 : List (Fin 30) := [3,6,14,16,21,22,27]
private noncomputable def box23 : List (Fin 30) := [1,6,14,17,22,27,28]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(210,box16),(300,box17),(150,box18),(60,box19),(30,box20),(30,box15),(60,box21),(30,box22),(30,box23)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box24 : List (Fin 30) := [1,5,8,12,19,22,26]
private noncomputable def pos3 := box24 :: pos1
private noncomputable def neg3 := box24 :: neg0
private noncomputable def mask3 := fullMask 1 box24 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box24 ||| a) eq1
private noncomputable def box25 : List (Fin 30) := [3,10,13,15,17,21,28]
private noncomputable def box26 : List (Fin 30) := [3,4,12,16,20,24,29]
private noncomputable def box27 : List (Fin 30) := [2,8,12,15,16,25,29]
private noncomputable def box28 : List (Fin 30) := [6,9,11,14,16,21,28]
private noncomputable def box29 : List (Fin 30) := [3,9,11,15,16,24,28]
private noncomputable def box30 : List (Fin 30) := [3,11,13,15,21,23,25]
private noncomputable def box31 : List (Fin 30) := [4,10,13,16,20,21,25]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(120,box25),(360,box16),(810,box24),(60,box15),(30,box26),(30,box27),(90,box28),(180,box29),(90,box30),(30,box31)] [] 420
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box32 : List (Fin 30) := [2,6,10,13,15,21,22]
private noncomputable def pos5 := box32 :: pos3
private noncomputable def neg5 := box32 :: neg0
private noncomputable def mask5 := fullMask 1 box32 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box32 ||| a) eq3
private noncomputable def box33 : List (Fin 30) := [4,8,9,11,21,26,28]
private noncomputable def box34 : List (Fin 30) := [4,5,9,17,21,26,27]
private noncomputable def box35 : List (Fin 30) := [3,5,11,14,20,26,28]
private noncomputable def box36 : List (Fin 30) := [5,7,9,13,19,26,27]
private noncomputable def box37 : List (Fin 30) := [1,9,12,20,22,26,27]
private noncomputable def box38 : List (Fin 30) := [3,8,9,18,22,25,26]
private noncomputable def box39 : List (Fin 30) := [3,5,9,13,25,27,28]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(60,box33),(420,box16),(540,box32),(30,box34),(240,box35),(30,box36),(30,box37),(390,box15),(30,box38),(30,box39)] [] 420
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box40 : List (Fin 30) := [0,4,9,13,19,25,29]
private noncomputable def pos7 := box40 :: pos5
private noncomputable def neg7 := box40 :: neg0
private noncomputable def mask7 := fullMask 1 box40 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box40 ||| a) eq5
private noncomputable def box41 : List (Fin 30) := [2,5,11,14,16,20,22]
private noncomputable def pos8 := box41 :: pos5
private noncomputable def neg8 := box41 :: neg7
private noncomputable def mask8 := fullMask 1 box41 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box41 ||| a) eq5
private noncomputable def box42 : List (Fin 30) := [3,7,8,13,22,26,28]
private noncomputable def box43 : List (Fin 30) := [6,7,9,15,21,24,26]
private noncomputable def box44 : List (Fin 30) := [1,8,10,20,24,25,28]
private noncomputable def box45 : List (Fin 30) := [1,6,10,19,25,27,28]
private noncomputable def box46 : List (Fin 30) := [3,7,10,15,21,23,27]
private noncomputable def box47 : List (Fin 30) := [3,7,10,15,18,26,27]
private noncomputable def box48 : List (Fin 30) := [6,7,10,14,15,27,28]
private noncomputable def box49 : List (Fin 30) := [5,7,10,12,18,24,28]
private noncomputable def box50 : List (Fin 30) := [3,6,9,12,24,26,28]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(90,box16),(600,box41),(90,box42),(330,box40),(60,box43),(180,box15),(150,box44),(90,box45),(30,box46),(90,box47),(30,box48),(30,box49),(30,box50)] [] 420
private theorem checked9 : leaf9.checkCount tally 6 475020 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box51 : List (Fin 30) := [1,5,9,11,15,25,26]
private noncomputable def pos10 := box51 :: pos8
private noncomputable def neg10 := box51 :: neg7
private noncomputable def mask10 := fullMask 1 box51 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box51 ||| a) eq8
private noncomputable def box52 : List (Fin 30) := [3,8,10,14,20,22,28]
private noncomputable def box53 : List (Fin 30) := [6,12,14,18,20,22,23]
private noncomputable def box54 : List (Fin 30) := [3,8,12,16,20,21,27]
private noncomputable def box55 : List (Fin 30) := [3,7,12,13,19,23,28]
private noncomputable def box56 : List (Fin 30) := [4,7,13,19,20,22,25]
private noncomputable def box57 : List (Fin 30) := [2,7,13,14,20,22,29]
private noncomputable def box58 : List (Fin 30) := [3,7,12,16,19,22,27]
private noncomputable def box59 : List (Fin 30) := [2,6,14,19,21,22,28]
private noncomputable def box60 : List (Fin 30) := [7,12,13,19,20,22,23]
private noncomputable def box61 : List (Fin 30) := [7,10,14,15,20,21,24]
private noncomputable def box62 : List (Fin 30) := [3,10,13,17,19,21,26]
private noncomputable def box63 : List (Fin 30) := [3,10,11,14,19,21,28]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(390,box16),(630,box51),(60,box52),(30,box53),(90,box54),(270,box15),(90,box55),(30,box56),(30,box57),(60,box58),(180,box59),(30,box60),(30,box61),(30,box62),(90,box63)] [(240,box4)] 420
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box64 : List (Fin 30) := [0,2,13,17,21,25,28]
private noncomputable def pos12 := box64 :: pos10
private noncomputable def neg12 := box64 :: neg7
private noncomputable def mask12 := fullMask 1 box64 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box64 ||| a) eq10
private noncomputable def box65 : List (Fin 30) := [5,7,9,11,15,20,23]
private noncomputable def pos13 := box65 :: pos10
private noncomputable def neg13 := box65 :: neg12
private noncomputable def mask13 := fullMask 1 box65 ||| mask10
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box65 ||| a) eq10
private noncomputable def box66 : List (Fin 30) := [3,6,12,14,20,25,27]
private noncomputable def box67 : List (Fin 30) := [3,6,12,16,18,25,27]
private noncomputable def box68 : List (Fin 30) := [3,6,14,16,20,22,27]
private noncomputable def box69 : List (Fin 30) := [3,8,12,15,18,22,27]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(90,box16),(300,box65),(240,box64),(30,box66),(30,box15),(90,box67),(120,box40),(30,box68),(30,box69)] [(30,box9),(30,box4)] 210
private theorem checked14 : leaf14.checkCount tally 6 475020 mask10 pos10 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos10 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq10 checked14
private noncomputable def box70 : List (Fin 30) := [1,5,8,10,14,18,29]
private noncomputable def pos15 := box70 :: pos13
private noncomputable def neg15 := box70 :: neg12
private noncomputable def mask15 := fullMask 1 box70 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box70 ||| a) eq13
private noncomputable def box71 : List (Fin 30) := [3,6,12,16,21,24,26]
private noncomputable def box72 : List (Fin 30) := [4,7,9,15,20,23,27]
private noncomputable def box73 : List (Fin 30) := [4,7,11,16,20,22,26]
private noncomputable def box74 : List (Fin 30) := [3,6,11,16,19,23,27]
private noncomputable def box75 : List (Fin 30) := [3,6,11,13,19,24,28]
private noncomputable def box76 : List (Fin 30) := [4,9,12,15,18,24,25]
private noncomputable def box77 : List (Fin 30) := [6,8,12,15,18,22,25]
private noncomputable def box78 : List (Fin 30) := [4,7,11,15,21,22,26]
private noncomputable def box79 : List (Fin 30) := [2,9,12,15,22,24,26]
private noncomputable def box80 : List (Fin 30) := [7,9,12,15,20,22,24]
private noncomputable def box81 : List (Fin 30) := [4,9,12,18,20,23,24]
private noncomputable def box82 : List (Fin 30) := [3,6,11,18,20,24,26]
private noncomputable def box83 : List (Fin 30) := [4,6,12,15,19,22,27]
private noncomputable def box84 : List (Fin 30) := [3,7,12,15,20,24,26]
private noncomputable def leaf16 : SignCertificate.Tree 30 := .leaf [(900,box64),(150,box15),(1050,box70),(360,box71),(450,box72),(330,box73),(420,box74),(150,box75),(120,box76),(30,box77),(90,box78),(150,box79),(120,box80),(30,box81),(60,box82),(30,box83),(60,box84)] [] 1050
private theorem checked16 : leaf16.checkCount tally 6 475020 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 29 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box85 : List (Fin 30) := [4,6,9,11,15,20,26]
private noncomputable def pos17 := box85 :: pos15
private noncomputable def neg17 := box85 :: neg12
private noncomputable def mask17 : Nat := unionDigits% 30 1 1 seedMask [2,8,10,11,13,16,23] [1,5,8,12,19,22,26] [2,6,10,13,15,21,22] [2,5,11,14,16,20,22] [1,5,9,11,15,25,26] [5,7,9,11,15,20,23] [1,5,8,10,14,18,29] [4,6,9,11,15,20,26]
private theorem cached17 : fullMask 1 box85 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box85 ||| a) eq15).trans cached17
private noncomputable def box86 : List (Fin 30) := [3,7,11,13,21,23,27]
private noncomputable def box87 : List (Fin 30) := [3,10,13,14,22,23,25]
private noncomputable def box88 : List (Fin 30) := [3,8,14,16,19,23,25]
private noncomputable def box89 : List (Fin 30) := [3,10,12,15,19,24,25]
private noncomputable def box90 : List (Fin 30) := [3,7,11,12,19,22,29]
private noncomputable def box91 : List (Fin 30) := [3,9,12,14,19,23,26]
private noncomputable def box92 : List (Fin 30) := [3,8,10,14,16,22,29]
private noncomputable def box93 : List (Fin 30) := [3,7,9,14,21,24,27]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(420,box64),(30,box40),(270,box15),(540,box85),(270,box16),(60,box86),(30,box87),(60,box88),(30,box89),(30,box90),(30,box91),(90,box92),(90,box93)] [(150,box4)] 420
private theorem checked18 : leaf18.checkCount tally 6 475020 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box94 : List (Fin 30) := [3,5,7,10,14,24,26]
private noncomputable def pos19 := box94 :: pos17
private noncomputable def neg19 := box94 :: neg12
private noncomputable def mask19 := fullMask 1 box94 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box94 ||| a) eq17
private noncomputable def box95 : List (Fin 30) := [2,7,10,17,20,22,28]
private noncomputable def box96 : List (Fin 30) := [6,9,15,18,20,21,23]
private noncomputable def box97 : List (Fin 30) := [2,6,10,15,20,22,29]
private noncomputable def box98 : List (Fin 30) := [5,6,9,18,20,21,28]
private noncomputable def box99 : List (Fin 30) := [1,11,15,17,19,22,28]
private noncomputable def box100 : List (Fin 30) := [4,6,12,16,20,21,27]
private noncomputable def box101 : List (Fin 30) := [4,9,12,15,20,21,25]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(30,box95),(90,box64),(240,box94),(180,box15),(30,box96),(120,box40),(90,box97),(30,box98),(90,box99),(30,box100),(30,box101)] [(30,box0),(30,box4)] 210
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box102 : List (Fin 30) := [1,4,7,15,19,24,26]
private noncomputable def pos21 := box102 :: pos19
private noncomputable def neg21 := box102 :: neg12
private noncomputable def mask21 := fullMask 1 box102 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box102 ||| a) eq19
private noncomputable def box103 : List (Fin 30) := [3,6,10,12,19,23,29]
private noncomputable def box104 : List (Fin 30) := [3,9,10,12,19,23,28]
private noncomputable def box105 : List (Fin 30) := [6,9,11,14,16,21,27]
private noncomputable def box106 : List (Fin 30) := [6,9,11,14,20,21,25]
private noncomputable def box107 : List (Fin 30) := [6,10,11,12,16,22,28]
private noncomputable def box108 : List (Fin 30) := [2,6,10,14,21,22,29]
private noncomputable def box109 : List (Fin 30) := [3,8,11,12,17,22,29]
private noncomputable def box110 : List (Fin 30) := [3,6,11,14,18,21,29]
private noncomputable def box111 : List (Fin 30) := [3,6,10,15,20,22,28]
private noncomputable def box112 : List (Fin 30) := [3,9,11,13,17,22,28]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(180,box64),(1320,box102),(30,box103),(90,box104),(720,box15),(90,box105),(240,box106),(390,box40),(90,box107),(180,box108),(90,box109),(150,box110),(30,box111),(450,box112)] [(450,box4)] 840
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box113 : List (Fin 30) := [1,3,10,14,18,21,27]
private noncomputable def pos23 := box113 :: pos21
private noncomputable def neg23 := box113 :: neg12
private noncomputable def mask23 := fullMask 1 box113 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box113 ||| a) eq21
private noncomputable def box114 : List (Fin 30) := [4,11,12,16,20,21,24]
private noncomputable def box115 : List (Fin 30) := [4,6,12,17,20,23,25]
private noncomputable def box116 : List (Fin 30) := [6,8,11,15,16,24,26]
private noncomputable def box117 : List (Fin 30) := [6,7,9,12,21,22,28]
private noncomputable def box118 : List (Fin 30) := [6,8,12,13,17,23,26]
private noncomputable def box119 : List (Fin 30) := [2,5,8,16,23,25,28]
private noncomputable def box120 : List (Fin 30) := [5,7,9,16,20,23,26]
private noncomputable def box121 : List (Fin 30) := [2,5,9,12,21,25,29]
private noncomputable def box122 : List (Fin 30) := [2,8,12,17,22,24,25]
private noncomputable def box123 : List (Fin 30) := [6,7,12,13,15,24,28]
private noncomputable def box124 : List (Fin 30) := [6,7,10,13,16,23,28]
private noncomputable def box125 : List (Fin 30) := [5,7,11,14,20,24,25]
private noncomputable def box126 : List (Fin 30) := [3,7,12,16,20,24,25]
private noncomputable def box127 : List (Fin 30) := [6,7,13,16,17,23,25]
private noncomputable def box128 : List (Fin 30) := [5,7,9,12,17,25,28]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(90,box64),(30,box114),(4350,box113),(90,box115),(870,box116),(1230,box40),(360,box15),(1050,box16),(60,box117),(930,box118),(150,box119),(930,box120),(450,box121),(420,box122),(210,box123),(180,box124),(30,box125),(120,box126),(90,box127),(60,box128)] [] 2730
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box129 : List (Fin 30) := [2,5,6,10,13,25,28]
private noncomputable def pos25 := box129 :: pos23
private noncomputable def neg25 := box129 :: neg12
private noncomputable def mask25 := fullMask 1 box129 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box129 ||| a) eq23
private noncomputable def box130 : List (Fin 30) := [3,12,14,17,19,21,24]
private noncomputable def box131 : List (Fin 30) := [4,7,13,15,19,21,26]
private noncomputable def box132 : List (Fin 30) := [3,9,11,16,20,21,26]
private noncomputable def box133 : List (Fin 30) := [1,10,14,18,21,22,27]
private noncomputable def box134 : List (Fin 30) := [1,8,12,15,21,22,29]
private noncomputable def box135 : List (Fin 30) := [3,8,12,14,20,22,26]
private noncomputable def box136 : List (Fin 30) := [3,9,11,15,19,22,26]
private noncomputable def box137 : List (Fin 30) := [8,11,12,15,20,21,23]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(210,box129),(180,box15),(180,box16),(30,box130),(30,box131),(30,box132),(30,box133),(30,box134),(30,box135),(120,box136),(30,box137)] [] 210
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box138 : List (Fin 30) := [1,3,8,15,17,22,28]
private noncomputable def pos27 := box138 :: pos25
private noncomputable def neg27 := box138 :: neg12
private noncomputable def mask27 := fullMask 1 box138 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box138 ||| a) eq25
private noncomputable def box139 : List (Fin 30) := [2,6,11,12,21,23,29]
private noncomputable def box140 : List (Fin 30) := [2,6,10,16,21,24,27]
private noncomputable def box141 : List (Fin 30) := [5,7,10,13,20,23,26]
private noncomputable def box142 : List (Fin 30) := [5,9,11,16,19,21,24]
private noncomputable def box143 : List (Fin 30) := [2,10,11,14,21,24,26]
private noncomputable def box144 : List (Fin 30) := [5,6,12,14,19,23,26]
private noncomputable def box145 : List (Fin 30) := [5,10,11,16,18,20,25]
private noncomputable def box146 : List (Fin 30) := [2,7,12,16,20,24,26]
private noncomputable def box147 : List (Fin 30) := [4,9,11,12,21,23,26]
private noncomputable def box148 : List (Fin 30) := [2,7,12,14,20,24,27]
private noncomputable def box149 : List (Fin 30) := [6,7,11,14,20,22,25]
private noncomputable def box150 : List (Fin 30) := [5,7,11,14,18,21,27]
private noncomputable def box151 : List (Fin 30) := [2,9,12,14,18,23,27]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(270,box139),(1470,box140),(3780,box138),(270,box15),(360,box16),(3150,box40),(630,box141),(450,box142),(300,box143),(1230,box144),(690,box145),(1080,box146),(270,box147),(120,box148),(210,box149),(1380,box150),(540,box151)] [] 3780
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box152 : List (Fin 30) := [1,4,7,9,16,24,29]
private noncomputable def pos29 := box152 :: pos27
private noncomputable def neg29 := box152 :: neg12
private noncomputable def mask29 := fullMask 1 box152 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box152 ||| a) eq27
private noncomputable def box153 : List (Fin 30) := [3,6,14,15,19,23,26]
private noncomputable def box154 : List (Fin 30) := [5,8,10,14,19,20,27]
private noncomputable def box155 : List (Fin 30) := [3,6,11,16,19,22,27]
private noncomputable def box156 : List (Fin 30) := [3,9,11,14,17,22,27]
private noncomputable def box157 : List (Fin 30) := [3,10,12,17,18,20,26]
private noncomputable def box158 : List (Fin 30) := [4,8,12,15,19,20,26]
private noncomputable def box159 : List (Fin 30) := [5,9,12,15,18,20,25]
private noncomputable def box160 : List (Fin 30) := [3,8,12,15,19,22,25]
private noncomputable def box161 : List (Fin 30) := [5,6,11,15,19,22,26]
private noncomputable def box162 : List (Fin 30) := [5,6,12,14,20,22,26]
private noncomputable def box163 : List (Fin 30) := [2,6,11,14,21,23,28]
private noncomputable def box164 : List (Fin 30) := [3,10,12,13,18,23,26]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(450,box64),(90,box153),(630,box152),(270,box154),(60,box155),(120,box156),(180,box15),(30,box157),(30,box158),(30,box159),(150,box160),(270,box161),(30,box162),(180,box163),(180,box164)] [] 630
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box165 : List (Fin 30) := [2,5,10,13,14,21,28]
private noncomputable def pos31 := box165 :: pos29
private noncomputable def neg31 := box165 :: neg12
private noncomputable def mask31 := fullMask 1 box165 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box165 ||| a) eq29
private noncomputable def box166 : List (Fin 30) := [3,9,10,14,20,22,26]
private noncomputable def box167 : List (Fin 30) := [3,6,9,15,22,25,26]
private noncomputable def box168 : List (Fin 30) := [3,9,11,14,20,22,25]
private noncomputable def box169 : List (Fin 30) := [5,6,11,14,20,22,26]
private noncomputable def box170 : List (Fin 30) := [3,6,10,16,20,24,26]
private noncomputable def box171 : List (Fin 30) := [6,8,9,12,20,25,26]
private noncomputable def box172 : List (Fin 30) := [1,6,10,18,23,26,27]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(30,box166),(210,box165),(180,box15),(210,box16),(60,box167),(90,box168),(30,box169),(30,box170),(30,box171),(30,box172)] [] 210
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box173 : List (Fin 30) := [1,2,15,17,18,22,24]
private noncomputable def pos33 := box173 :: pos31
private noncomputable def neg33 := box173 :: neg12
private noncomputable def mask33 : Nat := unionDigits% 30 1 1 mask17 [3,5,7,10,14,24,26] [1,4,7,15,19,24,26] [1,3,10,14,18,21,27] [2,5,6,10,13,25,28] [1,3,8,15,17,22,28] [1,4,7,9,16,24,29] [2,5,10,13,14,21,28] [1,2,15,17,18,22,24]
private theorem cached33 : fullMask 1 box173 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box173 ||| a) eq31).trans cached33
private noncomputable def box174 : List (Fin 30) := [1,6,8,14,20,28,29]
private noncomputable def box175 : List (Fin 30) := [1,6,8,20,23,25,28]
private noncomputable def box176 : List (Fin 30) := [4,7,10,16,22,23,24]
private noncomputable def box177 : List (Fin 30) := [3,8,10,14,19,23,26]
private noncomputable def box178 : List (Fin 30) := [3,8,11,14,20,22,25]
private noncomputable def box179 : List (Fin 30) := [3,6,11,14,17,23,28]
private noncomputable def box180 : List (Fin 30) := [4,7,10,14,18,21,27]
private noncomputable def box181 : List (Fin 30) := [5,7,10,14,20,21,26]
private noncomputable def box182 : List (Fin 30) := [6,7,9,12,19,23,27]
private noncomputable def box183 : List (Fin 30) := [6,7,10,11,16,27,28]
private noncomputable def box184 : List (Fin 30) := [6,9,10,12,16,21,28]
private noncomputable def box185 : List (Fin 30) := [5,8,11,12,16,23,27]
private noncomputable def box186 : List (Fin 30) := [3,6,8,13,21,24,28]
private noncomputable def box187 : List (Fin 30) := [3,6,7,14,20,26,28]
private noncomputable def box188 : List (Fin 30) := [3,5,6,16,22,27,28]
private noncomputable def box189 : List (Fin 30) := [3,6,9,11,21,23,29]
private noncomputable def box190 : List (Fin 30) := [3,6,10,11,20,26,28]
private noncomputable def box191 : List (Fin 30) := [3,7,9,15,20,21,28]
private noncomputable def box192 : List (Fin 30) := [3,7,11,12,21,23,27]
private noncomputable def box193 : List (Fin 30) := [3,7,10,15,20,21,27]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(1020,box174),(1440,box175),(2460,box64),(1200,box176),(1290,box177),(1170,box178),(34290,box40),(1320,box179),(34290,box173),(1260,box180),(10800,box181),(1050,box182),(390,box183),(6690,box184),(25860,box185),(5970,box186),(13920,box187),(90,box188),(1440,box189),(3420,box190),(30,box191),(3150,box192),(4950,box193)] [] 36750
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box194 : List (Fin 30) := [3,5,7,10,19,23,26]
private noncomputable def pos35 := box194 :: pos33
private noncomputable def neg35 := box194 :: neg12
private noncomputable def mask35 := fullMask 1 box194 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box194 ||| a) eq33
private noncomputable def box195 : List (Fin 30) := [6,9,12,14,16,18,28]
private noncomputable def box196 : List (Fin 30) := [4,10,12,13,18,20,26]
private noncomputable def box197 : List (Fin 30) := [2,8,13,14,16,24,28]
private noncomputable def box198 : List (Fin 30) := [6,10,11,15,17,20,24]
private noncomputable def box199 : List (Fin 30) := [6,9,11,16,17,20,24]
private noncomputable def box200 : List (Fin 30) := [4,9,12,14,15,22,27]
private noncomputable def box201 : List (Fin 30) := [1,9,13,15,20,22,28]
private noncomputable def box202 : List (Fin 30) := [2,10,12,16,19,20,27]
private noncomputable def box203 : List (Fin 30) := [5,11,13,14,16,22,24]
private noncomputable def box204 : List (Fin 30) := [5,8,11,14,16,22,26]
private noncomputable def box205 : List (Fin 30) := [2,6,11,14,18,22,29]
private noncomputable def box206 : List (Fin 30) := [6,8,12,14,15,21,27]
private noncomputable def box207 : List (Fin 30) := [4,8,11,12,16,22,28]
private noncomputable def box208 : List (Fin 30) := [3,6,12,15,16,21,29]
private noncomputable def box209 : List (Fin 30) := [4,8,11,13,16,21,28]
private noncomputable def box210 : List (Fin 30) := [1,11,12,16,21,22,27]
private noncomputable def box211 : List (Fin 30) := [2,6,14,16,19,22,27]
private noncomputable def box212 : List (Fin 30) := [2,6,11,15,21,22,28]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(38670,box64),(1050,box195),(150,box196),(72390,box194),(480,box197),(14940,box198),(7170,box199),(43560,box15),(17130,box16),(15210,box200),(15240,box201),(240,box202),(150,box203),(5370,box204),(16020,box205),(10710,box206),(1440,box207),(5520,box208),(4740,box209),(1980,box210),(39240,box40),(6210,box211),(16290,box212)] [] 77910
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box213 : List (Fin 30) := [1,2,7,15,22,26,28]
private noncomputable def pos37 := box213 :: pos35
private noncomputable def neg37 := box213 :: neg12
private noncomputable def mask37 := fullMask 1 box213 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box213 ||| a) eq35
private noncomputable def box214 : List (Fin 30) := [5,7,11,12,19,21,27]
private noncomputable def box215 : List (Fin 30) := [3,9,12,13,19,21,26]
private noncomputable def box216 : List (Fin 30) := [3,9,11,13,20,21,26]
private noncomputable def box217 : List (Fin 30) := [3,8,10,15,20,21,26]
private noncomputable def box218 : List (Fin 30) := [5,6,11,12,18,24,27]
private noncomputable def box219 : List (Fin 30) := [5,10,13,15,17,19,24]
private noncomputable def box220 : List (Fin 30) := [5,10,12,14,17,19,25]
private noncomputable def box221 : List (Fin 30) := [3,6,10,15,18,23,27]
private noncomputable def box222 : List (Fin 30) := [3,8,12,14,20,23,24]
private noncomputable def box223 : List (Fin 30) := [3,6,11,16,20,23,25]
private noncomputable def box224 : List (Fin 30) := [3,9,12,15,19,21,24]
private noncomputable def box225 : List (Fin 30) := [5,8,11,14,16,21,26]
private noncomputable def box226 : List (Fin 30) := [6,8,10,13,19,21,25]
private noncomputable def box227 : List (Fin 30) := [6,8,11,13,17,21,25]
private noncomputable def box228 : List (Fin 30) := [5,6,11,14,18,21,27]
private noncomputable def box229 : List (Fin 30) := [6,10,11,14,17,20,24]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(120,box214),(90,box215),(180,box216),(90,box217),(690,box16),(1200,box40),(240,box218),(1890,box213),(90,box219),(780,box220),(510,box221),(780,box15),(240,box222),(360,box223),(420,box224),(420,box225),(210,box226),(120,box227),(240,box228),(210,box229)] [(780,box4)] 1890
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box230 : List (Fin 30) := [1,7,11,15,20,24,26]
private noncomputable def pos39 := box230 :: pos37
private noncomputable def neg39 := box230 :: neg12
private noncomputable def mask39 := fullMask 1 box230 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box230 ||| a) eq37
private noncomputable def box231 : List (Fin 30) := [1,5,10,21,22,23,28]
private noncomputable def box232 : List (Fin 30) := [1,5,10,17,19,23,29]
private noncomputable def box233 : List (Fin 30) := [4,6,11,14,17,22,26]
private noncomputable def box234 : List (Fin 30) := [2,5,9,15,21,23,28]
private noncomputable def box235 : List (Fin 30) := [3,8,11,14,20,21,24]
private noncomputable def box236 : List (Fin 30) := [3,5,9,15,20,23,27]
private noncomputable def box237 : List (Fin 30) := [3,7,10,13,19,21,27]
private noncomputable def box238 : List (Fin 30) := [3,8,10,12,17,21,28]
private noncomputable def box239 : List (Fin 30) := [3,6,10,13,17,22,28]
private noncomputable def box240 : List (Fin 30) := [2,6,10,14,20,22,28]
private noncomputable def box241 : List (Fin 30) := [3,6,11,15,19,20,27]
private noncomputable def box242 : List (Fin 30) := [2,6,11,15,20,23,26]
private noncomputable def box243 : List (Fin 30) := [3,6,12,15,18,22,25]
private noncomputable def box244 : List (Fin 30) := [3,5,12,16,19,22,26]
private noncomputable def box245 : List (Fin 30) := [5,8,10,14,16,21,25]
private noncomputable def box246 : List (Fin 30) := [2,5,12,16,19,23,27]
private noncomputable def box247 : List (Fin 30) := [3,8,11,12,16,23,27]
private noncomputable def box248 : List (Fin 30) := [2,8,12,14,19,21,26]
private noncomputable def box249 : List (Fin 30) := [2,8,10,14,19,23,26]
private noncomputable def box250 : List (Fin 30) := [5,6,9,14,18,21,27]
private noncomputable def box251 : List (Fin 30) := [1,5,9,11,22,27,29]
private noncomputable def box252 : List (Fin 30) := [2,8,11,15,18,22,26]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(60,box231),(720,box232),(4890,box64),(6960,box15),(14070,box40),(11610,box16),(1410,box233),(4200,box234),(300,box235),(3480,box236),(300,box237),(630,box238),(7830,box239),(9480,box240),(600,box241),(360,box242),(15180,box230),(2160,box243),(4350,box244),(5970,box245),(2370,box246),(7440,box247),(3180,box248),(1500,box249),(5250,box250),(690,box251),(1110,box252)] [] 27090
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box253 : List (Fin 30) := [1,7,9,15,23,24,27]
private noncomputable def box254 : List (Fin 30) := [1,7,9,14,16,27,28]
private noncomputable def box255 : List (Fin 30) := [1,7,9,13,16,23,29]
private noncomputable def box256 : List (Fin 30) := [1,6,9,19,21,25,26]
private noncomputable def box257 : List (Fin 30) := [2,6,11,12,17,22,28]
private noncomputable def box258 : List (Fin 30) := [2,3,5,18,21,27,28]
private noncomputable def box259 : List (Fin 30) := [1,4,5,14,24,25,29]
private noncomputable def box260 : List (Fin 30) := [2,4,5,16,22,26,28]
private noncomputable def box261 : List (Fin 30) := [2,4,5,18,22,24,28]
private noncomputable def box262 : List (Fin 30) := [0,6,10,18,22,25,27]
private noncomputable def box263 : List (Fin 30) := [0,6,11,14,16,26,29]
private noncomputable def box264 : List (Fin 30) := [0,6,11,16,18,24,29]
private noncomputable def box265 : List (Fin 30) := [0,1,8,19,26,28,29]
private noncomputable def box266 : List (Fin 30) := [7,8,11,15,18,19,20]
private noncomputable def box267 : List (Fin 30) := [3,4,14,17,21,22,23]
private noncomputable def box268 : List (Fin 30) := [3,4,12,15,21,23,24]
private noncomputable def box269 : List (Fin 30) := [3,4,13,14,20,21,26]
private noncomputable def box270 : List (Fin 30) := [2,3,14,20,21,22,25]
private noncomputable def box271 : List (Fin 30) := [3,8,10,12,17,20,26]
private noncomputable def box272 : List (Fin 30) := [3,8,10,14,17,19,24]
private noncomputable def box273 : List (Fin 30) := [2,5,13,15,19,21,26]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(15390,box253),(16200,box254),(7920,box255),(1110,box256),(20520,box257),(1650,box258),(8400,box259),(5130,box260),(5520,box261),(16320,box262),(4530,box263),(7080,box264),(540,box265),(18990,box266),(7950,box267),(9780,box268),(6450,box269),(2640,box270),(17700,box271),(3390,box272),(21090,box40),(14100,box273)] [] 49560
private theorem checked41 : leaf41.checkCount tally 6 475020 mask39 pos39 neg12 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq39 checked41
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg12 := SignCertificate.splitExcludes box230 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg12 := SignCertificate.splitExcludes box213 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg12 := SignCertificate.splitExcludes box194 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg12 := SignCertificate.splitExcludes box173 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg12 := SignCertificate.splitExcludes box165 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg12 := SignCertificate.splitExcludes box152 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg12 := SignCertificate.splitExcludes box138 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg12 := SignCertificate.splitExcludes box129 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg12 := SignCertificate.splitExcludes box113 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg12 := SignCertificate.splitExcludes box102 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg12 := SignCertificate.splitExcludes box94 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos15 neg12 := SignCertificate.splitExcludes box85 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 29 6 pos13 neg12 := SignCertificate.splitExcludes box70 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.splitExcludes box65 (by decide) ok15 ok14
private noncomputable def box274 : List (Fin 30) := [1,2,7,13,17,25,28]
private noncomputable def pos42 := box274 :: pos12
private noncomputable def neg42 := box274 :: neg7
private noncomputable def mask42 := fullMask 1 box274 ||| mask12
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box274 ||| a) eq12
private noncomputable def box275 : List (Fin 30) := [6,9,11,15,21,22,24]
private noncomputable def box276 : List (Fin 30) := [3,6,11,18,22,23,26]
private noncomputable def box277 : List (Fin 30) := [3,6,12,16,20,22,27]
private noncomputable def box278 : List (Fin 30) := [3,9,12,16,20,21,26]
private noncomputable def box279 : List (Fin 30) := [3,5,11,15,21,23,28]
private noncomputable def box280 : List (Fin 30) := [5,9,11,14,18,21,26]
private noncomputable def box281 : List (Fin 30) := [5,10,14,15,20,21,24]
private noncomputable def box282 : List (Fin 30) := [5,6,10,19,21,22,26]
private noncomputable def box283 : List (Fin 30) := [3,6,11,17,21,22,27]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(270,box274),(60,box16),(60,box275),(120,box15),(30,box276),(150,box40),(60,box277),(30,box278),(60,box279),(30,box280),(90,box281),(30,box282),(30,box283)] [(120,box64)] 210
private theorem checked43 : leaf43.checkCount tally 6 475020 mask12 pos12 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos12 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq12 checked43
private noncomputable def box284 : List (Fin 30) := [1,3,10,16,19,21,24]
private noncomputable def pos44 := box284 :: pos42
private noncomputable def neg44 := box284 :: neg7
private noncomputable def mask44 : Nat := unionDigits% 30 1 1 seedMask [2,8,10,11,13,16,23] [1,5,8,12,19,22,26] [2,6,10,13,15,21,22] [2,5,11,14,16,20,22] [1,5,9,11,15,25,26] [0,2,13,17,21,25,28] [1,2,7,13,17,25,28] [1,3,10,16,19,21,24]
private theorem cached44 : fullMask 1 box284 ||| mask42 = mask44 := by decide +kernel
private theorem eq44 : fullUnion 1 pos44 = mask44 := (congrArg (fun a => fullMask 1 box284 ||| a) eq42).trans cached44
private noncomputable def box285 : List (Fin 30) := [6,9,12,13,15,23,27]
private noncomputable def box286 : List (Fin 30) := [2,7,9,13,22,27,28]
private noncomputable def box287 : List (Fin 30) := [2,8,11,14,20,23,28]
private noncomputable def box288 : List (Fin 30) := [6,8,12,14,15,21,28]
private noncomputable def box289 : List (Fin 30) := [5,8,12,13,15,26,27]
private noncomputable def box290 : List (Fin 30) := [4,7,10,12,18,23,28]
private noncomputable def box291 : List (Fin 30) := [4,8,9,14,18,23,27]
private noncomputable def box292 : List (Fin 30) := [5,6,12,14,17,23,27]
private noncomputable def box293 : List (Fin 30) := [2,6,9,15,23,25,28]
private noncomputable def box294 : List (Fin 30) := [2,6,11,15,22,26,27]
private noncomputable def box295 : List (Fin 30) := [6,7,11,14,18,22,26]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(120,box16),(270,box284),(30,box285),(30,box286),(90,box40),(60,box287),(60,box288),(60,box289),(30,box290),(30,box291),(30,box292),(30,box293),(30,box294),(30,box295)] [] 210
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box296 : List (Fin 30) := [3,6,8,13,16,19,21]
private noncomputable def pos46 := box296 :: pos44
private noncomputable def neg46 := box296 :: neg7
private noncomputable def mask46 := fullMask 1 box296 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box296 ||| a) eq44
private noncomputable def box297 : List (Fin 30) := [2,5,11,14,22,26,28]
private noncomputable def box298 : List (Fin 30) := [2,7,10,14,22,24,28]
private noncomputable def box299 : List (Fin 30) := [2,7,11,15,22,24,27]
private noncomputable def box300 : List (Fin 30) := [1,6,11,18,23,26,28]
private noncomputable def box301 : List (Fin 30) := [1,5,12,22,23,26,28]
private noncomputable def box302 : List (Fin 30) := [5,7,10,12,23,25,26]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(30,box16),(240,box296),(120,box297),(150,box15),(180,box40),(30,box298),(60,box299),(30,box300),(30,box301),(30,box302)] [] 210
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box303 : List (Fin 30) := [1,6,9,10,16,19,28]
private noncomputable def pos48 := box303 :: pos46
private noncomputable def neg48 := box303 :: neg7
private noncomputable def mask48 := fullMask 1 box303 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box303 ||| a) eq46
private noncomputable def box304 : List (Fin 30) := [3,5,12,19,22,24,26]
private noncomputable def box305 : List (Fin 30) := [2,5,15,19,22,23,27]
private noncomputable def box306 : List (Fin 30) := [3,5,12,14,22,25,27]
private noncomputable def box307 : List (Fin 30) := [2,8,13,15,22,24,26]
private noncomputable def box308 : List (Fin 30) := [2,10,13,15,21,23,26]
private noncomputable def box309 : List (Fin 30) := [3,8,12,15,20,22,26]
private noncomputable def box310 : List (Fin 30) := [3,8,13,14,21,22,26]
private noncomputable def box311 : List (Fin 30) := [5,8,13,14,20,21,25]
private noncomputable def box312 : List (Fin 30) := [2,7,12,15,20,24,27]
private noncomputable def box313 : List (Fin 30) := [3,7,12,15,20,23,26]
private noncomputable def box314 : List (Fin 30) := [3,8,11,14,21,23,26]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(660,box16),(960,box303),(30,box304),(150,box305),(420,box306),(120,box307),(300,box308),(180,box40),(90,box309),(30,box310),(120,box15),(240,box311),(150,box312),(30,box313),(240,box314)] [(120,box0)] 840
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box315 : List (Fin 30) := [1,5,10,13,15,21,28]
private noncomputable def pos50 := box315 :: pos48
private noncomputable def neg50 := box315 :: neg7
private noncomputable def mask50 := fullMask 1 box315 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box315 ||| a) eq48
private noncomputable def box316 : List (Fin 30) := [3,7,9,16,20,23,27]
private noncomputable def box317 : List (Fin 30) := [3,9,12,16,19,23,25]
private noncomputable def box318 : List (Fin 30) := [3,8,12,17,19,23,25]
private noncomputable def box319 : List (Fin 30) := [3,6,11,14,20,24,27]
private noncomputable def box320 : List (Fin 30) := [2,6,11,17,20,25,27]
private noncomputable def box321 : List (Fin 30) := [3,8,10,16,20,23,26]
private noncomputable def box322 : List (Fin 30) := [2,8,12,18,20,23,26]
private noncomputable def box323 : List (Fin 30) := [2,8,11,20,21,23,26]
private noncomputable def box324 : List (Fin 30) := [3,9,12,14,20,22,26]
private noncomputable def box325 : List (Fin 30) := [2,6,12,19,22,25,26]
private noncomputable def box326 : List (Fin 30) := [3,6,9,17,19,25,27]
private noncomputable def box327 : List (Fin 30) := [6,8,11,14,18,22,25]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(510,box16),(120,box316),(930,box315),(60,box317),(30,box318),(30,box319),(30,box320),(60,box321),(30,box322),(120,box323),(300,box15),(180,box324),(120,box40),(240,box325),(150,box326),(90,box327)] [(210,box9),(90,box64)] 630
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box328 : List (Fin 30) := [3,5,7,10,14,17,28]
private noncomputable def pos52 := box328 :: pos50
private noncomputable def neg52 := box328 :: neg7
private noncomputable def mask52 := fullMask 1 box328 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box328 ||| a) eq50
private noncomputable def box329 : List (Fin 30) := [2,10,15,18,21,22,25]
private noncomputable def box330 : List (Fin 30) := [5,6,10,16,21,22,26]
private noncomputable def box331 : List (Fin 30) := [2,6,13,18,19,24,27]
private noncomputable def box332 : List (Fin 30) := [2,6,12,20,22,24,26]
private noncomputable def box333 : List (Fin 30) := [2,9,11,15,22,24,26]
private noncomputable def box334 : List (Fin 30) := [2,6,14,20,22,23,26]
private noncomputable def box335 : List (Fin 30) := [1,11,15,20,21,24,26]
private noncomputable def box336 : List (Fin 30) := [6,10,11,15,20,21,24]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(210,box328),(30,box16),(60,box329),(30,box330),(180,box40),(180,box15),(30,box331),(30,box332),(30,box333),(60,box334),(30,box335),(30,box336)] [] 210
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box337 : List (Fin 30) := [3,6,7,11,17,21,24]
private noncomputable def pos54 := box337 :: pos52
private noncomputable def neg54 := box337 :: neg7
private noncomputable def mask54 := fullMask 1 box337 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box337 ||| a) eq52
private noncomputable def box338 : List (Fin 30) := [2,7,13,18,20,21,28]
private noncomputable def box339 : List (Fin 30) := [1,6,15,18,22,24,28]
private noncomputable def box340 : List (Fin 30) := [3,5,12,14,20,26,27]
private noncomputable def box341 : List (Fin 30) := [2,5,10,14,22,26,28]
private noncomputable def box342 : List (Fin 30) := [2,11,13,16,19,22,26]
private noncomputable def box343 : List (Fin 30) := [4,9,12,15,18,20,26]
private noncomputable def box344 : List (Fin 30) := [5,10,13,14,18,20,25]
private noncomputable def box345 : List (Fin 30) := [1,9,14,15,19,26,28]
private noncomputable def box346 : List (Fin 30) := [2,9,13,15,19,22,27]
private noncomputable def box347 : List (Fin 30) := [2,5,13,15,20,22,29]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(30,box338),(30,box339),(30,box340),(420,box341),(600,box337),(630,box15),(30,box342),(90,box343),(90,box344),(60,box345),(540,box40),(60,box346),(90,box347)] [] 630
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box348 : List (Fin 30) := [2,5,7,11,17,24,26]
private noncomputable def pos56 := box348 :: pos54
private noncomputable def neg56 := box348 :: neg7
private noncomputable def mask56 := fullMask 1 box348 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box348 ||| a) eq54
private noncomputable def box349 : List (Fin 30) := [3,9,11,14,19,21,27]
private noncomputable def box350 : List (Fin 30) := [3,6,13,15,20,21,28]
private noncomputable def box351 : List (Fin 30) := [6,10,13,15,19,22,23]
private noncomputable def box352 : List (Fin 30) := [1,10,14,17,21,22,28]
private noncomputable def box353 : List (Fin 30) := [1,10,12,16,19,22,29]
private noncomputable def box354 : List (Fin 30) := [3,8,13,15,21,22,25]
private noncomputable def box355 : List (Fin 30) := [4,7,10,14,21,22,26]
private noncomputable def box356 : List (Fin 30) := [6,10,12,16,20,21,23]
private noncomputable def box357 : List (Fin 30) := [5,10,13,14,15,21,27]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(180,box111),(420,box348),(360,box15),(390,box40),(30,box349),(150,box350),(30,box351),(90,box352),(30,box353),(60,box354),(30,box355),(30,box356),(30,box357)] [(30,box4)] 420
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box358 : List (Fin 30) := [1,2,4,10,14,28,29]
private noncomputable def pos58 := box358 :: pos56
private noncomputable def neg58 := box358 :: neg7
private noncomputable def mask58 := fullMask 1 box358 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box358 ||| a) eq56
private noncomputable def box359 : List (Fin 30) := [5,9,11,13,20,21,25]
private noncomputable def box360 : List (Fin 30) := [3,6,15,17,19,22,26]
private noncomputable def box361 : List (Fin 30) := [6,7,9,17,21,22,25]
private noncomputable def box362 : List (Fin 30) := [5,7,11,15,18,22,25]
private noncomputable def box363 : List (Fin 30) := [5,7,11,16,19,21,25]
private noncomputable def box364 : List (Fin 30) := [3,7,12,15,20,22,26]
private noncomputable def box365 : List (Fin 30) := [6,7,11,17,19,22,24]
private noncomputable def box366 : List (Fin 30) := [3,6,13,15,20,23,26]
private noncomputable def box367 : List (Fin 30) := [5,9,12,15,17,22,24]
private noncomputable def box368 : List (Fin 30) := [5,6,10,17,20,24,25]
private noncomputable def box369 : List (Fin 30) := [3,7,9,19,21,23,26]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(210,box358),(90,box359),(60,box360),(210,box15),(30,box361),(30,box362),(30,box363),(30,box364),(30,box365),(60,box366),(30,box367),(30,box368),(60,box369)] [] 210
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box370 : List (Fin 30) := [1,4,7,10,15,20,29]
private noncomputable def pos60 := box370 :: pos58
private noncomputable def neg60 := box370 :: neg7
private noncomputable def mask60 : Nat := unionDigits% 30 1 1 mask44 [3,6,8,13,16,19,21] [1,6,9,10,16,19,28] [1,5,10,13,15,21,28] [3,5,7,10,14,17,28] [3,6,7,11,17,21,24] [2,5,7,11,17,24,26] [1,2,4,10,14,28,29] [1,4,7,10,15,20,29]
private theorem cached60 : fullMask 1 box370 ||| mask58 = mask60 := by decide +kernel
private theorem eq60 : fullUnion 1 pos60 = mask60 := (congrArg (fun a => fullMask 1 box370 ||| a) eq58).trans cached60
private noncomputable def box371 : List (Fin 30) := [5,8,11,13,17,22,26]
private noncomputable def box372 : List (Fin 30) := [2,6,9,13,22,26,28]
private noncomputable def box373 : List (Fin 30) := [2,5,14,19,21,25,26]
private noncomputable def box374 : List (Fin 30) := [3,6,13,17,20,24,25]
private noncomputable def box375 : List (Fin 30) := [2,6,11,15,19,24,28]
private noncomputable def box376 : List (Fin 30) := [2,9,11,14,19,22,28]
private noncomputable def box377 : List (Fin 30) := [3,9,11,15,19,21,26]
private noncomputable def box378 : List (Fin 30) := [3,6,11,15,21,24,26]
private noncomputable def box379 : List (Fin 30) := [3,5,9,14,22,24,28]
private noncomputable def box380 : List (Fin 30) := [5,6,11,14,21,24,25]
private noncomputable def box381 : List (Fin 30) := [3,10,13,14,19,22,25]
private noncomputable def box382 : List (Fin 30) := [3,5,11,13,19,26,28]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(90,box371),(420,box370),(420,box15),(90,box372),(150,box373),(180,box374),(90,box375),(90,box376),(30,box377),(30,box378),(120,box379),(30,box380),(30,box381),(30,box382)] [] 420
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box383 : List (Fin 30) := [1,6,7,16,18,22,26]
private noncomputable def pos62 := box383 :: pos60
private noncomputable def neg62 := box383 :: neg7
private noncomputable def mask62 := fullMask 1 box383 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box383 ||| a) eq60
private noncomputable def box384 : List (Fin 30) := [3,9,12,15,20,21,25]
private noncomputable def box385 : List (Fin 30) := [2,9,11,14,18,22,28]
private noncomputable def box386 : List (Fin 30) := [2,8,12,14,17,24,28]
private noncomputable def box387 : List (Fin 30) := [2,5,11,15,21,24,28]
private noncomputable def box388 : List (Fin 30) := [5,8,11,12,17,21,27]
private noncomputable def box389 : List (Fin 30) := [3,9,11,12,19,23,27]
private noncomputable def box390 : List (Fin 30) := [3,8,13,14,17,20,28]
private noncomputable def box391 : List (Fin 30) := [3,9,10,14,17,23,27]
private noncomputable def box392 : List (Fin 30) := [3,7,12,14,17,23,27]
private noncomputable def box393 : List (Fin 30) := [5,8,11,12,15,22,28]
private noncomputable def box394 : List (Fin 30) := [3,5,12,15,20,23,27]
private noncomputable def box395 : List (Fin 30) := [3,8,10,14,20,23,26]
private noncomputable def box396 : List (Fin 30) := [5,8,11,15,19,21,24]
private noncomputable def box397 : List (Fin 30) := [2,10,12,15,19,21,27]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(1050,box40),(120,box15),(120,box384),(1110,box383),(30,box385),(300,box386),(570,box387),(90,box388),(150,box389),(120,box390),(270,box391),(90,box392),(30,box393),(180,box394),(120,box395),(180,box396),(90,box397)] [(120,box4)] 1050
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box398 : List (Fin 30) := [1,3,5,17,20,23,28]
private noncomputable def pos64 := box398 :: pos62
private noncomputable def neg64 := box398 :: neg7
private noncomputable def mask64 := fullMask 1 box398 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box398 ||| a) eq62
private noncomputable def box399 : List (Fin 30) := [8,10,11,13,16,21,25]
private noncomputable def box400 : List (Fin 30) := [5,7,9,14,18,21,27]
private noncomputable def box401 : List (Fin 30) := [5,9,11,13,15,21,27]
private noncomputable def box402 : List (Fin 30) := [6,9,12,14,15,21,26]
private noncomputable def box403 : List (Fin 30) := [2,7,12,15,21,22,27]
private noncomputable def box404 : List (Fin 30) := [5,8,10,12,15,25,27]
private noncomputable def box405 : List (Fin 30) := [6,7,11,14,16,22,26]
private noncomputable def box406 : List (Fin 30) := [2,8,9,15,21,24,27]
private noncomputable def box407 : List (Fin 30) := [6,9,10,15,18,19,26]
private noncomputable def box408 : List (Fin 30) := [2,9,10,14,18,26,27]
private noncomputable def box409 : List (Fin 30) := [2,8,10,12,19,23,29]
private noncomputable def box410 : List (Fin 30) := [2,8,11,14,19,24,27]
private noncomputable def box411 : List (Fin 30) := [7,8,10,13,16,22,26]
private noncomputable def box412 : List (Fin 30) := [6,10,12,14,16,22,24]
private noncomputable def box413 : List (Fin 30) := [2,10,12,16,18,23,26]
private noncomputable def box414 : List (Fin 30) := [2,10,12,15,18,24,26]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(1080,box398),(300,box16),(270,box399),(720,box40),(60,box15),(30,box400),(60,box401),(150,box402),(420,box403),(90,box404),(510,box405),(120,box406),(90,box407),(60,box408),(30,box409),(210,box410),(30,box411),(90,box412),(90,box413),(120,box414)] [(30,box64)] 1050
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box415 : List (Fin 30) := [2,5,9,13,19,22,25]
private noncomputable def pos66 := box415 :: pos64
private noncomputable def neg66 := box415 :: neg7
private noncomputable def mask66 := fullMask 1 box415 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box415 ||| a) eq64
private noncomputable def box416 : List (Fin 30) := [1,6,11,16,20,24,29]
private noncomputable def box417 : List (Fin 30) := [1,6,12,15,21,27,28]
private noncomputable def box418 : List (Fin 30) := [3,6,12,14,19,21,28]
private noncomputable def box419 : List (Fin 30) := [6,8,12,14,15,21,26]
private noncomputable def box420 : List (Fin 30) := [3,8,11,13,17,21,28]
private noncomputable def box421 : List (Fin 30) := [3,7,11,15,16,24,27]
private noncomputable def box422 : List (Fin 30) := [3,6,11,14,16,25,28]
private noncomputable def box423 : List (Fin 30) := [3,6,10,12,16,25,29]
private noncomputable def box424 : List (Fin 30) := [4,8,10,14,16,21,27]
private noncomputable def box425 : List (Fin 30) := [6,9,11,14,15,21,26]
private noncomputable def box426 : List (Fin 30) := [1,9,11,16,20,24,28]
private noncomputable def box427 : List (Fin 30) := [3,10,11,12,17,22,28]
private noncomputable def box428 : List (Fin 30) := [1,7,11,15,21,26,28]
private noncomputable def box429 : List (Fin 30) := [1,10,12,15,21,23,28]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(150,box416),(630,box417),(1740,box16),(570,box40),(1350,box15),(3540,box415),(60,box418),(120,box419),(840,box420),(330,box421),(270,box422),(60,box423),(210,box424),(210,box425),(150,box426),(120,box427),(450,box428),(180,box429)] [(180,box64)] 2520
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def pos68 := box213 :: pos66
private noncomputable def neg68 := box213 :: neg7
private noncomputable def mask68 := fullMask 1 box213 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box213 ||| a) eq66
private noncomputable def box430 : List (Fin 30) := [3,8,11,13,17,22,27]
private noncomputable def box431 : List (Fin 30) := [3,7,11,12,20,23,27]
private noncomputable def box432 : List (Fin 30) := [5,6,11,17,20,21,25]
private noncomputable def box433 : List (Fin 30) := [5,6,11,15,18,21,26]
private noncomputable def box434 : List (Fin 30) := [3,10,12,15,19,22,24]
private noncomputable def box435 : List (Fin 30) := [3,11,13,19,20,21,23]
private noncomputable def box436 : List (Fin 30) := [3,8,13,17,20,21,24]
private noncomputable def box437 : List (Fin 30) := [5,8,10,12,18,20,27]
private noncomputable def box438 : List (Fin 30) := [3,8,12,16,18,20,26]
private noncomputable def box439 : List (Fin 30) := [6,9,10,13,17,21,25]
private noncomputable def box440 : List (Fin 30) := [3,10,12,14,19,21,25]
private noncomputable def box441 : List (Fin 30) := [5,6,10,14,16,23,27]
private noncomputable def box442 : List (Fin 30) := [3,6,12,14,20,24,26]
private noncomputable def box443 : List (Fin 30) := [6,10,12,14,16,20,24]
private noncomputable def box444 : List (Fin 30) := [5,9,12,14,17,20,24]
private noncomputable def box445 : List (Fin 30) := [3,9,11,16,19,21,25]
private noncomputable def box446 : List (Fin 30) := [5,8,11,15,18,20,24]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(6870,box40),(1980,box430),(1590,box431),(10920,box213),(1470,box432),(2400,box433),(300,box434),(3870,box15),(4050,box16),(270,box435),(330,box436),(570,box437),(450,box438),(1470,box439),(3720,box440),(2910,box441),(1020,box442),(1650,box443),(1620,box444),(1260,box445),(1950,box446)] [(3870,box4)] 10920
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box447 : List (Fin 30) := [3,8,10,12,16,20,23]
private noncomputable def pos70 := box447 :: pos68
private noncomputable def neg70 := box447 :: neg7
private noncomputable def mask70 := fullMask 1 box447 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box447 ||| a) eq68
private noncomputable def box448 : List (Fin 30) := [1,6,9,17,22,26,28]
private noncomputable def box449 : List (Fin 30) := [1,5,11,15,22,27,28]
private noncomputable def box450 : List (Fin 30) := [2,9,11,14,19,24,26]
private noncomputable def box451 : List (Fin 30) := [2,6,14,15,18,22,28]
private noncomputable def box452 : List (Fin 30) := [2,5,11,15,21,25,27]
private noncomputable def box453 : List (Fin 30) := [2,5,13,17,19,24,27]
private noncomputable def box454 : List (Fin 30) := [5,6,9,14,19,21,27]
private noncomputable def box455 : List (Fin 30) := [2,7,9,13,19,26,28]
private noncomputable def box456 : List (Fin 30) := [5,7,11,14,15,22,26]
private noncomputable def box457 : List (Fin 30) := [1,6,12,15,21,25,28]
private noncomputable def box458 : List (Fin 30) := [1,6,11,19,21,25,27]
private noncomputable def box459 : List (Fin 30) := [1,6,12,14,22,26,28]
private noncomputable def box460 : List (Fin 30) := [1,5,9,20,22,26,28]
private noncomputable def box461 : List (Fin 30) := [1,5,14,17,22,25,27]
private noncomputable def box462 : List (Fin 30) := [2,9,13,14,18,21,27]
private noncomputable def box463 : List (Fin 30) := [2,6,13,15,19,23,27]
private noncomputable def box464 : List (Fin 30) := [2,5,10,15,19,26,28]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(60,box448),(300,box16),(420,box447),(30,box449),(60,box450),(60,box451),(120,box452),(120,box40),(30,box453),(30,box454),(30,box455),(90,box456),(60,box457),(90,box458),(90,box459),(60,box460),(30,box461),(60,box462),(30,box463),(30,box464)] [] 420
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box465 : List (Fin 30) := [2,7,11,14,17,20,26]
private noncomputable def pos72 := box465 :: pos70
private noncomputable def neg72 := box465 :: neg7
private noncomputable def mask72 := fullMask 1 box465 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box465 ||| a) eq70
private noncomputable def box466 : List (Fin 30) := [1,5,12,16,22,24,28]
private noncomputable def box467 : List (Fin 30) := [3,8,10,13,19,21,27]
private noncomputable def box468 : List (Fin 30) := [3,8,10,15,20,22,25]
private noncomputable def box469 : List (Fin 30) := [2,6,10,15,18,23,28]
private noncomputable def box470 : List (Fin 30) := [5,6,9,14,16,22,27]
private noncomputable def box471 : List (Fin 30) := [5,6,10,12,16,23,27]
private noncomputable def box472 : List (Fin 30) := [3,6,9,15,22,23,26]
private noncomputable def box473 : List (Fin 30) := [3,5,9,14,19,23,28]
private noncomputable def box474 : List (Fin 30) := [5,6,9,15,19,21,26]
private noncomputable def box475 : List (Fin 30) := [3,5,8,15,21,24,27]
private noncomputable def box476 : List (Fin 30) := [3,5,9,13,21,23,28]
private noncomputable def box477 : List (Fin 30) := [3,6,8,15,20,23,27]
private noncomputable def box478 : List (Fin 30) := [1,6,10,15,22,25,28]
private noncomputable def box479 : List (Fin 30) := [1,9,12,15,19,22,28]
private noncomputable def box480 : List (Fin 30) := [3,6,11,15,18,21,27]
private noncomputable def box481 : List (Fin 30) := [3,6,12,15,16,21,28]
private noncomputable def box482 : List (Fin 30) := [1,6,10,18,21,24,28]
private noncomputable def box483 : List (Fin 30) := [5,8,10,13,19,22,24]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(540,box466),(1050,box40),(450,box15),(210,box16),(30,box467),(270,box468),(60,box469),(1200,box465),(30,box470),(180,box471),(150,box472),(90,box473),(60,box474),(180,box475),(90,box476),(240,box477),(90,box478),(90,box479),(150,box480),(60,box481),(240,box482),(90,box483)] [(150,box4)] 1260
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box484 : List (Fin 30) := [4,6,9,13,15,21,28]
private noncomputable def box485 : List (Fin 30) := [3,7,11,15,18,21,26]
private noncomputable def box486 : List (Fin 30) := [3,6,11,15,20,21,26]
private noncomputable def box487 : List (Fin 30) := [2,8,11,14,16,22,28]
private noncomputable def box488 : List (Fin 30) := [2,6,12,13,20,23,27]
private noncomputable def box489 : List (Fin 30) := [1,9,12,16,21,23,25]
private noncomputable def box490 : List (Fin 30) := [5,8,11,13,15,20,25]
private noncomputable def box491 : List (Fin 30) := [4,7,10,13,17,22,25]
private noncomputable def box492 : List (Fin 30) := [5,7,10,14,17,20,25]
private noncomputable def box493 : List (Fin 30) := [2,5,11,15,19,22,28]
private noncomputable def box494 : List (Fin 30) := [1,5,9,14,22,26,28]
private noncomputable def box495 : List (Fin 30) := [2,6,8,12,21,24,28]
private noncomputable def box496 : List (Fin 30) := [2,6,10,14,19,24,27]
private noncomputable def box497 : List (Fin 30) := [3,7,9,13,15,23,28]
private noncomputable def box498 : List (Fin 30) := [1,3,10,12,22,26,29]
private noncomputable def box499 : List (Fin 30) := [3,5,8,13,19,23,28]
private noncomputable def box500 : List (Fin 30) := [3,5,9,14,19,23,27]
private noncomputable def box501 : List (Fin 30) := [3,6,10,15,17,22,27]
private noncomputable def box502 : List (Fin 30) := [1,8,15,16,19,22,26]
private noncomputable def box503 : List (Fin 30) := [1,9,12,15,17,22,28]
private noncomputable def box504 : List (Fin 30) := [2,3,11,16,20,25,28]
private noncomputable def box505 : List (Fin 30) := [1,9,13,16,18,21,27]
private noncomputable def box506 : List (Fin 30) := [1,10,12,15,21,22,26]
private noncomputable def box507 : List (Fin 30) := [1,7,11,16,21,23,27]
private noncomputable def box508 : List (Fin 30) := [2,6,11,16,20,23,26]
private noncomputable def box509 : List (Fin 30) := [5,7,9,12,16,20,27]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(7950,box16),(240,box484),(360,box485),(3480,box486),(2550,box487),(780,box488),(1140,box489),(4500,box40),(3630,box15),(2280,box490),(960,box491),(3090,box492),(810,box493),(2370,box494),(2490,box495),(3210,box496),(720,box497),(1200,box498),(2460,box499),(2430,box500),(1320,box501),(240,box502),(330,box503),(1680,box504),(1710,box505),(3870,box506),(360,box507),(2130,box508),(210,box509)] [] 13650
private theorem checked74 : leaf74.checkCount tally 6 475020 mask72 pos72 neg7 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq72 checked74
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg7 := SignCertificate.splitExcludes box465 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg7 := SignCertificate.splitExcludes box447 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg7 := SignCertificate.splitExcludes box213 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg7 := SignCertificate.splitExcludes box415 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg7 := SignCertificate.splitExcludes box398 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg7 := SignCertificate.splitExcludes box383 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg7 := SignCertificate.splitExcludes box370 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg7 := SignCertificate.splitExcludes box358 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg7 := SignCertificate.splitExcludes box348 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg7 := SignCertificate.splitExcludes box337 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg7 := SignCertificate.splitExcludes box328 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg7 := SignCertificate.splitExcludes box315 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg7 := SignCertificate.splitExcludes box303 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg7 := SignCertificate.splitExcludes box296 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg7 := SignCertificate.splitExcludes box284 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos12 neg7 := SignCertificate.splitExcludes box274 (by decide) ok44 ok43
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg7 := SignCertificate.splitExcludes box64 (by decide) ok42 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg7 := SignCertificate.splitExcludes box51 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.splitExcludes box41 (by decide) ok10 ok9
private noncomputable def box510 : List (Fin 30) := [0,2,15,18,22,25,26]
private noncomputable def pos75 := box510 :: pos7
private noncomputable def neg75 := box510 :: neg0
private noncomputable def mask75 := fullMask 1 box510 ||| mask7
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box510 ||| a) eq7
private noncomputable def box511 : List (Fin 30) := [3,6,10,11,14,20,27]
private noncomputable def pos76 := box511 :: pos7
private noncomputable def neg76 := box511 :: neg75
private noncomputable def mask76 := fullMask 1 box511 ||| mask7
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box511 ||| a) eq7
private noncomputable def box512 : List (Fin 30) := [2,9,13,16,20,23,26]
private noncomputable def box513 : List (Fin 30) := [5,8,9,13,20,21,28]
private noncomputable def box514 : List (Fin 30) := [5,8,9,13,16,24,28]
private noncomputable def box515 : List (Fin 30) := [5,9,13,15,18,23,24]
private noncomputable def box516 : List (Fin 30) := [8,9,10,13,21,23,25]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(180,box510),(210,box16),(300,box511),(30,box512),(120,box15),(30,box513),(60,box514),(30,box515),(30,box516)] [(90,box0)] 210
private theorem checked77 : leaf77.checkCount tally 6 475020 mask7 pos7 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos7 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq7 checked77
private noncomputable def box517 : List (Fin 30) := [1,5,8,12,17,21,28]
private noncomputable def pos78 := box517 :: pos76
private noncomputable def neg78 := box517 :: neg75
private noncomputable def mask78 := fullMask 1 box517 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box517 ||| a) eq76
private noncomputable def box518 : List (Fin 30) := [2,7,13,16,18,24,27]
private noncomputable def box519 : List (Fin 30) := [4,10,11,15,20,23,24]
private noncomputable def box520 : List (Fin 30) := [4,6,11,14,16,22,29]
private noncomputable def box521 : List (Fin 30) := [4,7,9,13,16,23,29]
private noncomputable def box522 : List (Fin 30) := [6,10,12,14,16,20,27]
private noncomputable def box523 : List (Fin 30) := [3,9,12,14,16,25,27]
private noncomputable def box524 : List (Fin 30) := [4,6,11,16,19,23,26]
private noncomputable def box525 : List (Fin 30) := [3,9,11,13,20,24,26]
private noncomputable def box526 : List (Fin 30) := [6,10,11,15,16,23,25]
private noncomputable def box527 : List (Fin 30) := [3,9,11,15,16,25,27]
private noncomputable def box528 : List (Fin 30) := [3,6,10,16,20,23,27]
private noncomputable def box529 : List (Fin 30) := [3,7,10,14,20,23,27]
private noncomputable def box530 : List (Fin 30) := [3,6,13,15,20,24,26]
private noncomputable def box531 : List (Fin 30) := [3,7,13,14,19,24,26]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(30,box518),(870,box510),(60,box519),(2040,box517),(510,box520),(90,box521),(780,box16),(300,box15),(240,box522),(150,box523),(30,box524),(420,box525),(360,box526),(90,box527),(150,box528),(510,box529),(90,box530),(60,box531)] [(480,box9)] 1470
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def pos80 := box129 :: pos78
private noncomputable def neg80 := box129 :: neg75
private noncomputable def mask80 := fullMask 1 box129 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box129 ||| a) eq78
private noncomputable def box532 : List (Fin 30) := [3,8,11,15,20,22,26]
private noncomputable def box533 : List (Fin 30) := [6,9,11,17,21,22,23]
private noncomputable def box534 : List (Fin 30) := [3,10,13,14,20,21,26]
private noncomputable def box535 : List (Fin 30) := [1,10,13,15,21,22,29]
private noncomputable def box536 : List (Fin 30) := [1,11,14,20,21,22,27]
private noncomputable def box537 : List (Fin 30) := [4,8,12,16,20,22,24]
private noncomputable def box538 : List (Fin 30) := [3,9,12,15,19,21,26]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(210,box129),(180,box16),(180,box15),(90,box532),(30,box533),(30,box534),(30,box535),(30,box536),(30,box537),(90,box538)] [] 210
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box539 : List (Fin 30) := [5,7,9,11,14,19,23]
private noncomputable def pos82 := box539 :: pos80
private noncomputable def neg82 := box539 :: neg75
private noncomputable def mask82 : Nat := unionDigits% 30 1 1 seedMask [2,8,10,11,13,16,23] [1,5,8,12,19,22,26] [2,6,10,13,15,21,22] [0,4,9,13,19,25,29] [3,6,10,11,14,20,27] [1,5,8,12,17,21,28] [2,5,6,10,13,25,28] [5,7,9,11,14,19,23]
private theorem cached82 : fullMask 1 box539 ||| mask80 = mask82 := by decide +kernel
private theorem eq82 : fullUnion 1 pos82 = mask82 := (congrArg (fun a => fullMask 1 box539 ||| a) eq80).trans cached82
private noncomputable def box540 : List (Fin 30) := [1,4,11,16,21,27,29]
private noncomputable def box541 : List (Fin 30) := [1,3,13,17,21,28,29]
private noncomputable def box542 : List (Fin 30) := [2,6,10,13,21,26,28]
private noncomputable def box543 : List (Fin 30) := [3,8,10,13,16,26,28]
private noncomputable def box544 : List (Fin 30) := [1,4,13,19,21,27,28]
private noncomputable def box545 : List (Fin 30) := [3,4,12,16,19,25,28]
private noncomputable def box546 : List (Fin 30) := [3,6,11,13,20,25,27]
private noncomputable def box547 : List (Fin 30) := [1,6,12,16,21,26,28]
private noncomputable def box548 : List (Fin 30) := [3,9,12,15,17,21,27]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(600,box510),(870,box539),(120,box540),(90,box541),(420,box16),(30,box542),(210,box543),(60,box544),(30,box545),(180,box546),(30,box112),(180,box547),(90,box548)] [(210,box4)] 630
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box549 : List (Fin 30) := [1,8,11,14,16,21,25]
private noncomputable def pos84 := box549 :: pos82
private noncomputable def neg84 := box549 :: neg75
private noncomputable def mask84 := fullMask 1 box549 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box549 ||| a) eq82
private noncomputable def box550 : List (Fin 30) := [2,6,11,19,20,24,26]
private noncomputable def box551 : List (Fin 30) := [3,6,11,16,21,22,26]
private noncomputable def box552 : List (Fin 30) := [3,7,10,13,20,23,27]
private noncomputable def box553 : List (Fin 30) := [5,6,9,13,20,22,28]
private noncomputable def box554 : List (Fin 30) := [5,6,10,13,18,22,28]
private noncomputable def box555 : List (Fin 30) := [4,6,10,13,20,23,27]
private noncomputable def box556 : List (Fin 30) := [3,5,11,15,20,23,27]
private noncomputable def box557 : List (Fin 30) := [2,5,9,12,20,27,29]
private noncomputable def box558 : List (Fin 30) := [4,6,9,13,19,25,27]
private noncomputable def box559 : List (Fin 30) := [3,6,9,15,19,23,28]
private noncomputable def box560 : List (Fin 30) := [3,6,9,12,21,25,28]
private noncomputable def box561 : List (Fin 30) := [5,8,10,12,19,22,27]
private noncomputable def box562 : List (Fin 30) := [2,5,10,18,21,24,27]
private noncomputable def box563 : List (Fin 30) := [4,7,9,12,19,23,28]
private noncomputable def box564 : List (Fin 30) := [3,5,10,15,19,23,28]
private noncomputable def box565 : List (Fin 30) := [3,5,12,13,19,24,28]
private noncomputable def box566 : List (Fin 30) := [3,6,12,13,18,23,28]
private noncomputable def box567 : List (Fin 30) := [2,6,10,13,19,27,28]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(360,box550),(90,box551),(1290,box510),(6120,box549),(3540,box16),(1230,box552),(480,box553),(720,box554),(1170,box555),(300,box556),(1290,box557),(60,box558),(1020,box559),(450,box560),(180,box561),(240,box562),(60,box563),(930,box564),(690,box565),(120,box566),(360,box567)] [] 4830
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box568 : List (Fin 30) := [2,5,9,13,15,20,28]
private noncomputable def pos86 := box568 :: pos84
private noncomputable def neg86 := box568 :: neg75
private noncomputable def mask86 := fullMask 1 box568 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box568 ||| a) eq84
private noncomputable def box569 : List (Fin 30) := [1,6,10,17,21,23,29]
private noncomputable def box570 : List (Fin 30) := [1,6,11,14,22,24,29]
private noncomputable def box571 : List (Fin 30) := [6,8,11,13,20,21,25]
private noncomputable def box572 : List (Fin 30) := [8,10,11,13,17,21,25]
private noncomputable def box573 : List (Fin 30) := [4,7,11,12,21,23,26]
private noncomputable def box574 : List (Fin 30) := [3,5,11,14,21,23,27]
private noncomputable def box575 : List (Fin 30) := [3,6,10,18,21,23,25]
private noncomputable def box576 : List (Fin 30) := [3,6,10,13,22,25,26]
private noncomputable def box577 : List (Fin 30) := [1,10,11,19,23,24,26]
private noncomputable def box578 : List (Fin 30) := [1,8,11,16,22,25,27]
private noncomputable def box579 : List (Fin 30) := [3,9,10,12,21,25,26]
private noncomputable def box580 : List (Fin 30) := [3,6,11,16,20,22,26]
private noncomputable def box581 : List (Fin 30) := [3,9,11,14,18,22,26]
private noncomputable def box582 : List (Fin 30) := [1,8,12,20,21,25,26]
private noncomputable def box583 : List (Fin 30) := [6,7,11,12,21,22,26]
private noncomputable def box584 : List (Fin 30) := [4,6,11,12,21,25,26]
private noncomputable def box585 : List (Fin 30) := [1,10,12,14,22,25,27]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(30,box569),(300,box570),(8130,box16),(1260,box571),(450,box572),(8760,box568),(5940,box15),(210,box573),(930,box574),(750,box575),(2760,box576),(750,box577),(630,box578),(480,box579),(1890,box580),(1650,box581),(330,box582),(270,box583),(270,box584),(1110,box585)] [] 8610
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def pos88 := box415 :: pos86
private noncomputable def neg88 := box415 :: neg75
private noncomputable def mask88 := fullMask 1 box415 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box415 ||| a) eq86
private noncomputable def box586 : List (Fin 30) := [3,7,11,14,16,23,28]
private noncomputable def box587 : List (Fin 30) := [1,8,11,15,21,26,27]
private noncomputable def box588 : List (Fin 30) := [3,8,10,15,16,21,29]
private noncomputable def box589 : List (Fin 30) := [4,9,12,15,16,21,26]
private noncomputable def box590 : List (Fin 30) := [3,6,12,14,16,24,28]
private noncomputable def box591 : List (Fin 30) := [1,6,11,15,20,27,28]
private noncomputable def box592 : List (Fin 30) := [1,6,11,14,21,27,28]
private noncomputable def box593 : List (Fin 30) := [3,8,11,14,17,21,28]
private noncomputable def box594 : List (Fin 30) := [3,7,11,15,17,21,28]
private noncomputable def box595 : List (Fin 30) := [1,8,9,15,21,26,28]
private noncomputable def box596 : List (Fin 30) := [1,7,11,14,20,24,29]
private noncomputable def box597 : List (Fin 30) := [1,10,11,15,21,23,28]
private noncomputable def box598 : List (Fin 30) := [3,8,9,12,15,26,29]
private noncomputable def box599 : List (Fin 30) := [6,9,11,12,16,21,28]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(480,box16),(30,box586),(900,box415),(300,box15),(90,box587),(30,box588),(150,box589),(90,box590),(150,box591),(90,box592),(90,box593),(60,box594),(60,box595),(60,box596),(30,box597),(60,box598),(30,box599)] [] 630
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box600 : List (Fin 30) := [1,6,11,15,19,21,26]
private noncomputable def pos90 := box600 :: pos88
private noncomputable def neg90 := box600 :: neg75
private noncomputable def mask90 := fullMask 1 box600 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box600 ||| a) eq88
private noncomputable def box601 : List (Fin 30) := [2,4,12,13,23,25,28]
private noncomputable def box602 : List (Fin 30) := [3,7,10,13,16,24,28]
private noncomputable def box603 : List (Fin 30) := [2,5,10,14,20,25,28]
private noncomputable def box604 : List (Fin 30) := [4,8,10,13,15,23,28]
private noncomputable def box605 : List (Fin 30) := [3,9,12,13,16,23,27]
private noncomputable def box606 : List (Fin 30) := [3,8,9,12,16,23,29]
private noncomputable def box607 : List (Fin 30) := [2,7,9,14,21,23,28]
private noncomputable def box608 : List (Fin 30) := [3,8,9,12,22,23,27]
private noncomputable def box609 : List (Fin 30) := [3,8,9,13,20,22,28]
private noncomputable def box610 : List (Fin 30) := [5,8,12,13,17,22,25]
private noncomputable def box611 : List (Fin 30) := [3,8,10,14,21,23,25]
private noncomputable def box612 : List (Fin 30) := [3,8,12,14,20,22,25]
private noncomputable def box613 : List (Fin 30) := [4,8,10,14,16,22,27]
private noncomputable def box614 : List (Fin 30) := [2,7,9,16,19,23,28]
private noncomputable def box615 : List (Fin 30) := [2,5,10,15,22,24,27]
private noncomputable def box616 : List (Fin 30) := [2,10,12,16,20,22,25]
private noncomputable def box617 : List (Fin 30) := [2,7,10,13,22,24,27]
private noncomputable def box618 : List (Fin 30) := [5,8,10,13,16,23,26]
private noncomputable def box619 : List (Fin 30) := [2,5,7,13,22,25,29]
private noncomputable def box620 : List (Fin 30) := [5,8,9,13,16,22,28]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(1860,box510),(25380,box16),(28770,box600),(120,box601),(30,box602),(20010,box603),(30,box604),(14220,box605),(2190,box606),(720,box607),(3780,box608),(3750,box609),(3390,box610),(1290,box611),(4170,box15),(3510,box612),(3240,box613),(1470,box614),(750,box615),(30,box616),(2610,box617),(780,box618),(1200,box619),(2640,box620)] [(2640,box4)] 28770
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box621 : List (Fin 30) := [3,10,11,13,16,19,23]
private noncomputable def pos92 := box621 :: pos90
private noncomputable def neg92 := box621 :: neg75
private noncomputable def mask92 := fullMask 1 box621 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box621 ||| a) eq90
private noncomputable def box622 : List (Fin 30) := [5,6,9,15,17,24,26]
private noncomputable def box623 : List (Fin 30) := [4,6,9,14,19,23,26]
private noncomputable def box624 : List (Fin 30) := [3,8,9,13,21,22,27]
private noncomputable def box625 : List (Fin 30) := [4,6,8,15,20,21,28]
private noncomputable def box626 : List (Fin 30) := [2,6,8,14,20,25,28]
private noncomputable def box627 : List (Fin 30) := [1,5,12,17,21,25,27]
private noncomputable def box628 : List (Fin 30) := [1,5,9,15,21,27,28]
private noncomputable def box629 : List (Fin 30) := [1,5,7,12,22,27,29]
private noncomputable def box630 : List (Fin 30) := [2,6,8,12,21,26,28]
private noncomputable def box631 : List (Fin 30) := [1,7,8,14,22,26,28]
private noncomputable def box632 : List (Fin 30) := [6,8,9,12,19,22,26]
private noncomputable def box633 : List (Fin 30) := [4,9,12,14,15,22,26]
private noncomputable def box634 : List (Fin 30) := [1,4,8,14,21,26,29]
private noncomputable def box635 : List (Fin 30) := [6,8,9,14,17,20,27]
private noncomputable def box636 : List (Fin 30) := [4,6,10,14,17,22,27]
private noncomputable def box637 : List (Fin 30) := [4,9,12,14,19,20,24]
private noncomputable def box638 : List (Fin 30) := [2,5,9,17,21,24,27]
private noncomputable def box639 : List (Fin 30) := [1,9,12,14,21,24,27]
private noncomputable def box640 : List (Fin 30) := [5,7,12,14,19,21,24]
private noncomputable def box641 : List (Fin 30) := [5,9,12,14,16,21,24]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(2730,box622),(750,box623),(12060,box510),(18480,box16),(330,box624),(29700,box621),(2610,box625),(13440,box626),(4530,box627),(10170,box628),(8430,box629),(2820,box630),(990,box631),(5100,box632),(2460,box633),(3120,box634),(1920,box635),(660,box636),(1950,box637),(1710,box638),(2280,box639),(2130,box640),(330,box641)] [] 30030
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box642 : List (Fin 30) := [1,3,9,13,22,26,28]
private noncomputable def pos94 := box642 :: pos92
private noncomputable def neg94 := box642 :: neg75
private noncomputable def mask94 := fullMask 1 box642 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box642 ||| a) eq92
private noncomputable def box643 : List (Fin 30) := [1,6,10,16,19,25,28]
private noncomputable def box644 : List (Fin 30) := [1,5,10,13,20,24,29]
private noncomputable def box645 : List (Fin 30) := [1,4,10,15,21,23,29]
private noncomputable def box646 : List (Fin 30) := [1,5,10,14,21,23,29]
private noncomputable def box647 : List (Fin 30) := [5,7,11,15,17,20,25]
private noncomputable def box648 : List (Fin 30) := [3,6,10,14,19,22,27]
private noncomputable def box649 : List (Fin 30) := [6,9,10,15,17,20,24]
private noncomputable def box650 : List (Fin 30) := [2,6,10,12,20,24,28]
private noncomputable def box651 : List (Fin 30) := [5,6,12,14,18,21,25]
private noncomputable def box652 : List (Fin 30) := [5,8,11,14,16,21,25]
private noncomputable def box653 : List (Fin 30) := [5,9,10,14,16,20,26]
private noncomputable def box654 : List (Fin 30) := [2,9,12,15,19,20,27]
private noncomputable def box655 : List (Fin 30) := [4,7,10,15,18,21,25]
private noncomputable def box656 : List (Fin 30) := [2,6,13,15,19,23,26]
private noncomputable def box657 : List (Fin 30) := [2,5,12,15,19,23,27]
private noncomputable def box658 : List (Fin 30) := [2,6,8,12,19,23,29]
private noncomputable def box659 : List (Fin 30) := [2,4,10,14,20,24,28]
private noncomputable def box660 : List (Fin 30) := [1,6,13,16,20,23,27]
private noncomputable def box661 : List (Fin 30) := [1,6,10,14,22,25,27]
private noncomputable def box662 : List (Fin 30) := [2,6,11,14,20,22,28]
private noncomputable def box663 : List (Fin 30) := [3,6,10,15,20,21,27]
private noncomputable def box664 : List (Fin 30) := [6,9,11,12,19,20,25]
private noncomputable def box665 : List (Fin 30) := [2,6,11,13,21,23,27]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(60,box643),(60,box644),(1350,box645),(1140,box646),(3210,box647),(5070,box15),(90,box510),(12480,box16),(2760,box648),(14040,box642),(1830,box508),(1950,box649),(1290,box650),(1080,box651),(9960,box652),(90,box653),(4560,box654),(1950,box655),(1590,box656),(2100,box657),(2610,box658),(1860,box659),(630,box660),(360,box661),(390,box662),(840,box663),(930,box664),(1320,box665)] [] 17640
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box666 : List (Fin 30) := [1,5,9,11,15,24,29]
private noncomputable def box667 : List (Fin 30) := [1,5,8,17,18,23,28]
private noncomputable def box668 : List (Fin 30) := [1,5,8,15,20,25,27]
private noncomputable def box669 : List (Fin 30) := [1,5,8,13,21,25,28]
private noncomputable def box670 : List (Fin 30) := [1,4,11,17,21,22,26]
private noncomputable def box671 : List (Fin 30) := [2,5,6,8,18,25,29]
private noncomputable def box672 : List (Fin 30) := [0,6,9,18,21,24,27]
private noncomputable def box673 : List (Fin 30) := [0,6,10,13,22,27,28]
private noncomputable def box674 : List (Fin 30) := [0,6,10,16,21,25,28]
private noncomputable def box675 : List (Fin 30) := [0,6,10,18,20,21,29]
private noncomputable def box676 : List (Fin 30) := [0,6,8,15,16,27,29]
private noncomputable def box677 : List (Fin 30) := [7,9,12,14,15,18,20]
private noncomputable def box678 : List (Fin 30) := [7,8,12,14,16,18,20]
private noncomputable def box679 : List (Fin 30) := [2,3,11,14,17,24,28]
private noncomputable def box680 : List (Fin 30) := [2,3,10,14,19,24,27]
private noncomputable def box681 : List (Fin 30) := [2,3,12,16,19,24,25]
private noncomputable def box682 : List (Fin 30) := [2,3,14,16,20,23,24]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(660,box666),(1740,box667),(930,box668),(4260,box669),(6780,box670),(2070,box671),(1290,box672),(4590,box673),(2400,box674),(600,box675),(780,box676),(4530,box677),(3060,box678),(2220,box679),(2070,box680),(2880,box681),(540,box682)] [] 9660
private theorem checked96 : leaf96.checkCount tally 6 475020 mask94 pos94 neg75 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq94 checked96
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg75 := SignCertificate.splitExcludes box642 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg75 := SignCertificate.splitExcludes box621 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg75 := SignCertificate.splitExcludes box600 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg75 := SignCertificate.splitExcludes box415 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg75 := SignCertificate.splitExcludes box568 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg75 := SignCertificate.splitExcludes box549 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg75 := SignCertificate.splitExcludes box539 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg75 := SignCertificate.splitExcludes box129 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg75 := SignCertificate.splitExcludes box517 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos7 neg75 := SignCertificate.splitExcludes box511 (by decide) ok78 ok77
private noncomputable def box683 : List (Fin 30) := [1,3,10,12,14,25,27]
private noncomputable def pos97 := box683 :: pos75
private noncomputable def neg97 := box683 :: neg0
private noncomputable def mask97 := fullMask 1 box683 ||| mask75
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box683 ||| a) eq75
private noncomputable def box684 : List (Fin 30) := [2,8,11,15,20,22,28]
private noncomputable def box685 : List (Fin 30) := [6,8,9,15,19,22,26]
private noncomputable def box686 : List (Fin 30) := [4,7,9,16,20,23,26]
private noncomputable def box687 : List (Fin 30) := [2,6,9,15,21,23,29]
private noncomputable def box688 : List (Fin 30) := [2,8,14,16,20,23,26]
private noncomputable def box689 : List (Fin 30) := [2,6,14,15,19,23,28]
private noncomputable def box690 : List (Fin 30) := [2,6,11,19,21,22,28]
private noncomputable def box691 : List (Fin 30) := [5,9,11,13,19,21,26]
private noncomputable def box692 : List (Fin 30) := [2,9,13,18,20,22,26]
private noncomputable def box693 : List (Fin 30) := [5,9,13,18,21,22,23]
private noncomputable def box694 : List (Fin 30) := [4,6,11,16,20,22,26]
private noncomputable def box695 : List (Fin 30) := [5,7,13,16,19,21,25]
private noncomputable def box696 : List (Fin 30) := [6,8,13,15,20,21,24]
private noncomputable def box697 : List (Fin 30) := [5,8,11,15,17,21,26]
private noncomputable def box698 : List (Fin 30) := [5,6,9,13,21,22,28]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(180,box684),(930,box16),(1170,box683),(150,box685),(210,box686),(150,box687),(120,box688),(150,box689),(360,box15),(150,box690),(240,box691),(180,box692),(60,box693),(240,box694),(120,box695),(120,box696),(120,box697),(90,box698)] [(210,box4),(30,box40)] 1050
private theorem checked98 : leaf98.checkCount tally 6 475020 mask75 pos75 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos75 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq75 checked98
private noncomputable def box699 : List (Fin 30) := [1,5,9,15,19,22,25]
private noncomputable def pos99 := box699 :: pos97
private noncomputable def neg99 := box699 :: neg0
private noncomputable def mask99 := fullMask 1 box699 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box699 ||| a) eq97
private noncomputable def box700 : List (Fin 30) := [2,8,11,13,21,23,28]
private noncomputable def box701 : List (Fin 30) := [4,9,12,14,17,21,26]
private noncomputable def box702 : List (Fin 30) := [3,10,12,13,20,21,27]
private noncomputable def box703 : List (Fin 30) := [3,8,12,13,16,23,28]
private noncomputable def box704 : List (Fin 30) := [3,9,11,14,16,24,27]
private noncomputable def box705 : List (Fin 30) := [3,6,10,13,20,26,27]
private noncomputable def box706 : List (Fin 30) := [2,6,11,14,19,26,28]
private noncomputable def box707 : List (Fin 30) := [3,8,11,14,16,21,29]
private noncomputable def box708 : List (Fin 30) := [2,8,13,14,20,23,27]
private noncomputable def box709 : List (Fin 30) := [2,8,12,14,19,25,27]
private noncomputable def box710 : List (Fin 30) := [3,7,12,13,21,25,26]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(90,box700),(390,box16),(570,box699),(30,box701),(90,box702),(120,box15),(120,box703),(90,box704),(60,box705),(210,box706),(30,box707),(30,box708),(30,box709),(30,box710)] [(90,box510)] 420
private theorem checked100 : leaf100.checkCount tally 6 475020 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box711 : List (Fin 30) := [3,5,9,11,15,22,25]
private noncomputable def pos101 := box711 :: pos99
private noncomputable def neg101 := box711 :: neg0
private noncomputable def mask101 : Nat := unionDigits% 30 1 1 seedMask [2,8,10,11,13,16,23] [1,5,8,12,19,22,26] [2,6,10,13,15,21,22] [0,4,9,13,19,25,29] [0,2,15,18,22,25,26] [1,3,10,12,14,25,27] [1,5,9,15,19,22,25] [3,5,9,11,15,22,25]
private theorem cached101 : fullMask 1 box711 ||| mask99 = mask101 := by decide +kernel
private theorem eq101 : fullUnion 1 pos101 = mask101 := (congrArg (fun a => fullMask 1 box711 ||| a) eq99).trans cached101
private noncomputable def box712 : List (Fin 30) := [2,8,10,18,21,25,26]
private noncomputable def box713 : List (Fin 30) := [2,10,13,14,20,21,28]
private noncomputable def box714 : List (Fin 30) := [1,6,13,19,20,26,28]
private noncomputable def box715 : List (Fin 30) := [1,6,14,16,21,26,28]
private noncomputable def box716 : List (Fin 30) := [2,6,12,14,21,26,27]
private noncomputable def box717 : List (Fin 30) := [2,6,10,13,20,27,28]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(60,box712),(420,box16),(510,box711),(240,box713),(60,box708),(270,box15),(90,box714),(60,box715),(60,box716),(30,box717)] [] 420
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box718 : List (Fin 30) := [1,8,11,13,15,20,26]
private noncomputable def pos103 := box718 :: pos101
private noncomputable def neg103 := box718 :: neg0
private noncomputable def mask103 := fullMask 1 box718 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box718 ||| a) eq101
private noncomputable def box719 : List (Fin 30) := [3,5,12,14,19,23,28]
private noncomputable def box720 : List (Fin 30) := [3,6,11,14,19,22,28]
private noncomputable def box721 : List (Fin 30) := [3,6,10,14,18,23,28]
private noncomputable def box722 : List (Fin 30) := [3,6,13,19,21,23,25]
private noncomputable def box723 : List (Fin 30) := [2,5,10,16,21,24,28]
private noncomputable def box724 : List (Fin 30) := [2,5,10,18,22,25,27]
private noncomputable def box725 : List (Fin 30) := [5,6,9,12,19,23,28]
private noncomputable def box726 : List (Fin 30) := [3,6,9,12,22,24,28]
private noncomputable def box727 : List (Fin 30) := [3,7,9,14,21,23,27]
private noncomputable def box728 : List (Fin 30) := [5,10,12,16,20,22,23]
private noncomputable def box729 : List (Fin 30) := [3,6,10,16,19,23,27]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(420,box16),(30,box719),(60,box720),(30,box721),(90,box722),(570,box718),(150,box723),(120,box724),(90,box725),(60,box726),(60,box727),(30,box728),(90,box729)] [] 420
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box730 : List (Fin 30) := [2,5,9,12,13,20,28]
private noncomputable def pos105 := box730 :: pos103
private noncomputable def neg105 := box730 :: neg0
private noncomputable def mask105 := fullMask 1 box730 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box730 ||| a) eq103
private noncomputable def box731 : List (Fin 30) := [5,6,11,16,19,21,26]
private noncomputable def box732 : List (Fin 30) := [3,10,11,14,22,23,25]
private noncomputable def box733 : List (Fin 30) := [3,6,11,15,20,24,26]
private noncomputable def box734 : List (Fin 30) := [6,8,10,15,21,22,24]
private noncomputable def box735 : List (Fin 30) := [3,9,10,15,21,22,26]
private noncomputable def box736 : List (Fin 30) := [1,9,11,19,22,24,27]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(210,box16),(210,box730),(180,box15),(30,box731),(30,box732),(120,box733),(30,box734),(60,box735),(30,box736)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box737 : List (Fin 30) := [3,8,10,13,15,19,22]
private noncomputable def pos107 := box737 :: pos105
private noncomputable def neg107 := box737 :: neg0
private noncomputable def mask107 := fullMask 1 box737 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box737 ||| a) eq105
private noncomputable def box738 : List (Fin 30) := [2,6,12,19,21,23,26]
private noncomputable def box739 : List (Fin 30) := [1,6,11,18,23,26,27]
private noncomputable def box740 : List (Fin 30) := [1,6,12,15,23,25,28]
private noncomputable def box741 : List (Fin 30) := [2,5,9,14,21,26,28]
private noncomputable def box742 : List (Fin 30) := [1,5,12,19,24,26,27]
private noncomputable def box743 : List (Fin 30) := [4,6,11,12,20,23,27]
private noncomputable def box744 : List (Fin 30) := [2,6,10,14,21,26,27]
private noncomputable def box745 : List (Fin 30) := [2,5,11,14,21,24,28]
private noncomputable def box746 : List (Fin 30) := [2,6,10,12,21,26,28]
private noncomputable def box747 : List (Fin 30) := [2,6,12,14,21,24,27]
private noncomputable def box748 : List (Fin 30) := [2,5,11,16,21,25,27]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(30,box738),(180,box739),(210,box740),(630,box16),(780,box737),(270,box741),(30,box742),(210,box15),(30,box743),(60,box744),(90,box745),(60,box746),(60,box747),(60,box748)] [] 630
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box749 : List (Fin 30) := [1,3,6,13,21,25,28]
private noncomputable def pos109 := box749 :: pos107
private noncomputable def neg109 := box749 :: neg0
private noncomputable def mask109 := fullMask 1 box749 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box749 ||| a) eq107
private noncomputable def box750 : List (Fin 30) := [5,8,10,12,20,22,26]
private noncomputable def box751 : List (Fin 30) := [5,10,11,15,16,20,26]
private noncomputable def box752 : List (Fin 30) := [2,7,11,15,16,23,29]
private noncomputable def box753 : List (Fin 30) := [2,9,14,15,19,22,26]
private noncomputable def box754 : List (Fin 30) := [4,8,11,14,17,20,27]
private noncomputable def box755 : List (Fin 30) := [5,9,10,15,19,22,24]
private noncomputable def box756 : List (Fin 30) := [5,8,11,14,19,22,24]
private noncomputable def box757 : List (Fin 30) := [2,9,10,16,18,23,27]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(150,box16),(90,box750),(210,box749),(60,box15),(60,box751),(60,box752),(60,box753),(60,box754),(30,box755),(30,box756),(60,box151),(30,box757)] [] 210
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box758 : List (Fin 30) := [1,2,9,13,20,27,28]
private noncomputable def pos111 := box758 :: pos109
private noncomputable def neg111 := box758 :: neg0
private noncomputable def mask111 := fullMask 1 box758 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box758 ||| a) eq109
private noncomputable def box759 : List (Fin 30) := [5,6,11,15,17,21,26]
private noncomputable def box760 : List (Fin 30) := [3,8,11,14,19,23,25]
private noncomputable def box761 : List (Fin 30) := [5,8,10,15,16,23,25]
private noncomputable def box762 : List (Fin 30) := [5,7,11,15,16,21,26]
private noncomputable def box763 : List (Fin 30) := [3,6,11,16,19,22,26]
private noncomputable def box764 : List (Fin 30) := [5,9,12,15,16,22,24]
private noncomputable def box765 : List (Fin 30) := [2,5,10,14,21,22,29]
private noncomputable def box766 : List (Fin 30) := [3,6,10,15,20,23,26]
private noncomputable def box767 : List (Fin 30) := [3,6,11,14,20,23,26]
private noncomputable def box768 : List (Fin 30) := [5,10,12,14,18,21,23]
private noncomputable def box769 : List (Fin 30) := [1,7,12,14,21,23,29]
private noncomputable def box770 : List (Fin 30) := [5,6,11,14,19,22,25]
private noncomputable def box771 : List (Fin 30) := [3,8,12,15,18,22,25]
private noncomputable def box772 : List (Fin 30) := [5,8,11,12,18,21,26]
private noncomputable def box773 : List (Fin 30) := [6,10,11,13,16,21,25]
private noncomputable def box774 : List (Fin 30) := [6,8,10,12,16,23,26]
private noncomputable def box775 : List (Fin 30) := [4,8,12,14,16,21,26]
private noncomputable def box776 : List (Fin 30) := [3,10,11,14,19,22,25]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(1500,box16),(1590,box758),(180,box759),(90,box760),(330,box761),(150,box762),(180,box15),(240,box763),(180,box764),(90,box765),(360,box766),(210,box767),(210,box768),(90,box769),(390,box770),(480,box771),(30,box772),(90,box773),(210,box774),(300,box775),(300,box776)] [] 1680
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box777 : List (Fin 30) := [2,4,11,14,17,22,25]
private noncomputable def pos113 := box777 :: pos111
private noncomputable def neg113 := box777 :: neg0
private noncomputable def mask113 := fullMask 1 box777 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box777 ||| a) eq111
private noncomputable def box778 : List (Fin 30) := [3,5,10,15,21,24,26]
private noncomputable def box779 : List (Fin 30) := [5,7,9,12,15,23,28]
private noncomputable def box780 : List (Fin 30) := [6,8,9,13,15,21,28]
private noncomputable def box781 : List (Fin 30) := [3,7,9,13,20,21,28]
private noncomputable def box782 : List (Fin 30) := [3,6,10,13,18,23,27]
private noncomputable def box783 : List (Fin 30) := [3,9,10,13,18,21,27]
private noncomputable def box784 : List (Fin 30) := [1,6,10,16,21,26,28]
private noncomputable def box785 : List (Fin 30) := [3,6,9,15,20,24,26]
private noncomputable def box786 : List (Fin 30) := [1,6,10,15,18,26,29]
private noncomputable def box787 : List (Fin 30) := [1,8,10,15,20,26,28]
private noncomputable def box788 : List (Fin 30) := [1,5,11,15,21,24,29]
private noncomputable def box789 : List (Fin 30) := [1,8,9,13,20,26,29]
private noncomputable def box790 : List (Fin 30) := [3,7,9,13,16,24,28]
private noncomputable def box791 : List (Fin 30) := [1,5,13,15,21,26,28]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(30,box778),(720,box777),(420,box15),(330,box16),(60,box779),(30,box780),(180,box781),(150,box782),(60,box783),(150,box784),(150,box785),(150,box786),(90,box787),(60,box788),(90,box789),(60,box790),(60,box791)] [(90,box510)] 630
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box792 : List (Fin 30) := [3,5,10,13,16,20,27]
private noncomputable def pos115 := box792 :: pos113
private noncomputable def neg115 := box792 :: neg0
private noncomputable def mask115 := fullMask 1 box792 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box792 ||| a) eq113
private noncomputable def box793 : List (Fin 30) := [1,6,8,15,21,25,29]
private noncomputable def box794 : List (Fin 30) := [1,6,8,17,22,26,28]
private noncomputable def box795 : List (Fin 30) := [4,6,9,14,15,23,28]
private noncomputable def box796 : List (Fin 30) := [2,9,11,15,19,22,26]
private noncomputable def box797 : List (Fin 30) := [1,10,14,15,21,23,26]
private noncomputable def box798 : List (Fin 30) := [2,8,9,12,21,25,27]
private noncomputable def box799 : List (Fin 30) := [1,6,12,14,21,25,28]
private noncomputable def box800 : List (Fin 30) := [6,8,11,13,19,22,23]
private noncomputable def box801 : List (Fin 30) := [3,7,8,12,19,23,28]
private noncomputable def box802 : List (Fin 30) := [2,8,11,15,22,23,25]
private noncomputable def box803 : List (Fin 30) := [3,6,12,14,21,23,25]
private noncomputable def box804 : List (Fin 30) := [5,8,9,11,19,22,26]
private noncomputable def box805 : List (Fin 30) := [1,9,13,18,20,22,26]
private noncomputable def box806 : List (Fin 30) := [1,6,14,20,22,23,26]
private noncomputable def box807 : List (Fin 30) := [1,9,13,16,20,23,26]
private noncomputable def box808 : List (Fin 30) := [1,5,8,14,22,26,29]
private noncomputable def box809 : List (Fin 30) := [2,8,10,12,19,23,28]
private noncomputable def box810 : List (Fin 30) := [1,8,9,17,22,23,28]
private noncomputable def box811 : List (Fin 30) := [5,7,8,14,19,21,26]
private noncomputable def box812 : List (Fin 30) := [2,6,9,14,21,24,27]
private noncomputable def box813 : List (Fin 30) := [6,8,9,14,17,21,25]
private noncomputable def box814 : List (Fin 30) := [2,8,9,16,21,23,26]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(330,box793),(180,box794),(8490,box16),(660,box15),(540,box795),(5310,box796),(840,box797),(7650,box792),(180,box798),(6270,box799),(720,box800),(1290,box801),(2010,box802),(90,box803),(990,box804),(390,box805),(210,box806),(270,box807),(210,box808),(540,box809),(210,box810),(180,box811),(540,box812),(150,box813),(450,box814)] [] 9030
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box815 : List (Fin 30) := [4,7,9,11,15,22,26]
private noncomputable def pos117 := box815 :: pos115
private noncomputable def neg117 := box815 :: neg0
private noncomputable def mask117 : Nat := unionDigits% 30 1 1 mask101 [1,8,11,13,15,20,26] [2,5,9,12,13,20,28] [3,8,10,13,15,19,22] [1,3,6,13,21,25,28] [1,2,9,13,20,27,28] [2,4,11,14,17,22,25] [3,5,10,13,16,20,27] [4,7,9,11,15,22,26]
private theorem cached117 : fullMask 1 box815 ||| mask115 = mask117 := by decide +kernel
private theorem eq117 : fullUnion 1 pos117 = mask117 := (congrArg (fun a => fullMask 1 box815 ||| a) eq115).trans cached117
private noncomputable def box816 : List (Fin 30) := [2,6,9,13,20,23,28]
private noncomputable def box817 : List (Fin 30) := [2,6,12,14,19,21,28]
private noncomputable def box818 : List (Fin 30) := [2,9,12,15,17,20,27]
private noncomputable def box819 : List (Fin 30) := [1,5,10,16,21,25,28]
private noncomputable def box820 : List (Fin 30) := [2,5,10,14,20,23,28]
private noncomputable def box821 : List (Fin 30) := [3,6,12,15,19,22,25]
private noncomputable def box822 : List (Fin 30) := [3,6,10,16,20,22,25]
private noncomputable def box823 : List (Fin 30) := [3,6,13,14,19,21,26]
private noncomputable def box824 : List (Fin 30) := [1,3,13,17,22,25,28]
private noncomputable def box825 : List (Fin 30) := [5,8,10,14,17,20,24]
private noncomputable def box826 : List (Fin 30) := [1,6,13,16,19,24,27]
private noncomputable def box827 : List (Fin 30) := [3,9,12,13,19,21,25]
private noncomputable def box828 : List (Fin 30) := [1,5,10,14,20,24,29]
private noncomputable def box829 : List (Fin 30) := [1,3,11,16,21,25,29]
private noncomputable def box830 : List (Fin 30) := [1,8,10,15,20,25,27]
private noncomputable def box831 : List (Fin 30) := [3,8,11,13,19,21,26]
private noncomputable def box832 : List (Fin 30) := [2,6,10,14,18,24,27]
private noncomputable def box833 : List (Fin 30) := [1,5,8,15,20,25,29]
private noncomputable def box834 : List (Fin 30) := [2,6,12,13,19,23,27]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(60,box816),(180,box15),(240,box16),(270,box815),(60,box817),(60,box818),(90,box819),(120,box820),(30,box821),(30,box822),(90,box823),(90,box824),(30,box825),(30,box826),(30,box827),(60,box828),(90,box829),(30,box830),(60,box831),(60,box832),(30,box833),(60,box834)] [] 420
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box835 : List (Fin 30) := [1,7,11,15,18,22,27]
private noncomputable def box836 : List (Fin 30) := [1,7,11,14,18,21,28]
private noncomputable def box837 : List (Fin 30) := [2,7,9,16,18,19,28]
private noncomputable def box838 : List (Fin 30) := [1,3,5,13,23,28,29]
private noncomputable def box839 : List (Fin 30) := [1,3,5,16,22,26,29]
private noncomputable def box840 : List (Fin 30) := [1,4,5,17,23,27,28]
private noncomputable def box841 : List (Fin 30) := [0,3,5,20,24,27,29]
private noncomputable def box842 : List (Fin 30) := [0,9,10,12,24,26,28]
private noncomputable def box843 : List (Fin 30) := [0,9,12,19,20,25,26]
private noncomputable def box844 : List (Fin 30) := [3,5,6,11,15,24,29]
private noncomputable def box845 : List (Fin 30) := [2,5,6,10,17,25,29]
private noncomputable def box846 : List (Fin 30) := [6,8,9,11,16,23,25]
private noncomputable def box847 : List (Fin 30) := [6,8,11,14,16,17,24]
private noncomputable def box848 : List (Fin 30) := [3,4,9,10,17,27,28]
private noncomputable def box849 : List (Fin 30) := [3,4,10,16,18,22,27]
private noncomputable def box850 : List (Fin 30) := [3,4,12,14,20,22,26]
private noncomputable def box851 : List (Fin 30) := [2,8,12,15,18,21,23]
private noncomputable def box852 : List (Fin 30) := [2,8,12,14,20,21,23]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(4680,box835),(4950,box836),(630,box837),(480,box838),(840,box839),(1860,box840),(2130,box841),(4350,box842),(3780,box843),(2490,box844),(4320,box845),(2460,box846),(3540,box847),(540,box848),(3600,box849),(3840,box850),(2550,box16),(7380,box851),(480,box852)] [] 12810
private theorem checked119 : leaf119.checkCount tally 6 475020 mask117 pos117 neg0 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq117 checked119
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg0 := SignCertificate.splitExcludes box815 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg0 := SignCertificate.splitExcludes box792 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg0 := SignCertificate.splitExcludes box777 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg0 := SignCertificate.splitExcludes box758 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg0 := SignCertificate.splitExcludes box749 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg0 := SignCertificate.splitExcludes box737 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg0 := SignCertificate.splitExcludes box730 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg0 := SignCertificate.splitExcludes box718 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg0 := SignCertificate.splitExcludes box711 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos97 neg0 := SignCertificate.splitExcludes box699 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 29 6 pos75 neg0 := SignCertificate.splitExcludes box683 (by decide) ok99 ok98
private theorem ok75 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box510 (by decide) ok97 ok76
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box40 (by decide) ok75 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box32 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box24 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box17 (by decide) ok3 ok2
private noncomputable def box853 : List (Fin 30) := [0,4,9,17,22,26,27]
private noncomputable def pos120 := box853 :: pos0
private noncomputable def neg120 := box853 :: seedNeg
private noncomputable def mask120 := fullMask 1 box853 ||| mask0
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box853 ||| a) eq0
private noncomputable def box854 : List (Fin 30) := [3,6,8,11,14,19,23]
private noncomputable def pos121 := box854 :: pos0
private noncomputable def neg121 := box854 :: neg120
private noncomputable def mask121 := fullMask 1 box854 ||| mask0
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box854 ||| a) eq0
private noncomputable def box855 : List (Fin 30) := [1,7,13,15,21,25,29]
private noncomputable def box856 : List (Fin 30) := [1,7,13,18,21,25,28]
private noncomputable def box857 : List (Fin 30) := [2,5,10,15,20,25,29]
private noncomputable def box858 : List (Fin 30) := [2,5,12,16,18,25,29]
private noncomputable def box859 : List (Fin 30) := [2,5,12,15,20,24,29]
private noncomputable def box860 : List (Fin 30) := [2,12,13,15,20,21,28]
private noncomputable def box861 : List (Fin 30) := [2,7,14,16,19,21,29]
private noncomputable def leaf122 : SignCertificate.Tree 30 := .leaf [(30,box855),(90,box856),(210,box853),(270,box854),(60,box857),(30,box858),(60,box859),(30,box860),(90,box15),(30,box861)] [] 210
private theorem checked122 : leaf122.checkCount tally 6 475020 mask0 pos0 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 29 6 pos0 neg121 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf122 thresholdOK eq0 checked122
private theorem ok121 : SignCertificate.Excludes 29 6 pos0 neg120 := SignCertificate.splitExcludes box854 (by decide) region21 ok122
private noncomputable def box862 : List (Fin 30) := [1,3,6,10,20,24,28]
private noncomputable def pos124 := box862 :: pos120
private noncomputable def neg124 := box862 :: seedNeg
private noncomputable def mask124 := fullMask 1 box862 ||| mask120
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box862 ||| a) eq120
private noncomputable def box863 : List (Fin 30) := [5,9,11,15,19,21,25]
private noncomputable def box864 : List (Fin 30) := [5,9,12,14,17,21,26]
private noncomputable def box865 : List (Fin 30) := [2,5,12,16,17,26,29]
private noncomputable def box866 : List (Fin 30) := [2,5,10,15,19,25,29]
private noncomputable def box867 : List (Fin 30) := [5,11,13,17,18,19,26]
private noncomputable def box868 : List (Fin 30) := [2,9,11,15,17,22,29]
private noncomputable def box869 : List (Fin 30) := [2,9,12,14,17,22,29]
private noncomputable def box870 : List (Fin 30) := [5,9,12,15,17,22,25]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(960,box862),(630,box15),(120,box863),(300,box131),(240,box864),(30,box865),(90,box866),(60,box867),(30,box868),(150,box869),(90,box870)] [] 630
private theorem checked125 : leaf125.checkCount tally 6 475020 mask120 pos120 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos120 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq120 checked125
private noncomputable def box871 : List (Fin 30) := [2,4,7,10,15,22,26]
private noncomputable def pos126 := box871 :: pos124
private noncomputable def neg126 := box871 :: seedNeg
private noncomputable def mask126 := fullMask 1 box871 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box871 ||| a) eq124
private noncomputable def box872 : List (Fin 30) := [3,6,12,17,18,20,29]
private noncomputable def box873 : List (Fin 30) := [4,5,12,14,20,21,29]
private noncomputable def box874 : List (Fin 30) := [1,5,13,18,21,25,29]
private noncomputable def box875 : List (Fin 30) := [6,9,13,14,17,21,25]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(390,box871),(300,box15),(30,box872),(30,box873),(150,box874),(30,box875)] [(30,box853)] 210
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box876 : List (Fin 30) := [1,5,10,14,15,20,24]
private noncomputable def pos128 := box876 :: pos126
private noncomputable def neg128 := box876 :: seedNeg
private noncomputable def mask128 := fullMask 1 box876 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box876 ||| a) eq126
private noncomputable def box877 : List (Fin 30) := [2,4,11,18,22,26,28]
private noncomputable def box878 : List (Fin 30) := [3,4,9,15,22,25,29]
private noncomputable def box879 : List (Fin 30) := [2,7,9,13,19,25,29]
private noncomputable def box880 : List (Fin 30) := [2,6,9,13,19,26,29]
private noncomputable def box881 : List (Fin 30) := [3,7,10,13,20,22,28]
private noncomputable def box882 : List (Fin 30) := [3,4,7,19,22,28,29]
private noncomputable def box883 : List (Fin 30) := [4,6,7,13,20,26,29]
private noncomputable def box884 : List (Fin 30) := [4,7,9,13,19,22,28]
private noncomputable def box885 : List (Fin 30) := [3,6,9,11,20,26,29]
private noncomputable def box886 : List (Fin 30) := [3,7,9,13,18,25,28]
private noncomputable def box887 : List (Fin 30) := [3,6,7,13,23,26,29]
private noncomputable def box888 : List (Fin 30) := [3,4,9,20,22,26,28]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(300,box876),(60,box877),(30,box878),(210,box15),(30,box879),(30,box880),(30,box881),(30,box882),(30,box883),(30,box884),(30,box885),(30,box886),(30,box887),(30,box888)] [] 210
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box889 : List (Fin 30) := [3,6,7,10,13,19,24]
private noncomputable def pos130 := box889 :: pos128
private noncomputable def neg130 := box889 :: seedNeg
private noncomputable def mask130 := fullMask 1 box889 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box889 ||| a) eq128
private noncomputable def box890 : List (Fin 30) := [1,5,11,17,22,26,29]
private noncomputable def box891 : List (Fin 30) := [2,9,13,17,20,22,26]
private noncomputable def box892 : List (Fin 30) := [2,9,14,15,17,22,28]
private noncomputable def box893 : List (Fin 30) := [2,5,11,15,21,25,28]
private noncomputable def box894 : List (Fin 30) := [1,5,14,17,21,25,29]
private noncomputable def box895 : List (Fin 30) := [2,4,9,17,21,26,29]
private noncomputable def box896 : List (Fin 30) := [1,4,13,19,22,26,29]
private noncomputable def box897 : List (Fin 30) := [1,4,14,17,21,28,29]
private noncomputable def box898 : List (Fin 30) := [1,5,17,18,22,26,28]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(270,box889),(30,box890),(210,box15),(30,box891),(30,box892),(120,box893),(30,box894),(30,box895),(90,box896),(30,box897),(30,box898)] [] 210
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 seedNeg := SignCertificate.splitExcludes box889 (by decide) region22 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.splitExcludes box876 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box871 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box862 (by decide) ok126 ok125
private theorem ok120 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box853 (by decide) ok124 ok121
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box16 (by decide) ok120 ok1

theorem region23 : SignCertificate.Excludes 29 6 [[0,6,10,14,20,24,28],[1,4,7,14,17,21,26],[1,4,6,10,15,22,28],[3,4,7,10,14,20,25],[0,7,12,15,19,25,26],[1,5,9,11,15,20,25],[1,2,5,7,17,21,29],[3,5,7,10,14,17,21],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,8,12,16,18,23,27]] := ok0

end MMSConjecture.N30K7
