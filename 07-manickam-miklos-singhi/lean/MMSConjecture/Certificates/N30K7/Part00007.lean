import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00006

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,2,13,15,19,25,28]
private noncomputable def box1 : List (Fin 30) := [1,4,6,10,18,22,28]
private noncomputable def box2 : List (Fin 30) := [1,4,10,13,18,22,25]
private noncomputable def box3 : List (Fin 30) := [3,6,8,11,14,18,23]
private noncomputable def box4 : List (Fin 30) := [1,3,7,11,17,24,27]
private noncomputable def box5 : List (Fin 30) := [0,6,13,14,20,22,27]
private noncomputable def box6 : List (Fin 30) := [1,4,7,14,18,22,26]
private noncomputable def box7 : List (Fin 30) := [2,6,8,11,15,22,25]
private noncomputable def box8 : List (Fin 30) := [0,3,6,13,19,23,29]
private noncomputable def box9 : List (Fin 30) := [1,6,8,11,17,23,25]
private noncomputable def box10 : List (Fin 30) := [2,4,8,11,15,23,25]
private noncomputable def box11 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box12 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box13 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box14 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box15 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15]
private noncomputable def box16 : List (Fin 30) := [0,8,10,16,17,24,27]
private noncomputable def box17 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def seedNeg : List (List (Fin 30)) := [box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [2,4,8,11,15,23,25] [1,6,8,11,17,23,25] [0,3,6,13,19,23,29] [2,6,8,11,15,22,25] [1,4,7,14,18,22,26] [0,6,13,14,20,22,27] [1,3,7,11,17,24,27] [3,6,8,11,14,18,23] [1,4,10,13,18,22,25] [1,4,6,10,18,22,28] [0,2,13,15,19,25,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box18 : List (Fin 30) := [2,3,7,9,14,23,29]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 30) := [2,10,12,16,21,24,26]
private noncomputable def box20 : List (Fin 30) := [4,10,11,16,19,23,25]
private noncomputable def box21 : List (Fin 30) := [6,9,11,17,19,20,26]
private noncomputable def box22 : List (Fin 30) := [3,6,14,16,22,24,26]
private noncomputable def box23 : List (Fin 30) := [5,7,12,13,20,25,26]
private noncomputable def box24 : List (Fin 30) := [4,6,13,15,20,25,26]
private noncomputable def box25 : List (Fin 30) := [4,10,12,15,20,22,25]
private noncomputable def box26 : List (Fin 30) := [4,9,12,16,18,21,26]
private noncomputable def box27 : List (Fin 30) := [6,8,11,15,19,21,26]
private noncomputable def box28 : List (Fin 30) := [4,6,11,15,22,25,26]
private noncomputable def box29 : List (Fin 30) := [5,6,12,15,20,22,27]
private noncomputable def box30 : List (Fin 30) := [6,10,12,13,18,22,26]
private noncomputable def leaf1 : SignCertificate.Tree 30 := .leaf [(30,box19),(1440,box18),(1500,box17),(30,box20),(30,box21),(1440,box16),(30,box22),(30,box23),(390,box24),(390,box25),(60,box26),(60,box27),(600,box28),(30,box29),(240,box30)] [] 1470
private theorem checked1 : leaf1.checkCount tally 6 475020 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box31 : List (Fin 30) := [0,4,8,17,18,26,28]
private noncomputable def pos2 := box31 :: pos0
private noncomputable def neg2 := box31 :: seedNeg
private noncomputable def mask2 := fullMask 1 box31 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box31 ||| a) eq0
private noncomputable def box32 : List (Fin 30) := [1,7,11,13,16,20,24]
private noncomputable def pos3 := box32 :: pos0
private noncomputable def neg3 := box32 :: neg2
private noncomputable def mask3 := fullMask 1 box32 ||| mask0
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box32 ||| a) eq0
private noncomputable def box33 : List (Fin 30) := [3,6,10,14,21,22,29]
private noncomputable def box34 : List (Fin 30) := [3,5,12,15,22,25,27]
private noncomputable def box35 : List (Fin 30) := [4,5,11,15,21,25,27]
private noncomputable def box36 : List (Fin 30) := [5,6,10,14,22,23,27]
private noncomputable def box37 : List (Fin 30) := [5,8,10,12,21,23,27]
private noncomputable def box38 : List (Fin 30) := [2,6,10,15,22,23,29]
private noncomputable def box39 : List (Fin 30) := [2,5,9,15,20,26,29]
private noncomputable def box40 : List (Fin 30) := [2,5,8,14,23,27,29]
private noncomputable def box41 : List (Fin 30) := [2,5,10,15,22,24,29]
private noncomputable def box42 : List (Fin 30) := [3,8,10,14,21,23,27]
private noncomputable def box43 : List (Fin 30) := [3,6,9,15,19,23,29]
private noncomputable def box44 : List (Fin 30) := [2,6,10,19,22,25,27]
private noncomputable def box45 : List (Fin 30) := [3,5,10,15,20,23,29]
private noncomputable def box46 : List (Fin 30) := [3,5,10,12,21,26,29]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(5400,box31),(510,box33),(90,box17),(8370,box32),(1620,box34),(60,box35),(1470,box36),(30,box37),(990,box38),(270,box39),(390,box40),(120,box41),(180,box42),(1740,box43),(750,box44),(660,box45),(750,box46)] [] 5460
private theorem checked4 : leaf4.checkCount tally 6 475020 mask0 pos0 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos0 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq0 checked4
private noncomputable def box47 : List (Fin 30) := [2,7,10,13,14,20,25]
private noncomputable def pos5 := box47 :: pos3
private noncomputable def neg5 := box47 :: neg2
private noncomputable def mask5 := fullMask 1 box47 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box47 ||| a) eq3
private noncomputable def box48 : List (Fin 30) := [1,6,11,17,23,24,29]
private noncomputable def box49 : List (Fin 30) := [3,6,9,18,21,24,27]
private noncomputable def box50 : List (Fin 30) := [4,6,10,15,19,24,27]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(180,box31),(330,box47),(60,box48),(210,box17),(120,box49),(30,box50)] [(30,box0)] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box51 : List (Fin 30) := [3,6,9,13,14,18,25]
private noncomputable def pos7 := box51 :: pos5
private noncomputable def neg7 := box51 :: neg2
private noncomputable def mask7 := fullMask 1 box51 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box51 ||| a) eq5
private noncomputable def box52 : List (Fin 30) := [2,7,11,19,21,23,27]
private noncomputable def box53 : List (Fin 30) := [1,7,11,15,23,24,29]
private noncomputable def box54 : List (Fin 30) := [2,8,11,15,21,24,27]
private noncomputable def box55 : List (Fin 30) := [2,4,10,14,23,26,29]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(90,box31),(270,box51),(120,box52),(60,box53),(210,box17),(30,box54),(90,box16),(60,box55)] [(30,box5)] 210
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box56 : List (Fin 30) := [3,5,7,11,17,20,23]
private noncomputable def pos9 := box56 :: pos7
private noncomputable def neg9 := box56 :: neg2
private noncomputable def mask9 := fullMask 1 box56 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box56 ||| a) eq7
private noncomputable def box57 : List (Fin 30) := [1,6,14,15,20,25,29]
private noncomputable def box58 : List (Fin 30) := [1,12,13,14,21,25,28]
private noncomputable def box59 : List (Fin 30) := [2,4,10,15,22,25,29]
private noncomputable def box60 : List (Fin 30) := [2,4,9,14,25,26,29]
private noncomputable def box61 : List (Fin 30) := [2,4,14,15,19,26,29]
private noncomputable def box62 : List (Fin 30) := [1,8,10,14,22,25,29]
private noncomputable def box63 : List (Fin 30) := [1,9,13,15,19,26,28]
private noncomputable def box64 : List (Fin 30) := [2,9,11,13,22,26,27]
private noncomputable def box65 : List (Fin 30) := [2,9,11,14,22,24,27]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(60,box57),(30,box31),(270,box56),(120,box16),(90,box17),(30,box58),(60,box59),(30,box60),(30,box61),(30,box62),(60,box63),(60,box64),(30,box65)] [] 210
private theorem checked10 : leaf10.checkCount tally 6 475020 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box66 : List (Fin 30) := [2,6,11,13,15,22,24]
private noncomputable def pos11 := box66 :: pos9
private noncomputable def neg11 := box66 :: neg2
private noncomputable def mask11 := fullMask 1 box66 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box66 ||| a) eq9
private noncomputable def box67 : List (Fin 30) := [3,8,10,14,19,22,28]
private noncomputable def box68 : List (Fin 30) := [1,7,10,14,20,27,29]
private noncomputable def box69 : List (Fin 30) := [3,5,9,13,21,24,29]
private noncomputable def box70 : List (Fin 30) := [3,7,10,16,20,23,27]
private noncomputable def leaf12 : SignCertificate.Tree 30 := .leaf [(240,box31),(330,box66),(30,box67),(30,box68),(90,box16),(120,box17),(60,box69),(60,box70)] [(60,box0)] 210
private theorem checked12 : leaf12.checkCount tally 6 475020 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box71 : List (Fin 30) := [1,3,6,13,22,24,26]
private noncomputable def pos13 := box71 :: pos11
private noncomputable def neg13 := box71 :: neg2
private noncomputable def mask13 := fullMask 1 box71 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box71 ||| a) eq11
private noncomputable def box72 : List (Fin 30) := [2,8,11,15,17,23,29]
private noncomputable def box73 : List (Fin 30) := [4,9,10,14,17,20,29]
private noncomputable def box74 : List (Fin 30) := [4,7,10,15,18,20,29]
private noncomputable def box75 : List (Fin 30) := [8,9,11,14,18,23,25]
private noncomputable def box76 : List (Fin 30) := [6,9,11,14,18,20,27]
private noncomputable def box77 : List (Fin 30) := [5,9,12,15,19,21,25]
private noncomputable def box78 : List (Fin 30) := [2,8,10,15,18,23,29]
private noncomputable def box79 : List (Fin 30) := [2,8,11,14,20,23,28]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(60,box72),(300,box71),(180,box17),(60,box73),(60,box74),(30,box75),(90,box76),(60,box16),(30,box77),(30,box78),(30,box79)] [(30,box5)] 210
private theorem checked14 : leaf14.checkCount tally 6 475020 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box80 : List (Fin 30) := [0,5,8,15,18,23,29]
private noncomputable def pos15 := box80 :: pos13
private noncomputable def neg15 := box80 :: neg2
private noncomputable def mask15 : Nat := unionDigits% 30 1 1 seedMask [2,3,7,9,14,23,29] [1,7,11,13,16,20,24] [2,7,10,13,14,20,25] [3,6,9,13,14,18,25] [3,5,7,11,17,20,23] [2,6,11,13,15,22,24] [1,3,6,13,22,24,26] [0,5,8,15,18,23,29]
private theorem cached15 : fullMask 1 box80 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box80 ||| a) eq13).trans cached15
private noncomputable def box81 : List (Fin 30) := [0,6,9,10,22,25,28]
private noncomputable def pos16 := box81 :: pos13
private noncomputable def neg16 := box81 :: neg15
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [2,3,7,9,14,23,29] [1,7,11,13,16,20,24] [2,7,10,13,14,20,25] [3,6,9,13,14,18,25] [3,5,7,11,17,20,23] [2,6,11,13,15,22,24] [1,3,6,13,22,24,26] [0,6,9,10,22,25,28]
private theorem cached16 : fullMask 1 box81 ||| mask13 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box81 ||| a) eq13).trans cached16
private noncomputable def box82 : List (Fin 30) := [2,4,12,15,17,20,26]
private noncomputable def pos17 := box82 :: pos13
private noncomputable def neg17 := box82 :: neg16
private noncomputable def mask17 : Nat := unionDigits% 30 1 1 seedMask [2,3,7,9,14,23,29] [1,7,11,13,16,20,24] [2,7,10,13,14,20,25] [3,6,9,13,14,18,25] [3,5,7,11,17,20,23] [2,6,11,13,15,22,24] [1,3,6,13,22,24,26] [2,4,12,15,17,20,26]
private theorem cached17 : fullMask 1 box82 ||| mask13 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box82 ||| a) eq13).trans cached17
private noncomputable def box83 : List (Fin 30) := [3,10,11,14,21,23,26]
private noncomputable def box84 : List (Fin 30) := [7,9,13,14,21,22,24]
private noncomputable def box85 : List (Fin 30) := [3,7,13,14,19,23,27]
private noncomputable def box86 : List (Fin 30) := [3,6,12,14,21,24,27]
private noncomputable def box87 : List (Fin 30) := [3,7,11,14,19,24,27]
private noncomputable def box88 : List (Fin 30) := [3,8,11,13,20,24,27]
private noncomputable def box89 : List (Fin 30) := [7,9,11,13,21,23,25]
private noncomputable def box90 : List (Fin 30) := [7,10,12,14,18,21,25]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(150,box17),(30,box83),(420,box82),(330,box80),(360,box81),(60,box84),(30,box85),(30,box86),(240,box87),(90,box88),(30,box89),(30,box90)] [] 420
private theorem checked18 : leaf18.checkCount tally 6 475020 mask13 pos13 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos13 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq13 checked18
private noncomputable def box91 : List (Fin 30) := [3,4,6,12,14,21,28]
private noncomputable def pos19 := box91 :: pos17
private noncomputable def neg19 := box91 :: neg16
private noncomputable def mask19 := fullMask 1 box91 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box91 ||| a) eq17
private noncomputable def box92 : List (Fin 30) := [2,7,13,18,20,25,26]
private noncomputable def box93 : List (Fin 30) := [1,6,12,19,21,24,28]
private noncomputable def box94 : List (Fin 30) := [2,10,13,18,20,22,26]
private noncomputable def box95 : List (Fin 30) := [9,10,11,13,19,22,25]
private noncomputable def box96 : List (Fin 30) := [2,11,13,18,21,23,25]
private noncomputable def box97 : List (Fin 30) := [6,7,11,16,20,22,25]
private noncomputable def box98 : List (Fin 30) := [5,7,11,16,18,22,26]
private noncomputable def box99 : List (Fin 30) := [5,7,11,14,20,22,26]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(420,box92),(840,box91),(30,box93),(840,box16),(660,box80),(240,box94),(30,box95),(180,box96),(150,box81),(30,box97),(60,box98),(120,box99)] [] 840
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box100 : List (Fin 30) := [2,6,10,13,20,21,24]
private noncomputable def pos21 := box100 :: pos19
private noncomputable def neg21 := box100 :: neg16
private noncomputable def mask21 := fullMask 1 box100 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box100 ||| a) eq19
private noncomputable def box101 : List (Fin 30) := [1,6,11,14,24,27,28]
private noncomputable def box102 : List (Fin 30) := [3,4,7,16,21,27,29]
private noncomputable def box103 : List (Fin 30) := [3,9,12,14,16,26,27]
private noncomputable def box104 : List (Fin 30) := [3,7,12,13,15,25,29]
private noncomputable def box105 : List (Fin 30) := [3,7,11,12,19,24,28]
private noncomputable def box106 : List (Fin 30) := [4,7,10,12,16,23,29]
private noncomputable def box107 : List (Fin 30) := [3,7,11,15,19,23,27]
private noncomputable def box108 : List (Fin 30) := [4,7,12,14,17,23,27]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(30,box101),(570,box31),(1140,box100),(210,box17),(630,box80),(240,box16),(30,box102),(270,box103),(90,box104),(30,box105),(90,box106),(120,box107),(150,box108)] [] 840
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box109 : List (Fin 30) := [3,5,9,13,15,21,25]
private noncomputable def pos23 := box109 :: pos21
private noncomputable def neg23 := box109 :: neg16
private noncomputable def mask23 := fullMask 1 box109 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box109 ||| a) eq21
private noncomputable def box110 : List (Fin 30) := [2,6,9,14,20,24,29]
private noncomputable def box111 : List (Fin 30) := [2,7,11,14,20,22,29]
private noncomputable def box112 : List (Fin 30) := [2,7,12,17,20,23,27]
private noncomputable def box113 : List (Fin 30) := [1,7,11,14,21,24,29]
private noncomputable def box114 : List (Fin 30) := [1,4,12,18,23,24,29]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(120,box31),(270,box109),(120,box16),(90,box17),(30,box110),(90,box111),(90,box112),(30,box81),(30,box113),(30,box114)] [] 210
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box115 : List (Fin 30) := [2,3,10,14,17,23,27]
private noncomputable def pos25 := box115 :: pos23
private noncomputable def neg25 := box115 :: neg16
private noncomputable def mask25 := fullMask 1 box115 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box115 ||| a) eq23
private noncomputable def box116 : List (Fin 30) := [4,9,12,13,19,22,26]
private noncomputable def box117 : List (Fin 30) := [5,7,13,16,20,21,25]
private noncomputable def box118 : List (Fin 30) := [4,7,13,16,19,21,26]
private noncomputable def box119 : List (Fin 30) := [4,9,11,15,20,22,25]
private noncomputable def box120 : List (Fin 30) := [4,7,12,13,20,24,26]
private noncomputable def box121 : List (Fin 30) := [7,8,11,15,18,20,26]
private noncomputable def box122 : List (Fin 30) := [1,7,11,13,20,25,29]
private noncomputable def box123 : List (Fin 30) := [4,8,9,18,20,22,26]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(30,box116),(210,box115),(120,box17),(150,box80),(120,box81),(30,box117),(60,box118),(30,box119),(60,box120),(30,box121),(30,box122),(30,box123)] [] 210
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box124 : List (Fin 30) := [4,7,11,13,14,17,21]
private noncomputable def pos27 := box124 :: pos25
private noncomputable def neg27 := box124 :: neg16
private noncomputable def mask27 := fullMask 1 box124 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box124 ||| a) eq25
private noncomputable def box125 : List (Fin 30) := [2,6,14,18,21,24,26]
private noncomputable def box126 : List (Fin 30) := [1,3,9,20,25,26,29]
private noncomputable def box127 : List (Fin 30) := [3,9,10,19,20,24,25]
private noncomputable def box128 : List (Fin 30) := [2,6,12,16,19,26,27]
private noncomputable def box129 : List (Fin 30) := [3,5,14,16,19,24,27]
private noncomputable def box130 : List (Fin 30) := [2,5,12,18,20,25,27]
private noncomputable def box131 : List (Fin 30) := [3,6,9,16,21,24,27]
private noncomputable def box132 : List (Fin 30) := [2,3,12,15,22,26,29]
private noncomputable def box133 : List (Fin 30) := [2,3,12,19,23,26,28]
private noncomputable def box134 : List (Fin 30) := [2,3,14,19,21,24,29]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(150,box125),(540,box80),(840,box124),(210,box126),(360,box81),(90,box127),(390,box16),(120,box128),(60,box129),(180,box130),(90,box131),(60,box132),(300,box133),(30,box134),(180,box17)] [] 840
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box135 : List (Fin 30) := [1,5,7,13,15,18,29]
private noncomputable def pos29 := box135 :: pos27
private noncomputable def neg29 := box135 :: neg16
private noncomputable def mask29 := fullMask 1 box135 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box135 ||| a) eq27
private noncomputable def box136 : List (Fin 30) := [2,6,11,16,21,24,27]
private noncomputable def box137 : List (Fin 30) := [2,6,11,14,20,24,28]
private noncomputable def box138 : List (Fin 30) := [3,11,12,14,21,23,25]
private noncomputable def box139 : List (Fin 30) := [3,10,12,18,21,22,24]
private noncomputable def box140 : List (Fin 30) := [3,4,12,19,22,24,27]
private noncomputable def box141 : List (Fin 30) := [2,9,11,16,21,23,26]
private noncomputable def box142 : List (Fin 30) := [2,9,12,16,20,23,26]
private noncomputable def box143 : List (Fin 30) := [3,6,10,16,20,23,27]
private noncomputable def box144 : List (Fin 30) := [2,9,12,14,20,23,27]
private noncomputable def box145 : List (Fin 30) := [3,9,10,14,20,22,27]
private noncomputable def box146 : List (Fin 30) := [4,8,13,14,20,22,25]
private noncomputable def box147 : List (Fin 30) := [3,8,14,16,19,22,25]
private noncomputable def box148 : List (Fin 30) := [4,8,12,17,20,22,24]
private noncomputable def box149 : List (Fin 30) := [4,9,12,16,19,22,24]
private noncomputable def box150 : List (Fin 30) := [2,10,12,17,20,24,25]
private noncomputable def box151 : List (Fin 30) := [3,8,14,18,20,23,24]
private noncomputable def box152 : List (Fin 30) := [3,9,13,16,21,23,24]
private noncomputable def box153 : List (Fin 30) := [3,6,11,17,21,23,26]
private noncomputable def box154 : List (Fin 30) := [3,8,11,14,19,24,26]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(1260,box136),(90,box137),(3570,box135),(2250,box31),(90,box16),(1230,box81),(990,box138),(270,box139),(300,box140),(810,box141),(90,box142),(780,box143),(630,box144),(510,box145),(420,box146),(240,box147),(330,box148),(270,box149),(690,box150),(30,box151),(30,box152),(210,box153),(210,box154)] [] 3570
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box155 : List (Fin 30) := [1,4,6,12,14,26,28]
private noncomputable def pos31 := box155 :: pos29
private noncomputable def neg31 := box155 :: neg16
private noncomputable def mask31 := fullMask 1 box155 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box155 ||| a) eq29
private noncomputable def box156 : List (Fin 30) := [2,6,9,19,21,24,27]
private noncomputable def box157 : List (Fin 30) := [2,6,9,13,20,24,29]
private noncomputable def box158 : List (Fin 30) := [5,7,12,16,19,21,25]
private noncomputable def box159 : List (Fin 30) := [3,7,13,17,19,23,25]
private noncomputable def box160 : List (Fin 30) := [3,10,11,16,20,22,25]
private noncomputable def box161 : List (Fin 30) := [3,9,12,18,21,22,24]
private noncomputable def box162 : List (Fin 30) := [2,10,13,15,20,21,27]
private noncomputable def box163 : List (Fin 30) := [2,9,11,18,21,24,25]
private noncomputable def box164 : List (Fin 30) := [2,7,12,17,20,22,27]
private noncomputable def box165 : List (Fin 30) := [2,7,13,17,19,22,27]
private noncomputable def box166 : List (Fin 30) := [3,9,11,17,19,21,26]
private noncomputable def box167 : List (Fin 30) := [6,8,11,16,19,21,24]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(30,box156),(30,box157),(60,box16),(180,box80),(210,box155),(30,box158),(30,box159),(120,box160),(30,box161),(30,box162),(30,box163),(30,box164),(30,box165),(30,box166),(30,box167)] [] 210
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box168 : List (Fin 30) := [2,8,10,14,16,17,24]
private noncomputable def pos33 := box168 :: pos31
private noncomputable def neg33 := box168 :: neg16
private noncomputable def mask33 : Nat := unionDigits% 30 1 1 mask17 [3,4,6,12,14,21,28] [2,6,10,13,20,21,24] [3,5,9,13,15,21,25] [2,3,10,14,17,23,27] [4,7,11,13,14,17,21] [1,5,7,13,15,18,29] [1,4,6,12,14,26,28] [2,8,10,14,16,17,24]
private theorem cached33 : fullMask 1 box168 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box168 ||| a) eq31).trans cached33
private noncomputable def box169 : List (Fin 30) := [2,4,7,15,21,27,29]
private noncomputable def box170 : List (Fin 30) := [4,7,12,13,19,23,26]
private noncomputable def box171 : List (Fin 30) := [3,4,13,17,21,24,27]
private noncomputable def box172 : List (Fin 30) := [1,6,11,19,21,25,27]
private noncomputable def box173 : List (Fin 30) := [1,7,12,18,20,24,27]
private noncomputable def box174 : List (Fin 30) := [3,6,10,13,20,26,27]
private noncomputable def box175 : List (Fin 30) := [3,6,12,13,19,25,27]
private noncomputable def box176 : List (Fin 30) := [3,6,12,15,20,22,27]
private noncomputable def box177 : List (Fin 30) := [1,3,13,18,21,25,29]
private noncomputable def box178 : List (Fin 30) := [3,7,12,15,20,21,27]
private noncomputable def box179 : List (Fin 30) := [1,5,7,17,22,26,29]
private noncomputable def box180 : List (Fin 30) := [4,7,11,13,20,23,26]
private noncomputable def box181 : List (Fin 30) := [3,5,11,14,21,25,27]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(270,box80),(300,box81),(180,box17),(540,box168),(90,box169),(90,box170),(30,box171),(30,box172),(60,box173),(30,box174),(30,box175),(240,box176),(180,box177),(150,box31),(30,box178),(90,box179),(270,box180),(90,box181)] [] 630
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box182 : List (Fin 30) := [2,4,12,14,17,21,27]
private noncomputable def pos35 := box182 :: pos33
private noncomputable def neg35 := box182 :: neg16
private noncomputable def mask35 := fullMask 1 box182 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box182 ||| a) eq33
private noncomputable def box183 : List (Fin 30) := [7,9,11,15,19,20,24]
private noncomputable def box184 : List (Fin 30) := [3,7,12,13,19,23,27]
private noncomputable def box185 : List (Fin 30) := [3,7,13,17,20,22,25]
private noncomputable def box186 : List (Fin 30) := [3,7,11,14,19,25,26]
private noncomputable def box187 : List (Fin 30) := [2,7,13,19,20,22,26]
private noncomputable def box188 : List (Fin 30) := [3,6,11,16,19,24,26]
private noncomputable def box189 : List (Fin 30) := [4,7,10,13,19,24,26]
private noncomputable def box190 : List (Fin 30) := [3,10,13,16,18,20,26]
private noncomputable def box191 : List (Fin 30) := [3,8,11,13,19,25,26]
private noncomputable def box192 : List (Fin 30) := [1,8,12,13,20,23,29]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(330,box81),(390,box182),(90,box183),(90,box17),(360,box80),(30,box184),(30,box185),(30,box186),(30,box187),(240,box188),(30,box189),(60,box190),(30,box191),(60,box192)] [] 420
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box193 : List (Fin 30) := [2,3,12,17,20,21,25]
private noncomputable def pos37 := box193 :: pos35
private noncomputable def neg37 := box193 :: neg16
private noncomputable def mask37 := fullMask 1 box193 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box193 ||| a) eq35
private noncomputable def box194 : List (Fin 30) := [4,9,11,13,16,22,27]
private noncomputable def box195 : List (Fin 30) := [6,10,13,14,16,19,26]
private noncomputable def box196 : List (Fin 30) := [4,7,10,13,14,24,29]
private noncomputable def box197 : List (Fin 30) := [4,7,12,14,15,26,27]
private noncomputable def box198 : List (Fin 30) := [4,7,13,14,19,20,27]
private noncomputable def box199 : List (Fin 30) := [4,7,9,13,16,24,28]
private noncomputable def box200 : List (Fin 30) := [4,7,9,13,19,23,27]
private noncomputable def box201 : List (Fin 30) := [2,7,13,16,19,24,26]
private noncomputable def box202 : List (Fin 30) := [2,6,11,14,19,24,28]
private noncomputable def box203 : List (Fin 30) := [1,7,13,15,22,24,27]
private noncomputable def box204 : List (Fin 30) := [6,7,11,14,16,23,26]
private noncomputable def box205 : List (Fin 30) := [5,7,11,14,15,24,27]
private noncomputable def box206 : List (Fin 30) := [4,6,11,13,18,24,27]
private noncomputable def box207 : List (Fin 30) := [3,7,10,15,19,24,26]
private noncomputable def box208 : List (Fin 30) := [4,7,10,15,19,22,26]
private noncomputable def box209 : List (Fin 30) := [1,7,11,14,19,26,28]
private noncomputable def box210 : List (Fin 30) := [6,9,11,13,15,23,26]
private noncomputable def box211 : List (Fin 30) := [4,6,9,14,19,24,27]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(16380,box193),(7260,box81),(13530,box80),(5220,box194),(150,box195),(3690,box196),(90,box197),(840,box198),(4200,box16),(3390,box17),(840,box199),(60,box200),(60,box201),(780,box202),(1110,box203),(3360,box204),(300,box205),(2340,box206),(840,box207),(1080,box208),(4950,box209),(270,box210),(3060,box211)] [] 17220
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box212 : List (Fin 30) := [1,2,9,13,20,24,29]
private noncomputable def pos39 := box212 :: pos37
private noncomputable def neg39 := box212 :: neg16
private noncomputable def mask39 := fullMask 1 box212 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box212 ||| a) eq37
private noncomputable def box213 : List (Fin 30) := [6,8,14,16,17,22,23]
private noncomputable def box214 : List (Fin 30) := [4,6,12,15,20,23,25]
private noncomputable def box215 : List (Fin 30) := [4,8,10,15,17,22,26]
private noncomputable def box216 : List (Fin 30) := [4,8,11,15,19,21,25]
private noncomputable def box217 : List (Fin 30) := [4,7,8,15,20,22,27]
private noncomputable def box218 : List (Fin 30) := [3,6,11,17,19,23,26]
private noncomputable def box219 : List (Fin 30) := [2,7,12,17,19,22,27]
private noncomputable def box220 : List (Fin 30) := [4,6,11,13,18,23,27]
private noncomputable def box221 : List (Fin 30) := [3,7,10,14,18,23,27]
private noncomputable def box222 : List (Fin 30) := [5,8,11,15,18,22,24]
private noncomputable def box223 : List (Fin 30) := [3,6,11,14,18,24,27]
private noncomputable def box224 : List (Fin 30) := [5,7,12,15,18,21,25]
private noncomputable def box225 : List (Fin 30) := [5,7,8,14,17,24,27]
private noncomputable def box226 : List (Fin 30) := [5,7,12,14,18,22,25]
private noncomputable def box227 : List (Fin 30) := [5,8,12,14,17,21,25]
private noncomputable def box228 : List (Fin 30) := [4,7,12,14,16,22,27]
private noncomputable def box229 : List (Fin 30) := [3,6,8,15,19,23,28]
private noncomputable def box230 : List (Fin 30) := [4,7,14,15,17,23,25]
private noncomputable def box231 : List (Fin 30) := [5,7,11,15,16,22,26]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(630,box213),(9120,box17),(240,box80),(17190,box212),(3090,box214),(4320,box215),(2100,box216),(1410,box217),(3210,box81),(3960,box31),(4830,box218),(240,box219),(240,box220),(7170,box221),(270,box222),(4290,box223),(450,box224),(720,box225),(1140,box16),(810,box226),(1500,box227),(2220,box228),(1140,box229),(90,box230),(4320,box231)] [] 17430
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box232 : List (Fin 30) := [3,6,10,11,17,20,27]
private noncomputable def pos41 := box232 :: pos39
private noncomputable def neg41 := box232 :: neg16
private noncomputable def mask41 := fullMask 1 box232 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box232 ||| a) eq39
private noncomputable def box233 : List (Fin 30) := [4,7,12,16,18,22,24]
private noncomputable def box234 : List (Fin 30) := [1,4,9,15,22,25,29]
private noncomputable def box235 : List (Fin 30) := [2,7,14,15,19,23,26]
private noncomputable def box236 : List (Fin 30) := [2,4,12,14,22,23,29]
private noncomputable def box237 : List (Fin 30) := [2,9,12,14,18,24,26]
private noncomputable def box238 : List (Fin 30) := [2,10,13,16,20,23,24]
private noncomputable def box239 : List (Fin 30) := [4,7,9,13,19,23,26]
private noncomputable def box240 : List (Fin 30) := [4,7,9,13,16,24,27]
private noncomputable def box241 : List (Fin 30) := [3,7,13,14,19,24,25]
private noncomputable def box242 : List (Fin 30) := [3,7,12,14,21,23,25]
private noncomputable def box243 : List (Fin 30) := [2,7,12,14,21,24,26]
private noncomputable def box244 : List (Fin 30) := [1,8,12,13,22,25,27]
private noncomputable def box245 : List (Fin 30) := [2,8,11,14,22,23,26]
private noncomputable def box246 : List (Fin 30) := [3,9,12,14,19,22,25]
private noncomputable def box247 : List (Fin 30) := [1,8,13,19,22,23,25]
private noncomputable def box248 : List (Fin 30) := [4,8,13,14,19,20,25]
private noncomputable def box249 : List (Fin 30) := [2,8,11,13,19,24,27]
private noncomputable def box250 : List (Fin 30) := [3,7,12,16,19,22,25]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(12930,box232),(270,box16),(3930,box81),(8670,box17),(3990,box31),(8730,box80),(300,box233),(6270,box234),(1590,box235),(1590,box236),(2970,box237),(2250,box238),(300,box239),(2730,box240),(300,box241),(600,box242),(7320,box243),(210,box244),(420,box245),(390,box246),(1110,box247),(1410,box248),(450,box249),(2370,box250)] [] 16590
private theorem checked42 : leaf42.checkCount tally 6 475020 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box251 : List (Fin 30) := [2,3,7,13,24,26,27]
private noncomputable def pos43 := box251 :: pos41
private noncomputable def neg43 := box251 :: neg16
private noncomputable def mask43 := fullMask 1 box251 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box251 ||| a) eq41
private noncomputable def box252 : List (Fin 30) := [1,5,10,14,17,26,29]
private noncomputable def box253 : List (Fin 30) := [4,9,11,15,18,22,23]
private noncomputable def box254 : List (Fin 30) := [4,9,10,15,17,21,25]
private noncomputable def box255 : List (Fin 30) := [4,9,11,14,18,21,24]
private noncomputable def box256 : List (Fin 30) := [4,7,11,16,19,20,25]
private noncomputable def box257 : List (Fin 30) := [4,10,12,14,17,19,25]
private noncomputable def box258 : List (Fin 30) := [3,10,13,14,19,20,25]
private noncomputable def box259 : List (Fin 30) := [4,8,11,14,19,20,25]
private noncomputable def box260 : List (Fin 30) := [2,7,10,14,16,22,29]
private noncomputable def box261 : List (Fin 30) := [2,10,11,14,17,19,29]
private noncomputable def box262 : List (Fin 30) := [3,7,11,13,19,22,27]
private noncomputable def box263 : List (Fin 30) := [3,6,9,16,20,22,27]
private noncomputable def box264 : List (Fin 30) := [1,9,11,17,21,22,26]
private noncomputable def box265 : List (Fin 30) := [1,10,14,16,17,22,27]
private noncomputable def box266 : List (Fin 30) := [4,10,13,15,17,20,23]
private noncomputable def box267 : List (Fin 30) := [6,9,11,14,17,19,24]
private noncomputable def box268 : List (Fin 30) := [6,10,11,13,19,20,23]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(1740,box81),(4140,box17),(150,box252),(4740,box251),(570,box253),(4590,box80),(840,box254),(720,box255),(120,box256),(1740,box257),(150,box258),(1290,box259),(630,box260),(510,box261),(390,box262),(600,box263),(990,box264),(150,box265),(600,box266),(420,box267),(120,box268)] [] 5880
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box269 : List (Fin 30) := [1,9,12,16,19,22,25]
private noncomputable def box270 : List (Fin 30) := [1,9,12,15,17,24,26]
private noncomputable def box271 : List (Fin 30) := [1,8,11,13,16,22,29]
private noncomputable def box272 : List (Fin 30) := [1,3,7,16,22,26,29]
private noncomputable def box273 : List (Fin 30) := [1,3,7,13,25,28,29]
private noncomputable def box274 : List (Fin 30) := [2,3,7,14,23,26,29]
private noncomputable def box275 : List (Fin 30) := [3,4,8,12,17,25,29]
private noncomputable def box276 : List (Fin 30) := [3,4,12,16,18,24,27]
private noncomputable def box277 : List (Fin 30) := [4,9,11,15,17,18,25]
private noncomputable def box278 : List (Fin 30) := [3,6,7,14,21,24,27]
private noncomputable def box279 : List (Fin 30) := [3,7,11,13,15,24,27]
private noncomputable def box280 : List (Fin 30) := [3,7,13,17,19,21,23]
private noncomputable def box281 : List (Fin 30) := [3,8,12,15,19,21,23]
private noncomputable def box282 : List (Fin 30) := [3,7,12,15,20,21,24]
private noncomputable def box283 : List (Fin 30) := [2,5,10,16,17,21,29]
private noncomputable def box284 : List (Fin 30) := [2,5,10,14,21,24,27]
private noncomputable def box285 : List (Fin 30) := [2,6,11,14,20,23,27]
private noncomputable def box286 : List (Fin 30) := [4,7,10,13,19,20,26]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(4950,box269),(6690,box270),(4290,box271),(1740,box272),(480,box273),(2370,box274),(8310,box81),(5820,box275),(180,box276),(4800,box277),(6810,box31),(2970,box278),(2190,box279),(3150,box280),(750,box281),(4710,box282),(2970,box283),(5940,box284),(6690,box80),(8760,box17),(13080,box285),(6750,box286)] [] 24360
private theorem checked45 : leaf45.checkCount tally 6 475020 mask43 pos43 neg16 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq43 checked45
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg16 := SignCertificate.splitExcludes box251 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg16 := SignCertificate.splitExcludes box232 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg16 := SignCertificate.splitExcludes box212 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg16 := SignCertificate.splitExcludes box193 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg16 := SignCertificate.splitExcludes box182 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg16 := SignCertificate.splitExcludes box168 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg16 := SignCertificate.splitExcludes box155 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg16 := SignCertificate.splitExcludes box135 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg16 := SignCertificate.splitExcludes box124 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg16 := SignCertificate.splitExcludes box115 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg16 := SignCertificate.splitExcludes box109 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg16 := SignCertificate.splitExcludes box100 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg16 := SignCertificate.splitExcludes box91 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos13 neg16 := SignCertificate.splitExcludes box82 (by decide) ok19 ok18
private noncomputable def box287 : List (Fin 30) := [1,4,6,9,11,26,29]
private noncomputable def pos46 := box287 :: pos16
private noncomputable def neg46 := box287 :: neg15
private noncomputable def mask46 := fullMask 1 box287 ||| mask16
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box287 ||| a) eq16
private noncomputable def box288 : List (Fin 30) := [2,7,14,17,21,23,26]
private noncomputable def box289 : List (Fin 30) := [6,9,13,14,19,22,24]
private noncomputable def box290 : List (Fin 30) := [4,5,13,14,20,24,27]
private noncomputable def box291 : List (Fin 30) := [3,10,14,15,20,22,25]
private noncomputable def box292 : List (Fin 30) := [3,7,14,17,20,23,25]
private noncomputable def box293 : List (Fin 30) := [3,8,10,15,18,23,27]
private noncomputable def box294 : List (Fin 30) := [2,8,13,15,18,24,27]
private noncomputable def box295 : List (Fin 30) := [2,10,14,17,21,23,25]
private noncomputable def box296 : List (Fin 30) := [2,7,10,14,21,24,28]
private noncomputable def box297 : List (Fin 30) := [2,8,10,14,21,23,28]
private noncomputable def box298 : List (Fin 30) := [6,8,12,15,20,22,24]
private noncomputable def box299 : List (Fin 30) := [3,7,12,18,22,23,25]
private noncomputable def box300 : List (Fin 30) := [2,7,12,16,20,23,27]
private noncomputable def box301 : List (Fin 30) := [2,7,11,17,20,23,27]
private noncomputable def box302 : List (Fin 30) := [2,7,12,18,21,22,27]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(120,box288),(5340,box287),(840,box289),(30,box290),(1590,box291),(5310,box17),(120,box80),(2040,box292),(780,box293),(2370,box294),(1530,box16),(690,box295),(90,box296),(60,box297),(600,box298),(1140,box299),(390,box300),(120,box301),(240,box302)] [] 5460
private theorem checked47 : leaf47.checkCount tally 6 475020 mask16 pos16 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos16 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq16 checked47
private noncomputable def box303 : List (Fin 30) := [1,3,9,14,16,20,28]
private noncomputable def pos48 := box303 :: pos46
private noncomputable def neg48 := box303 :: neg15
private noncomputable def mask48 := fullMask 1 box303 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box303 ||| a) eq46
private noncomputable def box304 : List (Fin 30) := [2,7,12,19,21,23,26]
private noncomputable def box305 : List (Fin 30) := [2,7,12,17,21,22,27]
private noncomputable def box306 : List (Fin 30) := [2,6,10,11,22,27,29]
private noncomputable def box307 : List (Fin 30) := [5,10,11,15,20,22,24]
private noncomputable def box308 : List (Fin 30) := [4,10,12,16,19,22,24]
private noncomputable def box309 : List (Fin 30) := [4,6,12,13,18,25,27]
private noncomputable def box310 : List (Fin 30) := [7,10,11,13,19,22,25]
private noncomputable def box311 : List (Fin 30) := [5,7,11,12,21,25,26]
private noncomputable def box312 : List (Fin 30) := [5,6,11,15,21,22,26]
private noncomputable def box313 : List (Fin 30) := [4,7,10,13,21,25,26]
private noncomputable def box314 : List (Fin 30) := [5,7,11,13,20,23,26]
private noncomputable def box315 : List (Fin 30) := [6,7,11,12,21,24,26]
private noncomputable def box316 : List (Fin 30) := [5,6,11,13,22,25,26]
private noncomputable def box317 : List (Fin 30) := [2,6,10,17,22,24,27]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(570,box304),(30,box305),(60,box306),(30,box307),(210,box308),(1770,box303),(510,box309),(240,box310),(1110,box80),(360,box16),(30,box311),(30,box312),(450,box313),(30,box314),(120,box315),(240,box316),(510,box317)] [] 1470
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box318 : List (Fin 30) := [2,4,7,11,17,25,27]
private noncomputable def pos50 := box318 :: pos48
private noncomputable def neg50 := box318 :: neg15
private noncomputable def mask50 := fullMask 1 box318 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box318 ||| a) eq48
private noncomputable def box319 : List (Fin 30) := [6,9,10,15,21,23,24]
private noncomputable def box320 : List (Fin 30) := [2,10,12,14,23,24,26]
private noncomputable def box321 : List (Fin 30) := [3,9,12,14,20,22,26]
private noncomputable def box322 : List (Fin 30) := [1,10,11,13,23,24,29]
private noncomputable def box323 : List (Fin 30) := [1,9,12,13,22,24,29]
private noncomputable def box324 : List (Fin 30) := [1,8,10,13,23,25,29]
private noncomputable def box325 : List (Fin 30) := [5,8,13,14,21,23,24]
private noncomputable def box326 : List (Fin 30) := [4,7,10,14,19,24,26]
private noncomputable def box327 : List (Fin 30) := [5,9,10,13,19,22,26]
private noncomputable def box328 : List (Fin 30) := [3,6,9,13,22,24,28]
private noncomputable def box329 : List (Fin 30) := [3,10,13,17,20,23,24]
private noncomputable def box330 : List (Fin 30) := [3,6,10,20,22,23,26]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(1230,box318),(930,box17),(90,box319),(1170,box80),(330,box16),(30,box320),(1050,box321),(30,box322),(30,box323),(30,box324),(150,box325),(30,box326),(90,box327),(30,box328),(120,box329),(60,box330)] [] 1260
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box331 : List (Fin 30) := [1,3,8,14,19,23,27]
private noncomputable def pos52 := box331 :: pos50
private noncomputable def neg52 := box331 :: neg15
private noncomputable def mask52 := fullMask 1 box331 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box331 ||| a) eq50
private noncomputable def box332 : List (Fin 30) := [2,7,10,13,17,26,29]
private noncomputable def box333 : List (Fin 30) := [6,7,11,13,17,25,26]
private noncomputable def box334 : List (Fin 30) := [2,6,10,15,20,22,29]
private noncomputable def box335 : List (Fin 30) := [5,10,12,13,17,21,26]
private noncomputable def box336 : List (Fin 30) := [7,9,11,13,18,22,25]
private noncomputable def box337 : List (Fin 30) := [4,8,11,16,18,22,25]
private noncomputable def box338 : List (Fin 30) := [4,7,12,16,17,22,26]
private noncomputable def box339 : List (Fin 30) := [4,7,10,17,18,22,26]
private noncomputable def box340 : List (Fin 30) := [2,6,11,12,20,25,29]
private noncomputable def box341 : List (Fin 30) := [2,6,10,13,20,24,29]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(30,box332),(300,box331),(120,box17),(90,box333),(90,box80),(30,box334),(30,box335),(30,box336),(60,box337),(30,box338),(30,box339),(30,box340),(30,box341)] [] 210
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box342 : List (Fin 30) := [1,2,7,10,15,27,29]
private noncomputable def pos54 := box342 :: pos52
private noncomputable def neg54 := box342 :: neg15
private noncomputable def mask54 := fullMask 1 box342 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box342 ||| a) eq52
private noncomputable def box343 : List (Fin 30) := [6,9,13,14,17,23,24]
private noncomputable def box344 : List (Fin 30) := [3,8,12,18,21,23,24]
private noncomputable def box345 : List (Fin 30) := [2,8,12,19,22,23,25]
private noncomputable def box346 : List (Fin 30) := [3,7,12,17,20,23,25]
private noncomputable def box347 : List (Fin 30) := [3,6,13,18,20,24,25]
private noncomputable def box348 : List (Fin 30) := [3,6,12,19,22,23,25]
private noncomputable def box349 : List (Fin 30) := [3,9,12,15,19,21,26]
private noncomputable def box350 : List (Fin 30) := [5,9,11,14,20,22,24]
private noncomputable def box351 : List (Fin 30) := [4,9,12,14,18,22,25]
private noncomputable def box352 : List (Fin 30) := [4,9,13,14,17,23,25]
private noncomputable def box353 : List (Fin 30) := [4,9,11,14,18,23,25]
private noncomputable def box354 : List (Fin 30) := [5,6,9,13,20,24,27]
private noncomputable def box355 : List (Fin 30) := [4,7,9,13,20,23,27]
private noncomputable def box356 : List (Fin 30) := [3,8,11,17,19,23,25]
private noncomputable def box357 : List (Fin 30) := [3,8,11,13,21,24,26]
private noncomputable def box358 : List (Fin 30) := [4,6,10,15,20,23,26]
private noncomputable def box359 : List (Fin 30) := [3,6,13,16,21,22,26]
private noncomputable def box360 : List (Fin 30) := [3,6,12,17,19,23,26]
private noncomputable def box361 : List (Fin 30) := [3,8,11,14,20,23,26]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(3420,box31),(750,box343),(8940,box342),(90,box344),(720,box345),(90,box346),(2730,box347),(60,box348),(60,box349),(720,box80),(4620,box350),(6240,box17),(1380,box337),(990,box351),(2190,box352),(330,box353),(90,box354),(630,box355),(1170,box356),(1380,box357),(720,box358),(1890,box359),(1410,box360),(780,box361)] [] 9660
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box362 : List (Fin 30) := [2,4,10,13,17,22,27]
private noncomputable def pos56 := box362 :: pos54
private noncomputable def neg56 := box362 :: neg15
private noncomputable def mask56 := fullMask 1 box362 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box362 ||| a) eq54
private noncomputable def box363 : List (Fin 30) := [3,7,12,14,20,23,26]
private noncomputable def box364 : List (Fin 30) := [6,9,11,12,19,24,25]
private noncomputable def box365 : List (Fin 30) := [1,6,9,19,24,25,28]
private noncomputable def box366 : List (Fin 30) := [5,8,9,14,21,24,25]
private noncomputable def box367 : List (Fin 30) := [3,7,9,13,19,24,28]
private noncomputable def box368 : List (Fin 30) := [1,9,12,20,21,24,26]
private noncomputable def box369 : List (Fin 30) := [3,7,9,16,21,24,26]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(420,box362),(60,box363),(270,box17),(420,box80),(60,box364),(270,box186),(30,box365),(60,box366),(30,box367),(90,box16),(30,box368),(60,box369)] [] 420
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box370 : List (Fin 30) := [2,6,12,14,16,21,24]
private noncomputable def pos58 := box370 :: pos56
private noncomputable def neg58 := box370 :: neg15
private noncomputable def mask58 := fullMask 1 box370 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box370 ||| a) eq56
private noncomputable def box371 : List (Fin 30) := [3,9,11,13,19,22,27]
private noncomputable def box372 : List (Fin 30) := [4,7,10,13,18,23,27]
private noncomputable def box373 : List (Fin 30) := [3,7,11,16,20,24,25]
private noncomputable def box374 : List (Fin 30) := [4,7,10,11,20,23,28]
private noncomputable def box375 : List (Fin 30) := [1,7,10,19,22,25,27]
private noncomputable def box376 : List (Fin 30) := [6,8,10,13,20,22,25]
private noncomputable def box377 : List (Fin 30) := [5,6,11,13,19,25,26]
private noncomputable def box378 : List (Fin 30) := [3,7,9,11,18,25,29]
private noncomputable def box379 : List (Fin 30) := [3,7,10,13,17,25,28]
private noncomputable def box380 : List (Fin 30) := [3,7,11,12,21,25,27]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(360,box31),(390,box80),(420,box370),(210,box371),(30,box372),(30,box373),(30,box374),(90,box375),(30,box376),(30,box377),(30,box207),(30,box378),(30,box379),(90,box380)] [] 420
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box381 : List (Fin 30) := [1,6,9,11,14,20,29]
private noncomputable def pos60 := box381 :: pos58
private noncomputable def neg60 := box381 :: neg15
private noncomputable def mask60 : Nat := unionDigits% 30 1 1 mask16 [1,4,6,9,11,26,29] [1,3,9,14,16,20,28] [2,4,7,11,17,25,27] [1,3,8,14,19,23,27] [1,2,7,10,15,27,29] [2,4,10,13,17,22,27] [2,6,12,14,16,21,24] [1,6,9,11,14,20,29]
private theorem cached60 : fullMask 1 box381 ||| mask58 = mask60 := by decide +kernel
private theorem eq60 : fullUnion 1 pos60 = mask60 := (congrArg (fun a => fullMask 1 box381 ||| a) eq58).trans cached60
private noncomputable def box382 : List (Fin 30) := [4,5,12,15,19,25,26]
private noncomputable def box383 : List (Fin 30) := [2,5,10,18,23,24,27]
private noncomputable def box384 : List (Fin 30) := [3,5,9,16,22,24,27]
private noncomputable def box385 : List (Fin 30) := [2,4,12,18,23,25,27]
private noncomputable def box386 : List (Fin 30) := [4,7,10,15,20,23,25]
private noncomputable def box387 : List (Fin 30) := [3,7,13,15,19,24,25]
private noncomputable def box388 : List (Fin 30) := [2,7,13,15,19,23,27]
private noncomputable def box389 : List (Fin 30) := [2,7,13,17,21,22,26]
private noncomputable def box390 : List (Fin 30) := [4,10,11,13,19,22,25]
private noncomputable def box391 : List (Fin 30) := [2,5,13,15,22,25,27]
private noncomputable def box392 : List (Fin 30) := [4,8,12,13,20,22,25]
private noncomputable def box393 : List (Fin 30) := [3,9,13,16,19,22,24]
private noncomputable def box394 : List (Fin 30) := [3,5,13,16,21,23,26]
private noncomputable def box395 : List (Fin 30) := [3,7,12,15,21,23,25]
private noncomputable def box396 : List (Fin 30) := [3,8,10,15,21,24,25]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(30,box382),(420,box381),(150,box17),(90,box16),(270,box31),(90,box383),(90,box384),(30,box385),(30,box386),(60,box387),(90,box388),(90,box389),(30,box390),(30,box391),(30,box392),(60,box393),(30,box394),(150,box395),(30,box396)] [] 420
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box397 : List (Fin 30) := [2,9,11,13,15,20,24]
private noncomputable def pos62 := box397 :: pos60
private noncomputable def neg62 := box397 :: neg15
private noncomputable def mask62 := fullMask 1 box397 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box397 ||| a) eq60
private noncomputable def box398 : List (Fin 30) := [2,6,8,14,19,25,29]
private noncomputable def box399 : List (Fin 30) := [3,6,10,14,22,25,26]
private noncomputable def box400 : List (Fin 30) := [3,4,12,18,22,23,27]
private noncomputable def box401 : List (Fin 30) := [3,7,10,12,17,23,29]
private noncomputable def box402 : List (Fin 30) := [4,6,7,10,21,27,29]
private noncomputable def box403 : List (Fin 30) := [4,7,10,14,17,22,27]
private noncomputable def box404 : List (Fin 30) := [4,7,10,14,20,23,25]
private noncomputable def box405 : List (Fin 30) := [1,4,7,18,23,27,29]
private noncomputable def box406 : List (Fin 30) := [3,6,7,17,23,25,27]
private noncomputable def box407 : List (Fin 30) := [3,6,11,12,22,25,27]
private noncomputable def box408 : List (Fin 30) := [3,7,12,13,20,22,27]
private noncomputable def box409 : List (Fin 30) := [3,7,11,13,21,22,27]
private noncomputable def box410 : List (Fin 30) := [1,7,10,19,22,24,27]
private noncomputable def box411 : List (Fin 30) := [1,7,12,19,21,25,26]
private noncomputable def box412 : List (Fin 30) := [1,6,12,17,21,25,27]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(330,box398),(2130,box399),(3660,box397),(2430,box17),(1890,box80),(2100,box31),(30,box400),(390,box401),(120,box402),(600,box403),(420,box404),(720,box405),(540,box406),(60,box407),(570,box408),(270,box409),(330,box410),(30,box411),(480,box412)] [] 3990
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box413 : List (Fin 30) := [3,5,6,10,13,22,29]
private noncomputable def pos64 := box413 :: pos62
private noncomputable def neg64 := box413 :: neg15
private noncomputable def mask64 := fullMask 1 box413 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box413 ||| a) eq62
private noncomputable def box414 : List (Fin 30) := [2,10,12,15,21,23,25]
private noncomputable def box415 : List (Fin 30) := [2,8,15,16,19,23,25]
private noncomputable def box416 : List (Fin 30) := [2,9,11,16,21,24,25]
private noncomputable def box417 : List (Fin 30) := [1,7,13,17,20,23,27]
private noncomputable def box418 : List (Fin 30) := [1,11,14,18,20,23,25]
private noncomputable def box419 : List (Fin 30) := [2,8,12,15,19,23,26]
private noncomputable def box420 : List (Fin 30) := [2,7,13,15,20,23,26]
private noncomputable def box421 : List (Fin 30) := [4,7,12,14,20,21,25]
private noncomputable def box422 : List (Fin 30) := [1,8,13,15,20,24,27]
private noncomputable def box423 : List (Fin 30) := [2,7,12,15,18,24,27]
private noncomputable def box424 : List (Fin 30) := [2,9,11,17,21,23,25]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(150,box31),(210,box413),(30,box414),(30,box415),(30,box416),(30,box417),(30,box418),(90,box16),(30,box419),(30,box420),(60,box17),(60,box421),(60,box422),(30,box423),(30,box424)] [] 210
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box425 : List (Fin 30) := [1,7,10,15,19,21,25]
private noncomputable def pos66 := box425 :: pos64
private noncomputable def neg66 := box425 :: neg15
private noncomputable def mask66 := fullMask 1 box425 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box425 ||| a) eq64
private noncomputable def box426 : List (Fin 30) := [4,7,9,13,17,23,27]
private noncomputable def box427 : List (Fin 30) := [3,5,12,14,19,24,27]
private noncomputable def box428 : List (Fin 30) := [3,6,11,13,19,24,27]
private noncomputable def box429 : List (Fin 30) := [4,6,11,14,17,22,27]
private noncomputable def box430 : List (Fin 30) := [3,6,9,14,21,23,27]
private noncomputable def box431 : List (Fin 30) := [3,6,9,12,17,24,29]
private noncomputable def box432 : List (Fin 30) := [3,9,12,14,17,22,26]
private noncomputable def box433 : List (Fin 30) := [3,9,11,14,17,23,26]
private noncomputable def box434 : List (Fin 30) := [2,4,9,14,20,26,29]
private noncomputable def box435 : List (Fin 30) := [2,8,11,13,20,24,27]
private noncomputable def box436 : List (Fin 30) := [2,6,11,13,20,24,28]
private noncomputable def box437 : List (Fin 30) := [4,6,12,14,16,23,27]
private noncomputable def box438 : List (Fin 30) := [2,5,12,16,20,24,27]
private noncomputable def box439 : List (Fin 30) := [2,5,9,12,23,27,28]
private noncomputable def box440 : List (Fin 30) := [3,5,9,13,22,26,27]
private noncomputable def box441 : List (Fin 30) := [3,6,9,12,22,23,28]
private noncomputable def box442 : List (Fin 30) := [3,9,11,13,16,22,28]
private noncomputable def box443 : List (Fin 30) := [2,3,11,16,20,25,29]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(60,box426),(10020,box425),(2040,box236),(60,box16),(6000,box80),(4080,box31),(660,box427),(1830,box428),(1590,box429),(150,box430),(960,box431),(3270,box432),(60,box433),(1020,box434),(1020,box435),(4170,box436),(1290,box437),(1380,box438),(390,box439),(1650,box440),(90,box441),(1350,box442),(60,box443)] [] 10080
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box444 : List (Fin 30) := [6,7,10,12,14,20,24]
private noncomputable def pos68 := box444 :: pos66
private noncomputable def neg68 := box444 :: neg15
private noncomputable def mask68 := fullMask 1 box444 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box444 ||| a) eq66
private noncomputable def box445 : List (Fin 30) := [2,4,11,16,22,25,27]
private noncomputable def box446 : List (Fin 30) := [3,9,10,13,19,21,27]
private noncomputable def box447 : List (Fin 30) := [3,9,13,15,17,19,27]
private noncomputable def box448 : List (Fin 30) := [1,3,9,17,21,26,29]
private noncomputable def box449 : List (Fin 30) := [2,9,13,16,19,22,25]
private noncomputable def box450 : List (Fin 30) := [2,3,11,17,21,25,28]
private noncomputable def box451 : List (Fin 30) := [1,3,12,18,23,25,28]
private noncomputable def box452 : List (Fin 30) := [3,6,11,14,20,23,26]
private noncomputable def box453 : List (Fin 30) := [1,3,11,19,20,25,29]
private noncomputable def box454 : List (Fin 30) := [1,3,15,21,23,25,27]
private noncomputable def box455 : List (Fin 30) := [2,6,11,13,21,25,27]
private noncomputable def box456 : List (Fin 30) := [2,7,13,15,19,23,26]
private noncomputable def box457 : List (Fin 30) := [1,11,13,15,19,25,26]
private noncomputable def box458 : List (Fin 30) := [3,9,11,15,21,22,24]
private noncomputable def box459 : List (Fin 30) := [3,10,11,13,17,23,26]
private noncomputable def box460 : List (Fin 30) := [1,3,11,14,22,27,29]
private noncomputable def box461 : List (Fin 30) := [3,8,9,13,20,22,27]
private noncomputable def box462 : List (Fin 30) := [1,3,13,21,23,26,27]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(2610,box445),(3570,box80),(390,box446),(390,box447),(1680,box17),(4740,box444),(1230,box448),(2640,box31),(990,box449),(720,box450),(210,box451),(90,box452),(30,box453),(180,box454),(420,box455),(510,box456),(90,box457),(510,box458),(240,box459),(420,box460),(390,box461),(450,box462)] [] 5250
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box463 : List (Fin 30) := [1,10,11,15,20,23,26]
private noncomputable def box464 : List (Fin 30) := [2,9,13,16,19,20,25]
private noncomputable def box465 : List (Fin 30) := [2,9,12,14,15,25,27]
private noncomputable def box466 : List (Fin 30) := [4,7,10,14,15,24,26]
private noncomputable def box467 : List (Fin 30) := [2,7,11,14,17,24,27]
private noncomputable def box468 : List (Fin 30) := [4,7,12,13,17,22,25]
private noncomputable def box469 : List (Fin 30) := [3,8,10,13,20,22,25]
private noncomputable def box470 : List (Fin 30) := [2,6,8,13,19,22,29]
private noncomputable def box471 : List (Fin 30) := [2,6,11,14,21,23,26]
private noncomputable def box472 : List (Fin 30) := [2,4,8,12,21,24,29]
private noncomputable def box473 : List (Fin 30) := [3,7,9,12,19,24,26]
private noncomputable def box474 : List (Fin 30) := [1,8,9,15,20,25,27]
private noncomputable def box475 : List (Fin 30) := [3,6,9,13,19,22,27]
private noncomputable def box476 : List (Fin 30) := [3,6,9,14,18,22,27]
private noncomputable def box477 : List (Fin 30) := [3,7,9,15,19,20,27]
private noncomputable def box478 : List (Fin 30) := [1,4,11,16,18,24,29]
private noncomputable def box479 : List (Fin 30) := [1,6,7,13,21,25,29]
private noncomputable def box480 : List (Fin 30) := [1,4,7,16,22,24,29]
private noncomputable def box481 : List (Fin 30) := [1,4,6,16,23,25,29]
private noncomputable def box482 : List (Fin 30) := [1,6,10,14,16,25,29]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(4290,box463),(150,box464),(7770,box17),(4410,box31),(120,box465),(1080,box466),(5370,box467),(2400,box468),(5340,box469),(1110,box470),(2010,box471),(1500,box472),(390,box473),(240,box474),(2280,box475),(2850,box476),(1320,box477),(510,box478),(900,box479),(4410,box80),(720,box480),(1560,box481),(1470,box482)] [] 12180
private theorem checked70 : leaf70.checkCount tally 6 475020 mask68 pos68 neg15 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg15 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq68 checked70
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg15 := SignCertificate.splitExcludes box444 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg15 := SignCertificate.splitExcludes box425 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg15 := SignCertificate.splitExcludes box413 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg15 := SignCertificate.splitExcludes box397 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg15 := SignCertificate.splitExcludes box381 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg15 := SignCertificate.splitExcludes box370 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg15 := SignCertificate.splitExcludes box362 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg15 := SignCertificate.splitExcludes box342 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg15 := SignCertificate.splitExcludes box331 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg15 := SignCertificate.splitExcludes box318 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg15 := SignCertificate.splitExcludes box303 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos16 neg15 := SignCertificate.splitExcludes box287 (by decide) ok48 ok47
private theorem ok16 : SignCertificate.Excludes 29 6 pos13 neg15 := SignCertificate.splitExcludes box81 (by decide) ok46 ok17
private noncomputable def box483 : List (Fin 30) := [0,5,8,14,22,25,28]
private noncomputable def pos71 := box483 :: pos15
private noncomputable def neg71 := box483 :: neg2
private noncomputable def mask71 := fullMask 1 box483 ||| mask15
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box483 ||| a) eq15
private noncomputable def box484 : List (Fin 30) := [2,4,7,15,18,20,26]
private noncomputable def pos72 := box484 :: pos15
private noncomputable def neg72 := box484 :: neg71
private noncomputable def mask72 := fullMask 1 box484 ||| mask15
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box484 ||| a) eq15
private noncomputable def box485 : List (Fin 30) := [3,6,11,14,20,21,29]
private noncomputable def box486 : List (Fin 30) := [6,9,12,14,19,23,24]
private noncomputable def box487 : List (Fin 30) := [3,6,10,11,23,24,29]
private noncomputable def box488 : List (Fin 30) := [3,6,11,13,20,22,29]
private noncomputable def box489 : List (Fin 30) := [1,9,12,13,23,24,29]
private noncomputable def box490 : List (Fin 30) := [3,8,12,13,19,23,27]
private noncomputable def box491 : List (Fin 30) := [3,8,11,13,17,22,29]
private noncomputable def box492 : List (Fin 30) := [8,10,11,13,18,23,25]
private noncomputable def box493 : List (Fin 30) := [6,10,12,13,18,23,25]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(60,box485),(300,box16),(420,box484),(180,box17),(330,box483),(30,box486),(60,box487),(120,box488),(30,box489),(120,box490),(60,box491),(30,box492),(60,box493)] [] 420
private theorem checked73 : leaf73.checkCount tally 6 475020 mask15 pos15 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos15 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq15 checked73
private noncomputable def box494 : List (Fin 30) := [1,6,8,10,14,24,27]
private noncomputable def pos74 := box494 :: pos72
private noncomputable def neg74 := box494 :: neg71
private noncomputable def mask74 := fullMask 1 box494 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box494 ||| a) eq72
private noncomputable def box495 : List (Fin 30) := [2,7,11,17,22,25,26]
private noncomputable def box496 : List (Fin 30) := [4,10,13,15,18,21,25]
private noncomputable def box497 : List (Fin 30) := [4,8,14,15,20,21,25]
private noncomputable def box498 : List (Fin 30) := [3,7,13,17,21,23,25]
private noncomputable def box499 : List (Fin 30) := [3,7,12,15,20,23,26]
private noncomputable def box500 : List (Fin 30) := [3,7,11,16,20,23,26]
private noncomputable def box501 : List (Fin 30) := [3,4,14,17,20,22,29]
private noncomputable def box502 : List (Fin 30) := [2,4,12,18,21,23,29]
private noncomputable def box503 : List (Fin 30) := [3,9,11,17,20,23,25]
private noncomputable def box504 : List (Fin 30) := [3,9,12,17,20,22,25]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(60,box495),(270,box31),(840,box17),(180,box496),(60,box497),(1110,box494),(30,box498),(210,box499),(300,box500),(60,box501),(270,box502),(30,box503),(210,box504)] [(30,box5)] 840
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box505 : List (Fin 30) := [1,2,4,9,21,26,29]
private noncomputable def pos76 := box505 :: pos74
private noncomputable def neg76 := box505 :: neg71
private noncomputable def mask76 := fullMask 1 box505 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box505 ||| a) eq74
private noncomputable def box506 : List (Fin 30) := [3,7,10,14,17,24,28]
private noncomputable def box507 : List (Fin 30) := [3,8,11,13,17,23,28]
private noncomputable def box508 : List (Fin 30) := [5,7,12,15,18,23,25]
private noncomputable def box509 : List (Fin 30) := [3,7,13,14,18,23,27]
private noncomputable def box510 : List (Fin 30) := [3,8,12,15,18,20,28]
private noncomputable def box511 : List (Fin 30) := [6,8,13,15,18,22,24]
private noncomputable def box512 : List (Fin 30) := [5,8,11,14,19,22,25]
private noncomputable def box513 : List (Fin 30) := [6,10,13,15,17,20,25]
private noncomputable def box514 : List (Fin 30) := [5,9,11,15,20,22,24]
private noncomputable def box515 : List (Fin 30) := [3,7,11,13,20,24,27]
private noncomputable def box516 : List (Fin 30) := [6,7,11,16,18,23,25]
private noncomputable def box517 : List (Fin 30) := [3,6,11,16,19,23,27]
private noncomputable def box518 : List (Fin 30) := [6,9,11,15,18,23,24]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(840,box505),(270,box16),(570,box17),(90,box506),(30,box507),(120,box508),(300,box509),(150,box510),(90,box511),(300,box512),(330,box513),(60,box514),(240,box515),(90,box516),(30,box517),(90,box518)] [] 840
private theorem checked77 : leaf77.checkCount tally 6 475020 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box519 : List (Fin 30) := [2,3,7,12,15,23,29]
private noncomputable def pos78 := box519 :: pos76
private noncomputable def neg78 := box519 :: neg71
private noncomputable def mask78 := fullMask 1 box519 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box519 ||| a) eq76
private noncomputable def box520 : List (Fin 30) := [5,9,12,13,19,22,25]
private noncomputable def box521 : List (Fin 30) := [4,6,11,18,19,22,26]
private noncomputable def box522 : List (Fin 30) := [5,8,10,14,19,21,26]
private noncomputable def box523 : List (Fin 30) := [4,6,11,14,19,25,26]
private noncomputable def box524 : List (Fin 30) := [4,9,13,14,19,20,26]
private noncomputable def box525 : List (Fin 30) := [4,9,11,15,20,21,25]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(30,box520),(120,box17),(210,box519),(210,box16),(90,box521),(30,box522),(60,box523),(90,box483),(30,box524),(30,box525)] [] 210
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box526 : List (Fin 30) := [3,7,11,13,16,19,21]
private noncomputable def pos80 := box526 :: pos78
private noncomputable def neg80 := box526 :: neg71
private noncomputable def mask80 := fullMask 1 box526 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box526 ||| a) eq78
private noncomputable def box527 : List (Fin 30) := [2,6,11,15,23,24,27]
private noncomputable def box528 : List (Fin 30) := [2,6,12,15,20,25,27]
private noncomputable def box529 : List (Fin 30) := [2,6,10,20,22,23,27]
private noncomputable def box530 : List (Fin 30) := [2,6,10,14,21,24,28]
private noncomputable def box531 : List (Fin 30) := [2,6,10,12,19,26,29]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(150,box31),(270,box526),(90,box527),(30,box528),(30,box529),(210,box483),(30,box530),(30,box531),(60,box16)] [] 210
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box532 : List (Fin 30) := [3,4,7,10,20,23,25]
private noncomputable def pos82 := box532 :: pos80
private noncomputable def neg82 := box532 :: neg71
private noncomputable def mask82 := fullMask 1 box532 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box532 ||| a) eq80
private noncomputable def box533 : List (Fin 30) := [6,9,13,15,18,20,24]
private noncomputable def box534 : List (Fin 30) := [1,6,12,15,18,26,29]
private noncomputable def box535 : List (Fin 30) := [2,8,11,13,17,24,29]
private noncomputable def box536 : List (Fin 30) := [2,9,13,15,18,22,27]
private noncomputable def box537 : List (Fin 30) := [2,5,11,14,19,24,29]
private noncomputable def box538 : List (Fin 30) := [2,9,11,14,19,24,27]
private noncomputable def box539 : List (Fin 30) := [6,9,12,14,18,19,26]
private noncomputable def box540 : List (Fin 30) := [5,11,13,14,18,21,24]
private noncomputable def box541 : List (Fin 30) := [6,9,10,14,17,21,26]
private noncomputable def box542 : List (Fin 30) := [6,8,13,14,15,24,26]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(60,box533),(360,box534),(840,box17),(1050,box532),(300,box535),(420,box16),(570,box536),(480,box483),(120,box537),(60,box538),(30,box539),(30,box540),(120,box541),(60,box542)] [] 1050
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box543 : List (Fin 30) := [3,5,6,10,15,20,27]
private noncomputable def pos84 := box543 :: pos82
private noncomputable def neg84 := box543 :: neg71
private noncomputable def mask84 := fullMask 1 box543 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box543 ||| a) eq82
private noncomputable def box544 : List (Fin 30) := [1,6,10,15,22,24,29]
private noncomputable def box545 : List (Fin 30) := [4,9,10,14,19,24,25]
private noncomputable def box546 : List (Fin 30) := [2,4,12,14,22,24,29]
private noncomputable def box547 : List (Fin 30) := [1,9,13,18,21,23,26]
private noncomputable def box548 : List (Fin 30) := [2,8,12,14,22,24,26]
private noncomputable def box549 : List (Fin 30) := [2,8,9,13,20,23,29]
private noncomputable def box550 : List (Fin 30) := [2,8,13,17,21,23,25]
private noncomputable def box551 : List (Fin 30) := [2,9,13,17,19,24,25]
private noncomputable def box552 : List (Fin 30) := [1,8,11,13,19,25,29]
private noncomputable def box553 : List (Fin 30) := [1,7,11,14,19,25,29]
private noncomputable def box554 : List (Fin 30) := [2,9,11,16,20,23,26]
private noncomputable def box555 : List (Fin 30) := [2,8,13,16,19,23,26]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(90,box544),(900,box543),(330,box17),(270,box31),(240,box16),(30,box545),(150,box351),(330,box546),(420,box547),(30,box548),(30,box549),(210,box550),(120,box551),(30,box552),(300,box553),(90,box554),(30,box555)] [] 840
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box556 : List (Fin 30) := [2,3,11,15,18,21,25]
private noncomputable def pos86 := box556 :: pos84
private noncomputable def neg86 := box556 :: neg71
private noncomputable def mask86 : Nat := unionDigits% 30 1 1 mask15 [2,4,7,15,18,20,26] [1,6,8,10,14,24,27] [1,2,4,9,21,26,29] [2,3,7,12,15,23,29] [3,7,11,13,16,19,21] [3,4,7,10,20,23,25] [3,5,6,10,15,20,27] [2,3,11,15,18,21,25]
private theorem cached86 : fullMask 1 box556 ||| mask84 = mask86 := by decide +kernel
private theorem eq86 : fullUnion 1 pos86 = mask86 := (congrArg (fun a => fullMask 1 box556 ||| a) eq84).trans cached86
private noncomputable def box557 : List (Fin 30) := [1,6,9,13,23,26,29]
private noncomputable def box558 : List (Fin 30) := [4,7,8,14,20,24,27]
private noncomputable def box559 : List (Fin 30) := [4,7,10,14,19,23,26]
private noncomputable def box560 : List (Fin 30) := [6,7,10,14,17,23,26]
private noncomputable def box561 : List (Fin 30) := [4,7,10,12,17,23,28]
private noncomputable def box562 : List (Fin 30) := [4,7,10,13,17,24,27]
private noncomputable def box563 : List (Fin 30) := [1,8,12,13,20,24,29]
private noncomputable def box564 : List (Fin 30) := [4,6,11,14,17,20,29]
private noncomputable def box565 : List (Fin 30) := [1,7,9,17,20,24,29]
private noncomputable def box566 : List (Fin 30) := [1,7,10,14,19,26,29]
private noncomputable def box567 : List (Fin 30) := [4,6,9,13,19,23,28]
private noncomputable def box568 : List (Fin 30) := [5,6,10,14,17,20,29]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(330,box557),(540,box17),(930,box556),(360,box16),(240,box483),(120,box558),(60,box559),(90,box560),(30,box561),(30,box562),(120,box563),(60,box564),(60,box565),(120,box566),(120,box567),(150,box568),(330,box355)] [(90,box0)] 840
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box569 : List (Fin 30) := [2,4,7,9,13,25,29]
private noncomputable def pos88 := box569 :: pos86
private noncomputable def neg88 := box569 :: neg71
private noncomputable def mask88 := fullMask 1 box569 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box569 ||| a) eq86
private noncomputable def box570 : List (Fin 30) := [6,10,12,15,18,21,23]
private noncomputable def box571 : List (Fin 30) := [5,6,14,18,20,22,24]
private noncomputable def box572 : List (Fin 30) := [3,8,11,15,18,23,26]
private noncomputable def box573 : List (Fin 30) := [1,9,14,18,20,23,26]
private noncomputable def box574 : List (Fin 30) := [3,5,11,14,22,24,27]
private noncomputable def box575 : List (Fin 30) := [3,6,11,15,21,22,27]
private noncomputable def box576 : List (Fin 30) := [3,6,12,15,20,24,26]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(210,box17),(120,box16),(210,box569),(30,box570),(30,box571),(90,box572),(90,box573),(30,box574),(60,box575),(30,box576)] [] 210
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box577 : List (Fin 30) := [1,3,8,17,18,21,27]
private noncomputable def pos90 := box577 :: pos88
private noncomputable def neg90 := box577 :: neg71
private noncomputable def mask90 := fullMask 1 box577 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box577 ||| a) eq88
private noncomputable def box578 : List (Fin 30) := [4,7,11,13,14,24,29]
private noncomputable def box579 : List (Fin 30) := [7,10,12,14,15,20,26]
private noncomputable def box580 : List (Fin 30) := [2,4,10,16,20,24,29]
private noncomputable def box581 : List (Fin 30) := [4,7,11,13,19,23,26]
private noncomputable def box582 : List (Fin 30) := [4,7,11,14,19,24,25]
private noncomputable def box583 : List (Fin 30) := [4,7,13,15,16,23,26]
private noncomputable def box584 : List (Fin 30) := [2,7,13,15,20,24,26]
private noncomputable def box585 : List (Fin 30) := [2,7,10,12,19,24,29]
private noncomputable def box586 : List (Fin 30) := [4,7,9,11,15,26,29]
private noncomputable def box587 : List (Fin 30) := [2,6,9,12,20,25,29]
private noncomputable def box588 : List (Fin 30) := [5,6,10,15,16,20,29]
private noncomputable def box589 : List (Fin 30) := [2,6,10,14,19,23,29]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(60,box578),(840,box577),(60,box214),(420,box483),(420,box17),(30,box579),(270,box580),(90,box581),(210,box582),(120,box583),(120,box584),(180,box585),(450,box210),(30,box586),(150,box587),(30,box588),(120,box589)] [] 840
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box590 : List (Fin 30) := [1,9,11,14,16,21,23]
private noncomputable def pos92 := box590 :: pos90
private noncomputable def neg92 := box590 :: neg71
private noncomputable def mask92 := fullMask 1 box590 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box590 ||| a) eq90
private noncomputable def box591 : List (Fin 30) := [2,6,7,16,20,25,29]
private noncomputable def box592 : List (Fin 30) := [3,5,12,14,19,25,27]
private noncomputable def box593 : List (Fin 30) := [2,5,7,15,20,27,29]
private noncomputable def box594 : List (Fin 30) := [3,5,10,17,19,24,27]
private noncomputable def box595 : List (Fin 30) := [3,7,10,13,18,25,27]
private noncomputable def box596 : List (Fin 30) := [2,5,10,13,20,24,29]
private noncomputable def box597 : List (Fin 30) := [4,6,10,12,19,24,27]
private noncomputable def box598 : List (Fin 30) := [3,7,11,15,20,22,26]
private noncomputable def box599 : List (Fin 30) := [3,6,7,13,19,26,29]
private noncomputable def box600 : List (Fin 30) := [3,7,13,17,19,22,25]
private noncomputable def box601 : List (Fin 30) := [2,6,12,18,20,22,27]
private noncomputable def box602 : List (Fin 30) := [3,6,12,19,20,23,25]
private noncomputable def box603 : List (Fin 30) := [3,7,11,13,18,24,27]
private noncomputable def box604 : List (Fin 30) := [2,4,10,15,20,25,29]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(30,box591),(240,box31),(180,box483),(480,box590),(30,box592),(60,box593),(30,box594),(30,box595),(120,box596),(120,box597),(30,box598),(150,box599),(60,box600),(90,box601),(30,box602),(60,box603),(60,box604)] [] 420
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box605 : List (Fin 30) := [1,3,6,13,18,26,29]
private noncomputable def pos94 := box605 :: pos92
private noncomputable def neg94 := box605 :: neg71
private noncomputable def mask94 := fullMask 1 box605 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box605 ||| a) eq92
private noncomputable def box606 : List (Fin 30) := [2,5,11,15,21,23,28]
private noncomputable def box607 : List (Fin 30) := [2,8,14,17,20,22,25]
private noncomputable def box608 : List (Fin 30) := [5,7,12,14,19,23,24]
private noncomputable def box609 : List (Fin 30) := [4,8,12,15,19,21,24]
private noncomputable def box610 : List (Fin 30) := [4,7,12,16,19,22,24]
private noncomputable def box611 : List (Fin 30) := [2,8,11,15,19,22,27]
private noncomputable def box612 : List (Fin 30) := [2,7,10,14,20,24,27]
private noncomputable def box613 : List (Fin 30) := [2,7,11,16,20,22,27]
private noncomputable def box614 : List (Fin 30) := [4,9,11,14,17,23,25]
private noncomputable def box615 : List (Fin 30) := [2,8,10,12,22,23,28]
private noncomputable def box616 : List (Fin 30) := [5,9,11,13,20,22,24]
private noncomputable def box617 : List (Fin 30) := [5,9,10,14,19,22,24]
private noncomputable def box618 : List (Fin 30) := [2,8,9,15,20,22,28]
private noncomputable def box619 : List (Fin 30) := [6,9,11,14,17,22,24]
private noncomputable def box620 : List (Fin 30) := [2,7,9,15,21,24,27]
private noncomputable def box621 : List (Fin 30) := [5,7,10,12,17,22,27]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(120,box606),(390,box607),(9030,box605),(2400,box16),(6120,box17),(330,box608),(840,box609),(480,box610),(930,box483),(2610,box611),(1170,box612),(930,box613),(3480,box404),(4230,box614),(870,box615),(420,box616),(720,box617),(990,box618),(720,box619),(1950,box620),(390,box621)] [(420,box5)] 9030
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box622 : List (Fin 30) := [2,6,9,13,14,24,27]
private noncomputable def pos96 := box622 :: pos94
private noncomputable def neg96 := box622 :: neg71
private noncomputable def mask96 := fullMask 1 box622 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box622 ||| a) eq94
private noncomputable def box623 : List (Fin 30) := [3,8,9,15,19,23,26]
private noncomputable def box624 : List (Fin 30) := [3,8,9,14,20,23,26]
private noncomputable def box625 : List (Fin 30) := [4,7,9,15,21,22,25]
private noncomputable def box626 : List (Fin 30) := [4,6,11,13,20,22,26]
private noncomputable def box627 : List (Fin 30) := [1,11,12,18,22,23,25]
private noncomputable def box628 : List (Fin 30) := [3,7,11,15,20,23,25]
private noncomputable def box629 : List (Fin 30) := [1,3,11,18,22,25,29]
private noncomputable def box630 : List (Fin 30) := [1,5,10,17,21,23,29]
private noncomputable def box631 : List (Fin 30) := [3,7,9,11,20,22,29]
private noncomputable def box632 : List (Fin 30) := [2,9,10,17,20,22,26]
private noncomputable def box633 : List (Fin 30) := [1,6,10,16,20,23,29]
private noncomputable def box634 : List (Fin 30) := [4,8,10,14,18,22,25]
private noncomputable def box635 : List (Fin 30) := [3,10,11,14,17,22,26]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(390,box17),(30,box623),(30,box624),(270,box31),(30,box16),(60,box625),(390,box622),(30,box626),(30,box627),(240,box628),(30,box629),(30,box630),(60,box631),(30,box632),(60,box633),(60,box634),(30,box635)] [] 420
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box636 : List (Fin 30) := [1,4,9,11,20,24,29]
private noncomputable def pos98 := box636 :: pos96
private noncomputable def neg98 := box636 :: neg71
private noncomputable def mask98 := fullMask 1 box636 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box636 ||| a) eq96
private noncomputable def box637 : List (Fin 30) := [3,6,13,15,19,21,26]
private noncomputable def box638 : List (Fin 30) := [2,7,12,16,18,23,26]
private noncomputable def box639 : List (Fin 30) := [2,6,11,15,18,25,27]
private noncomputable def box640 : List (Fin 30) := [2,9,13,15,18,23,25]
private noncomputable def box641 : List (Fin 30) := [2,7,14,16,17,22,27]
private noncomputable def box642 : List (Fin 30) := [2,7,12,14,17,22,28]
private noncomputable def box643 : List (Fin 30) := [3,6,10,15,19,23,26]
private noncomputable def box644 : List (Fin 30) := [2,8,12,14,18,22,27]
private noncomputable def box645 : List (Fin 30) := [5,7,10,13,15,22,27]
private noncomputable def box646 : List (Fin 30) := [2,7,10,15,17,21,29]
private noncomputable def box647 : List (Fin 30) := [3,7,12,16,18,22,25]
private noncomputable def box648 : List (Fin 30) := [3,7,13,15,19,21,25]
private noncomputable def box649 : List (Fin 30) := [1,6,12,17,21,23,27]
private noncomputable def box650 : List (Fin 30) := [5,7,10,13,17,21,26]
private noncomputable def box651 : List (Fin 30) := [2,6,9,14,21,25,27]
private noncomputable def box652 : List (Fin 30) := [2,6,10,13,18,23,29]
private noncomputable def box653 : List (Fin 30) := [4,6,9,14,17,23,27]
private noncomputable def box654 : List (Fin 30) := [3,7,10,13,17,22,28]
private noncomputable def box655 : List (Fin 30) := [3,6,10,14,17,22,28]
private noncomputable def box656 : List (Fin 30) := [2,8,11,15,17,23,27]
private noncomputable def box657 : List (Fin 30) := [3,8,12,14,17,20,27]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(180,box31),(540,box16),(240,box637),(990,box638),(660,box639),(120,box640),(2940,box636),(60,box641),(210,box642),(1380,box483),(1260,box17),(1350,box643),(750,box644),(120,box645),(270,box646),(510,box647),(510,box648),(420,box649),(600,box650),(60,box651),(150,box652),(240,box653),(90,box654),(240,box655),(90,box656),(420,box657)] [] 3360
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box658 : List (Fin 30) := [1,6,12,15,18,23,27]
private noncomputable def pos100 := box658 :: pos98
private noncomputable def neg100 := box658 :: neg71
private noncomputable def mask100 := fullMask 1 box658 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box658 ||| a) eq98
private noncomputable def box659 : List (Fin 30) := [4,8,10,13,16,20,26]
private noncomputable def box660 : List (Fin 30) := [2,6,11,16,21,24,25]
private noncomputable def box661 : List (Fin 30) := [1,6,10,16,20,22,29]
private noncomputable def box662 : List (Fin 30) := [1,6,9,15,20,24,29]
private noncomputable def box663 : List (Fin 30) := [1,6,10,13,21,24,29]
private noncomputable def box664 : List (Fin 30) := [3,8,11,14,19,21,25]
private noncomputable def box665 : List (Fin 30) := [3,9,10,14,19,21,25]
private noncomputable def box666 : List (Fin 30) := [3,9,10,13,20,22,25]
private noncomputable def box667 : List (Fin 30) := [1,3,11,15,23,25,29]
private noncomputable def box668 : List (Fin 30) := [2,5,10,14,18,23,29]
private noncomputable def box669 : List (Fin 30) := [2,5,9,14,19,23,29]
private noncomputable def box670 : List (Fin 30) := [4,9,10,13,17,22,24]
private noncomputable def box671 : List (Fin 30) := [4,7,10,13,17,22,25]
private noncomputable def box672 : List (Fin 30) := [3,8,10,15,20,22,24]
private noncomputable def box673 : List (Fin 30) := [2,5,10,15,20,24,27]
private noncomputable def box674 : List (Fin 30) := [4,7,9,11,16,20,29]
private noncomputable def box675 : List (Fin 30) := [2,7,9,13,21,24,27]
private noncomputable def box676 : List (Fin 30) := [2,7,11,14,17,20,29]
private noncomputable def box677 : List (Fin 30) := [3,6,9,14,19,22,27]
private noncomputable def box678 : List (Fin 30) := [3,7,9,14,19,22,26]
private noncomputable def box679 : List (Fin 30) := [3,6,8,11,20,23,29]
private noncomputable def box680 : List (Fin 30) := [2,8,11,13,17,20,29]
private noncomputable def box681 : List (Fin 30) := [2,5,11,16,20,24,26]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(330,box659),(570,box31),(120,box660),(60,box661),(30,box662),(90,box663),(660,box17),(30,box664),(150,box665),(60,box666),(480,box667),(90,box668),(150,box669),(150,box670),(810,box658),(390,box671),(90,box672),(60,box673),(240,box483),(30,box674),(420,box675),(330,box676),(180,box677),(300,box678),(180,box679),(30,box680),(270,box681)] [] 1470
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box682 : List (Fin 30) := [1,7,8,11,22,25,28]
private noncomputable def box683 : List (Fin 30) := [1,6,14,18,19,23,25]
private noncomputable def box684 : List (Fin 30) := [1,7,10,14,21,23,27]
private noncomputable def box685 : List (Fin 30) := [2,6,8,14,20,25,26]
private noncomputable def box686 : List (Fin 30) := [3,4,5,13,22,27,28]
private noncomputable def box687 : List (Fin 30) := [3,4,5,15,18,27,29]
private noncomputable def box688 : List (Fin 30) := [2,3,5,18,21,25,29]
private noncomputable def box689 : List (Fin 30) := [2,3,5,16,23,25,29]
private noncomputable def box690 : List (Fin 30) := [1,4,5,16,23,26,29]
private noncomputable def box691 : List (Fin 30) := [3,4,5,16,21,24,29]
private noncomputable def box692 : List (Fin 30) := [6,7,9,13,17,20,22]
private noncomputable def box693 : List (Fin 30) := [7,9,11,13,15,18,21]
private noncomputable def box694 : List (Fin 30) := [4,8,12,14,15,20,22]
private noncomputable def box695 : List (Fin 30) := [0,2,12,18,20,27,29]
private noncomputable def box696 : List (Fin 30) := [0,3,11,13,25,26,29]
private noncomputable def box697 : List (Fin 30) := [4,6,9,11,16,18,28]
private noncomputable def box698 : List (Fin 30) := [0,2,10,19,24,26,28]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(5190,box682),(11520,box683),(17790,box684),(6600,box685),(5850,box686),(4260,box687),(10830,box688),(13590,box689),(11700,box690),(2910,box691),(22350,box692),(23070,box693),(21210,box694),(4440,box695),(6870,box696),(22260,box16),(14130,box697),(29430,box698)] [] 54600
private theorem checked102 : leaf102.checkCount tally 6 475020 mask100 pos100 neg71 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq100 checked102
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 neg71 := SignCertificate.splitExcludes box658 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg71 := SignCertificate.splitExcludes box636 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg71 := SignCertificate.splitExcludes box622 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg71 := SignCertificate.splitExcludes box605 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg71 := SignCertificate.splitExcludes box590 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg71 := SignCertificate.splitExcludes box577 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg71 := SignCertificate.splitExcludes box569 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg71 := SignCertificate.splitExcludes box556 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg71 := SignCertificate.splitExcludes box543 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg71 := SignCertificate.splitExcludes box532 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg71 := SignCertificate.splitExcludes box526 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg71 := SignCertificate.splitExcludes box519 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg71 := SignCertificate.splitExcludes box505 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg71 := SignCertificate.splitExcludes box494 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos15 neg71 := SignCertificate.splitExcludes box484 (by decide) ok74 ok73
private noncomputable def box699 : List (Fin 30) := [2,6,9,10,13,23,27]
private noncomputable def pos103 := box699 :: pos71
private noncomputable def neg103 := box699 :: neg2
private noncomputable def mask103 := fullMask 1 box699 ||| mask71
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box699 ||| a) eq71
private noncomputable def box700 : List (Fin 30) := [3,7,11,14,20,24,26]
private noncomputable def box701 : List (Fin 30) := [1,6,12,15,21,24,29]
private noncomputable def box702 : List (Fin 30) := [4,9,11,15,18,22,25]
private noncomputable def box703 : List (Fin 30) := [3,7,14,17,20,22,25]
private noncomputable def box704 : List (Fin 30) := [4,7,13,18,20,22,24]
private noncomputable def box705 : List (Fin 30) := [3,8,15,17,20,23,24]
private noncomputable def box706 : List (Fin 30) := [3,8,14,15,19,23,25]
private noncomputable def box707 : List (Fin 30) := [1,7,10,14,22,25,29]
private noncomputable def box708 : List (Fin 30) := [1,4,14,18,22,24,29]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(150,box700),(30,box701),(270,box31),(420,box699),(420,box17),(90,box702),(120,box703),(30,box704),(30,box705),(120,box706),(90,box707),(30,box708)] [] 420
private theorem checked104 : leaf104.checkCount tally 6 475020 mask71 pos71 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos71 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq71 checked104
private noncomputable def box709 : List (Fin 30) := [1,4,11,13,20,22,26]
private noncomputable def pos105 := box709 :: pos103
private noncomputable def neg105 := box709 :: neg2
private noncomputable def mask105 := fullMask 1 box709 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box709 ||| a) eq103
private noncomputable def box710 : List (Fin 30) := [2,7,9,17,18,25,28]
private noncomputable def box711 : List (Fin 30) := [5,8,12,14,18,21,25]
private noncomputable def box712 : List (Fin 30) := [5,7,10,15,19,23,25]
private noncomputable def box713 : List (Fin 30) := [3,7,9,14,19,21,29]
private noncomputable def box714 : List (Fin 30) := [3,6,7,17,19,24,29]
private noncomputable def box715 : List (Fin 30) := [3,6,9,15,17,23,29]
private noncomputable def box716 : List (Fin 30) := [2,7,10,14,18,23,29]
private noncomputable def box717 : List (Fin 30) := [3,7,8,14,17,25,29]
private noncomputable def box718 : List (Fin 30) := [3,6,9,14,18,25,28]
private noncomputable def box719 : List (Fin 30) := [2,6,9,15,18,25,29]
private noncomputable def box720 : List (Fin 30) := [5,7,12,15,18,22,25]
private noncomputable def box721 : List (Fin 30) := [3,7,9,12,18,24,29]
private noncomputable def box722 : List (Fin 30) := [2,6,9,18,21,23,28]
private noncomputable def box723 : List (Fin 30) := [2,7,8,15,20,24,29]
private noncomputable def box724 : List (Fin 30) := [3,7,8,15,19,24,28]
private noncomputable def box725 : List (Fin 30) := [3,6,7,15,21,24,29]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(30,box710),(30,box711),(3450,box709),(1680,box16),(450,box712),(150,box713),(180,box714),(240,box715),(1140,box17),(180,box716),(180,box717),(630,box718),(810,box719),(180,box720),(330,box721),(120,box722),(30,box723),(390,box724),(210,box725)] [(510,box11)] 2310
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box726 : List (Fin 30) := [1,2,4,9,18,28,29]
private noncomputable def pos107 := box726 :: pos105
private noncomputable def neg107 := box726 :: neg2
private noncomputable def mask107 := fullMask 1 box726 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box726 ||| a) eq105
private noncomputable def box727 : List (Fin 30) := [3,6,12,14,21,25,26]
private noncomputable def box728 : List (Fin 30) := [3,6,13,15,20,23,26]
private noncomputable def box729 : List (Fin 30) := [5,6,12,13,21,23,26]
private noncomputable def box730 : List (Fin 30) := [5,7,12,15,19,21,25]
private noncomputable def box731 : List (Fin 30) := [5,7,12,14,19,22,25]
private noncomputable def box732 : List (Fin 30) := [3,10,13,14,21,22,25]
private noncomputable def box733 : List (Fin 30) := [6,10,11,16,20,21,23]
private noncomputable def box734 : List (Fin 30) := [5,7,11,14,20,22,25]
private noncomputable def box735 : List (Fin 30) := [6,7,11,14,18,21,26]
private noncomputable def box736 : List (Fin 30) := [3,8,12,15,18,22,26]
private noncomputable def box737 : List (Fin 30) := [3,7,12,15,20,22,26]
private noncomputable def box738 : List (Fin 30) := [8,11,12,14,19,21,23]
private noncomputable def box739 : List (Fin 30) := [5,10,13,15,19,21,23]
private noncomputable def box740 : List (Fin 30) := [6,10,12,15,18,22,23]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(630,box726),(630,box16),(30,box727),(360,box728),(90,box729),(90,box730),(180,box731),(150,box732),(60,box17),(30,box733),(240,box734),(60,box735),(30,box736),(60,box737),(30,box738),(30,box739),(60,box740)] [(60,box483)] 630
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box741 : List (Fin 30) := [1,2,7,13,22,24,29]
private noncomputable def pos109 := box741 :: pos107
private noncomputable def neg109 := box741 :: neg2
private noncomputable def mask109 := fullMask 1 box741 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box741 ||| a) eq107
private noncomputable def box742 : List (Fin 30) := [3,9,11,15,19,21,26]
private noncomputable def box743 : List (Fin 30) := [6,9,10,12,17,21,27]
private noncomputable def box744 : List (Fin 30) := [5,8,11,14,16,20,27]
private noncomputable def box745 : List (Fin 30) := [3,6,9,14,19,23,28]
private noncomputable def box746 : List (Fin 30) := [5,9,10,14,17,23,25]
private noncomputable def box747 : List (Fin 30) := [5,6,10,15,19,22,26]
private noncomputable def box748 : List (Fin 30) := [3,6,11,16,18,23,27]
private noncomputable def box749 : List (Fin 30) := [3,6,12,15,18,23,27]
private noncomputable def box750 : List (Fin 30) := [3,6,11,14,20,23,27]
private noncomputable def box751 : List (Fin 30) := [4,9,12,15,18,20,25]
private noncomputable def box752 : List (Fin 30) := [3,6,9,16,20,23,27]
private noncomputable def box753 : List (Fin 30) := [4,6,10,15,18,24,26]
private noncomputable def box754 : List (Fin 30) := [4,8,10,14,19,21,26]
private noncomputable def box755 : List (Fin 30) := [3,6,10,15,18,22,28]
private noncomputable def box756 : List (Fin 30) := [5,8,10,12,17,22,27]
private noncomputable def box757 : List (Fin 30) := [5,8,11,15,16,21,26]
private noncomputable def box758 : List (Fin 30) := [3,6,11,15,19,25,26]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(1590,box31),(4200,box741),(660,box742),(450,box743),(690,box744),(90,box745),(1170,box746),(2010,box17),(750,box16),(30,box747),(180,box748),(30,box749),(1680,box750),(1560,box751),(270,box752),(60,box216),(180,box753),(720,box754),(660,box755),(150,box756),(90,box215),(300,box757),(630,box758)] [(150,box483)] 4200
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box759 : List (Fin 30) := [2,4,8,14,17,22,26]
private noncomputable def pos111 := box759 :: pos109
private noncomputable def neg111 := box759 :: neg2
private noncomputable def mask111 := fullMask 1 box759 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box759 ||| a) eq109
private noncomputable def box760 : List (Fin 30) := [1,6,12,15,19,25,29]
private noncomputable def box761 : List (Fin 30) := [6,7,10,13,19,24,25]
private noncomputable def box762 : List (Fin 30) := [3,7,11,13,19,21,28]
private noncomputable def box763 : List (Fin 30) := [1,7,11,15,21,23,29]
private noncomputable def box764 : List (Fin 30) := [3,6,10,13,18,24,28]
private noncomputable def box765 : List (Fin 30) := [3,7,10,11,18,24,29]
private noncomputable def box766 : List (Fin 30) := [1,8,11,13,20,25,29]
private noncomputable def box767 : List (Fin 30) := [1,7,11,13,22,25,29]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(60,box760),(90,box16),(330,box759),(60,box761),(30,box762),(150,box17),(30,box763),(30,box764),(30,box765),(30,box766),(60,box767)] [] 210
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box768 : List (Fin 30) := [1,6,9,14,17,19,27]
private noncomputable def pos113 := box768 :: pos111
private noncomputable def neg113 := box768 :: neg2
private noncomputable def mask113 := fullMask 1 box768 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box768 ||| a) eq111
private noncomputable def box769 : List (Fin 30) := [2,4,11,16,21,23,29]
private noncomputable def box770 : List (Fin 30) := [3,8,10,15,21,23,25]
private noncomputable def box771 : List (Fin 30) := [3,7,11,15,20,24,25]
private noncomputable def box772 : List (Fin 30) := [5,8,11,13,16,22,26]
private noncomputable def box773 : List (Fin 30) := [3,7,12,13,15,23,29]
private noncomputable def box774 : List (Fin 30) := [3,7,8,12,20,23,29]
private noncomputable def box775 : List (Fin 30) := [2,4,11,13,23,25,29]
private noncomputable def box776 : List (Fin 30) := [2,5,10,13,21,24,29]
private noncomputable def box777 : List (Fin 30) := [2,4,10,15,22,24,29]
private noncomputable def box778 : List (Fin 30) := [4,9,11,13,16,23,26]
private noncomputable def box779 : List (Fin 30) := [4,7,9,13,20,24,26]
private noncomputable def box780 : List (Fin 30) := [2,7,11,13,18,23,29]
private noncomputable def box781 : List (Fin 30) := [3,10,11,13,20,22,26]
private noncomputable def box782 : List (Fin 30) := [2,7,12,16,19,24,26]
private noncomputable def box783 : List (Fin 30) := [2,7,11,15,21,25,26]
private noncomputable def box784 : List (Fin 30) := [3,7,12,15,18,22,26]
private noncomputable def box785 : List (Fin 30) := [3,7,10,16,22,23,25]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(30,box769),(3780,box768),(2220,box17),(1560,box31),(1200,box770),(1290,box771),(480,box772),(180,box773),(540,box774),(960,box775),(1080,box776),(630,box777),(360,box778),(240,box779),(360,box780),(120,box781),(540,box782),(180,box783),(300,box784),(150,box785)] [] 3780
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box786 : List (Fin 30) := [1,7,10,15,17,22,24]
private noncomputable def pos115 := box786 :: pos113
private noncomputable def neg115 := box786 :: neg2
private noncomputable def mask115 : Nat := unionDigits% 30 1 1 mask15 [0,5,8,14,22,25,28] [2,6,9,10,13,23,27] [1,4,11,13,20,22,26] [1,2,4,9,18,28,29] [1,2,7,13,22,24,29] [2,4,8,14,17,22,26] [1,6,9,14,17,19,27] [1,7,10,15,17,22,24]
private theorem cached115 : fullMask 1 box786 ||| mask113 = mask115 := by decide +kernel
private theorem eq115 : fullUnion 1 pos115 = mask115 := (congrArg (fun a => fullMask 1 box786 ||| a) eq113).trans cached115
private noncomputable def box787 : List (Fin 30) := [2,6,8,16,20,23,29]
private noncomputable def box788 : List (Fin 30) := [3,6,12,14,20,22,27]
private noncomputable def box789 : List (Fin 30) := [4,6,8,13,20,25,27]
private noncomputable def box790 : List (Fin 30) := [2,5,9,14,19,25,29]
private noncomputable def box791 : List (Fin 30) := [2,8,11,13,19,21,29]
private noncomputable def box792 : List (Fin 30) := [3,5,11,13,22,25,27]
private noncomputable def box793 : List (Fin 30) := [3,9,10,13,20,23,26]
private noncomputable def box794 : List (Fin 30) := [3,6,9,11,18,25,29]
private noncomputable def box795 : List (Fin 30) := [3,6,8,11,20,25,29]
private noncomputable def box796 : List (Fin 30) := [3,8,11,13,18,22,27]
private noncomputable def box797 : List (Fin 30) := [2,6,9,14,20,25,28]
private noncomputable def box798 : List (Fin 30) := [2,6,11,13,16,26,29]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(30,box787),(900,box17),(330,box31),(30,box16),(1410,box786),(360,box788),(360,box789),(300,box790),(570,box434),(30,box791),(210,box792),(210,box793),(150,box794),(30,box795),(300,box796),(30,box797),(150,box798)] [] 1260
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box799 : List (Fin 30) := [3,5,7,14,18,20,25]
private noncomputable def pos117 := box799 :: pos115
private noncomputable def neg117 := box799 :: neg2
private noncomputable def mask117 := fullMask 1 box799 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box799 ||| a) eq115
private noncomputable def box800 : List (Fin 30) := [2,9,11,13,21,23,27]
private noncomputable def box801 : List (Fin 30) := [1,10,12,15,22,23,27]
private noncomputable def box802 : List (Fin 30) := [2,6,10,12,19,24,29]
private noncomputable def box803 : List (Fin 30) := [1,7,11,13,22,24,29]
private noncomputable def box804 : List (Fin 30) := [2,4,10,15,21,24,29]
private noncomputable def box805 : List (Fin 30) := [1,4,11,15,21,26,29]
private noncomputable def box806 : List (Fin 30) := [2,9,12,13,17,23,28]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(30,box557),(120,box16),(270,box799),(90,box17),(30,box31),(90,box800),(30,box801),(30,box802),(30,box803),(30,box804),(90,box805),(60,box806)] [] 210
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box807 : List (Fin 30) := [5,7,9,10,13,20,24]
private noncomputable def pos119 := box807 :: pos117
private noncomputable def neg119 := box807 :: neg2
private noncomputable def mask119 := fullMask 1 box807 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box807 ||| a) eq117
private noncomputable def box808 : List (Fin 30) := [1,3,14,17,21,25,29]
private noncomputable def box809 : List (Fin 30) := [2,3,11,15,20,26,29]
private noncomputable def box810 : List (Fin 30) := [2,6,12,15,20,23,27]
private noncomputable def box811 : List (Fin 30) := [2,4,14,15,23,25,27]
private noncomputable def box812 : List (Fin 30) := [2,9,11,15,19,23,26]
private noncomputable def box813 : List (Fin 30) := [3,4,11,15,21,25,27]
private noncomputable def box814 : List (Fin 30) := [1,8,14,16,19,23,27]
private noncomputable def box815 : List (Fin 30) := [2,3,10,16,22,25,29]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(150,box31),(120,box17),(240,box807),(120,box808),(30,box809),(90,box810),(30,box811),(30,box812),(30,box813),(60,box814),(30,box815)] [(30,box483)] 210
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box816 : List (Fin 30) := [3,5,7,9,13,24,29]
private noncomputable def pos121 := box816 :: pos119
private noncomputable def neg121 := box816 :: neg2
private noncomputable def mask121 := fullMask 1 box816 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box816 ||| a) eq119
private noncomputable def box817 : List (Fin 30) := [1,4,13,18,22,25,27]
private noncomputable def box818 : List (Fin 30) := [2,10,11,14,20,21,27]
private noncomputable def box819 : List (Fin 30) := [2,10,11,15,20,23,25]
private noncomputable def box820 : List (Fin 30) := [1,6,12,15,23,25,27]
private noncomputable def box821 : List (Fin 30) := [4,8,11,14,17,22,25]
private noncomputable def box822 : List (Fin 30) := [2,8,10,15,20,22,27]
private noncomputable def box823 : List (Fin 30) := [4,6,11,15,20,22,25]
private noncomputable def box824 : List (Fin 30) := [1,9,13,15,19,23,27]
private noncomputable def box825 : List (Fin 30) := [4,6,10,14,18,23,26]
private noncomputable def box826 : List (Fin 30) := [1,11,14,16,19,22,26]
private noncomputable def box827 : List (Fin 30) := [1,8,12,18,20,23,26]
private noncomputable def box828 : List (Fin 30) := [1,11,12,17,21,23,25]
private noncomputable def box829 : List (Fin 30) := [2,6,13,17,21,23,25]
private noncomputable def box830 : List (Fin 30) := [1,11,13,15,18,23,27]
private noncomputable def box831 : List (Fin 30) := [2,10,12,14,17,22,27]
private noncomputable def leaf122 : SignCertificate.Tree 30 := .leaf [(30,box16),(270,box17),(420,box816),(210,box31),(90,box817),(30,box818),(120,box819),(30,box820),(30,box821),(150,box822),(60,box823),(30,box824),(30,box825),(120,box826),(60,box827),(30,box828),(90,box829),(30,box830),(30,box831)] [(60,box483)] 420
private theorem checked122 : leaf122.checkCount tally 6 475020 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 29 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box832 : List (Fin 30) := [1,8,11,14,17,20,27]
private noncomputable def pos123 := box832 :: pos121
private noncomputable def neg123 := box832 :: neg2
private noncomputable def mask123 := fullMask 1 box832 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box832 ||| a) eq121
private noncomputable def box833 : List (Fin 30) := [2,3,14,16,19,23,29]
private noncomputable def box834 : List (Fin 30) := [1,5,10,14,18,26,29]
private noncomputable def box835 : List (Fin 30) := [2,9,13,14,19,22,25]
private noncomputable def box836 : List (Fin 30) := [1,6,9,13,20,25,29]
private noncomputable def box837 : List (Fin 30) := [3,6,10,12,16,22,29]
private noncomputable def box838 : List (Fin 30) := [2,7,10,14,18,22,28]
private noncomputable def box839 : List (Fin 30) := [2,7,10,12,16,24,29]
private noncomputable def box840 : List (Fin 30) := [1,6,9,14,21,24,29]
private noncomputable def box841 : List (Fin 30) := [3,7,9,15,22,23,25]
private noncomputable def box842 : List (Fin 30) := [2,5,7,15,21,24,29]
private noncomputable def box843 : List (Fin 30) := [3,6,11,16,18,24,25]
private noncomputable def box844 : List (Fin 30) := [3,7,12,14,18,23,25]
private noncomputable def box845 : List (Fin 30) := [4,6,10,13,18,23,26]
private noncomputable def box846 : List (Fin 30) := [2,6,11,15,22,23,26]
private noncomputable def box847 : List (Fin 30) := [2,4,11,16,21,24,27]
private noncomputable def box848 : List (Fin 30) := [2,4,11,13,22,23,29]
private noncomputable def box849 : List (Fin 30) := [2,4,10,15,20,24,28]
private noncomputable def box850 : List (Fin 30) := [2,6,10,13,22,24,27]
private noncomputable def box851 : List (Fin 30) := [2,3,10,15,20,25,29]
private noncomputable def box852 : List (Fin 30) := [1,3,11,15,24,25,29]
private noncomputable def box853 : List (Fin 30) := [2,6,12,15,19,24,26]
private noncomputable def box854 : List (Fin 30) := [4,7,9,13,19,22,26]
private noncomputable def box855 : List (Fin 30) := [2,5,9,13,19,24,29]
private noncomputable def leaf124 : SignCertificate.Tree 30 := .leaf [(570,box833),(1050,box834),(1740,box16),(12390,box31),(600,box835),(4950,box836),(27390,box832),(4980,box837),(1170,box838),(1800,box839),(2580,box840),(17370,box841),(7290,box842),(780,box843),(5910,box844),(25140,box17),(15720,box845),(2940,box846),(4260,box847),(600,box848),(570,box849),(5880,box850),(6360,box851),(3300,box852),(1440,box853),(5730,box854),(5790,box855)] [] 39270
private theorem checked124 : leaf124.checkCount tally 6 475020 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 29 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box856 : List (Fin 30) := [1,11,12,14,21,23,26]
private noncomputable def box857 : List (Fin 30) := [1,9,11,17,19,23,26]
private noncomputable def box858 : List (Fin 30) := [2,4,7,14,20,25,29]
private noncomputable def box859 : List (Fin 30) := [2,6,10,13,19,24,27]
private noncomputable def box860 : List (Fin 30) := [3,7,9,12,15,22,29]
private noncomputable def box861 : List (Fin 30) := [3,5,8,14,22,23,27]
private noncomputable def box862 : List (Fin 30) := [3,6,9,13,15,22,29]
private noncomputable def box863 : List (Fin 30) := [3,7,8,14,19,22,27]
private noncomputable def box864 : List (Fin 30) := [1,6,7,14,23,25,29]
private noncomputable def box865 : List (Fin 30) := [1,6,10,11,21,25,29]
private noncomputable def box866 : List (Fin 30) := [1,9,13,15,21,23,25]
private noncomputable def box867 : List (Fin 30) := [2,8,12,15,20,23,24]
private noncomputable def box868 : List (Fin 30) := [2,5,10,14,18,23,28]
private noncomputable def box869 : List (Fin 30) := [2,9,12,15,18,21,25]
private noncomputable def box870 : List (Fin 30) := [3,5,11,14,19,23,26]
private noncomputable def box871 : List (Fin 30) := [4,7,11,15,18,20,24]
private noncomputable def box872 : List (Fin 30) := [3,10,11,14,19,22,23]
private noncomputable def box873 : List (Fin 30) := [4,7,9,12,16,22,27]
private noncomputable def box874 : List (Fin 30) := [1,7,12,17,22,23,25]
private noncomputable def box875 : List (Fin 30) := [2,7,11,15,18,23,26]
private noncomputable def box876 : List (Fin 30) := [4,7,11,13,18,22,24]
private noncomputable def box877 : List (Fin 30) := [4,7,9,13,17,22,26]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(300,box856),(6480,box857),(14130,box858),(22320,box31),(19500,box16),(29010,box17),(19710,box859),(4260,box860),(2790,box861),(17070,box862),(6270,box863),(5880,box864),(8370,box865),(7860,box866),(150,box867),(1020,box868),(12450,box869),(18210,box870),(5670,box871),(2430,box872),(2520,box873),(2340,box874),(3570,box875),(6000,box876),(390,box877)] [] 51030
private theorem checked125 : leaf125.checkCount tally 6 475020 mask123 pos123 neg2 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos123 neg2 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq123 checked125
private theorem ok123 : SignCertificate.Excludes 29 6 pos121 neg2 := SignCertificate.splitExcludes box832 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg2 := SignCertificate.splitExcludes box816 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg2 := SignCertificate.splitExcludes box807 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg2 := SignCertificate.splitExcludes box799 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg2 := SignCertificate.splitExcludes box786 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg2 := SignCertificate.splitExcludes box768 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg2 := SignCertificate.splitExcludes box759 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg2 := SignCertificate.splitExcludes box741 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg2 := SignCertificate.splitExcludes box726 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg2 := SignCertificate.splitExcludes box709 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos71 neg2 := SignCertificate.splitExcludes box699 (by decide) ok105 ok104
private theorem ok71 : SignCertificate.Excludes 29 6 pos15 neg2 := SignCertificate.splitExcludes box483 (by decide) ok103 ok72
private theorem ok15 : SignCertificate.Excludes 29 6 pos13 neg2 := SignCertificate.splitExcludes box80 (by decide) ok71 ok16
private theorem ok13 : SignCertificate.Excludes 29 6 pos11 neg2 := SignCertificate.splitExcludes box71 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg2 := SignCertificate.splitExcludes box66 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg2 := SignCertificate.splitExcludes box56 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg2 := SignCertificate.splitExcludes box51 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg2 := SignCertificate.splitExcludes box47 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos0 neg2 := SignCertificate.splitExcludes box32 (by decide) ok5 ok4
private noncomputable def box878 : List (Fin 30) := [1,7,10,13,15,20,24]
private noncomputable def pos126 := box878 :: pos2
private noncomputable def neg126 := box878 :: seedNeg
private noncomputable def mask126 := fullMask 1 box878 ||| mask2
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box878 ||| a) eq2
private noncomputable def box879 : List (Fin 30) := [3,4,9,14,23,26,29]
private noncomputable def box880 : List (Fin 30) := [2,6,8,15,22,25,29]
private noncomputable def box881 : List (Fin 30) := [3,5,9,18,22,26,27]
private noncomputable def box882 : List (Fin 30) := [4,6,11,17,20,23,26]
private noncomputable def box883 : List (Fin 30) := [3,6,10,17,21,23,27]
private noncomputable def box884 : List (Fin 30) := [3,6,9,11,21,27,29]
private noncomputable def box885 : List (Fin 30) := [4,6,10,14,19,25,27]
private noncomputable def box886 : List (Fin 30) := [3,6,8,15,18,26,29]
private noncomputable def box887 : List (Fin 30) := [3,6,11,17,18,25,27]
private noncomputable def box888 : List (Fin 30) := [2,4,8,18,23,27,29]
private noncomputable def box889 : List (Fin 30) := [4,5,8,12,22,26,29]
private noncomputable def box890 : List (Fin 30) := [2,4,9,16,23,26,29]
private noncomputable def box891 : List (Fin 30) := [4,6,9,14,23,24,27]
private noncomputable def box892 : List (Fin 30) := [4,6,8,14,23,24,28]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(600,box17),(180,box879),(30,box880),(30,box16),(960,box878),(180,box881),(30,box882),(30,box883),(60,box884),(30,box885),(60,box886),(120,box887),(120,box888),(30,box889),(150,box890),(60,box891),(30,box892)] [] 630
private theorem checked127 : leaf127.checkCount tally 6 475020 mask2 pos2 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos2 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq2 checked127
private theorem ok126 : SignCertificate.Excludes 29 6 pos2 seedNeg := SignCertificate.splitExcludes box878 (by decide) region6 ok127
private theorem ok2 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box31 (by decide) ok126 ok3
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok2 ok1

theorem region7 : SignCertificate.Excludes 29 6 [[0,2,13,15,19,25,28],[1,4,6,10,18,22,28],[1,4,10,13,18,22,25],[3,6,8,11,14,18,23],[1,3,7,11,17,24,27],[0,6,13,14,20,22,27],[1,4,7,14,18,22,26],[2,6,8,11,15,22,25],[0,3,6,13,19,23,29],[1,6,8,11,17,23,25],[2,4,8,11,15,23,25],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,8,10,16,17,24,27],[0,5,12,16,19,21,28]] := ok0

end MMSConjecture.N30K7
