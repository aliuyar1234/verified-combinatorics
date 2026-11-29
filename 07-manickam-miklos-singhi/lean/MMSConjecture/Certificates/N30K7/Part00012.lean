import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00009
import MMSConjecture.Certificates.N30K7.Part00010
import MMSConjecture.Certificates.N30K7.Part00011

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,8,10,16,17,24,27]
private noncomputable def box1 : List (Fin 30) := [0,3,6,13,19,23,29]
private noncomputable def box2 : List (Fin 30) := [1,6,8,11,17,23,25]
private noncomputable def box3 : List (Fin 30) := [2,4,8,11,15,23,25]
private noncomputable def box4 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box5 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box6 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box7 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box8 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8]
private noncomputable def box9 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def seedNeg : List (List (Fin 30)) := [box9]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [2,4,8,11,15,23,25] [1,6,8,11,17,23,25] [0,3,6,13,19,23,29] [0,8,10,16,17,24,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box10 : List (Fin 30) := [0,4,11,14,18,26,28]
private noncomputable def pos0 := box10 :: seedPos
private noncomputable def neg0 := box10 :: seedNeg
private noncomputable def mask0 := fullMask 1 box10 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box10 ||| a) seedEq
private noncomputable def box11 : List (Fin 30) := [1,6,8,10,16,22,27]
private noncomputable def pos1 := box11 :: seedPos
private noncomputable def neg1 := box11 :: neg0
private noncomputable def mask1 := fullMask 1 box11 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 30) := [4,9,13,15,21,24,25]
private noncomputable def box13 : List (Fin 30) := [3,9,13,17,22,24,25]
private noncomputable def box14 : List (Fin 30) := [3,7,17,20,23,24,25]
private noncomputable def box15 : List (Fin 30) := [4,9,12,16,20,24,25]
private noncomputable def box16 : List (Fin 30) := [3,8,13,15,20,24,26]
private noncomputable def box17 : List (Fin 30) := [3,10,14,19,20,23,25]
private noncomputable def box18 : List (Fin 30) := [3,10,13,18,20,24,25]
private noncomputable def box19 : List (Fin 30) := [3,11,15,17,20,23,25]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(450,box10),(1230,box11),(150,box12),(90,box13),(30,box14),(630,box9),(30,box15),(180,box16),(60,box17),(180,box18),(90,box19)] [(420,box0)] 630
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box20 : List (Fin 30) := [3,6,9,10,13,17,24]
private noncomputable def pos3 := box20 :: pos1
private noncomputable def neg3 := box20 :: neg0
private noncomputable def mask3 := fullMask 1 box20 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box20 ||| a) eq1
private noncomputable def box21 : List (Fin 30) := [2,7,13,18,22,23,27]
private noncomputable def box22 : List (Fin 30) := [1,8,15,20,22,26,27]
private noncomputable def box23 : List (Fin 30) := [1,8,17,19,23,25,27]
private noncomputable def box24 : List (Fin 30) := [2,7,12,16,21,25,27]
private noncomputable def box25 : List (Fin 30) := [2,5,8,20,23,25,29]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(150,box10),(270,box20),(90,box21),(180,box9),(60,box22),(30,box23),(30,box24),(90,box25)] [] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box26 : List (Fin 30) := [2,6,9,13,16,20,23]
private noncomputable def pos5 := box26 :: pos3
private noncomputable def neg5 := box26 :: neg0
private noncomputable def mask5 := fullMask 1 box26 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box26 ||| a) eq3
private noncomputable def box27 : List (Fin 30) := [5,7,8,20,22,24,27]
private noncomputable def box28 : List (Fin 30) := [1,7,8,21,23,27,29]
private noncomputable def box29 : List (Fin 30) := [1,5,11,19,23,25,29]
private noncomputable def box30 : List (Fin 30) := [6,8,10,12,20,26,27]
private noncomputable def box31 : List (Fin 30) := [3,5,12,18,22,24,27]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(240,box10),(390,box26),(30,box27),(60,box28),(60,box29),(60,box9),(30,box30),(30,box31)] [] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box32 : List (Fin 30) := [1,3,7,13,20,22,26]
private noncomputable def pos7 := box32 :: pos5
private noncomputable def neg7 := box32 :: neg0
private noncomputable def mask7 := fullMask 1 box32 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box32 ||| a) eq5
private noncomputable def box33 : List (Fin 30) := [5,6,9,15,17,24,29]
private noncomputable def box34 : List (Fin 30) := [6,9,11,16,17,19,29]
private noncomputable def box35 : List (Fin 30) := [6,8,10,11,17,25,29]
private noncomputable def box36 : List (Fin 30) := [2,8,10,15,18,24,29]
private noncomputable def box37 : List (Fin 30) := [6,10,12,15,18,23,25]
private noncomputable def box38 : List (Fin 30) := [5,9,11,16,19,24,25]
private noncomputable def box39 : List (Fin 30) := [9,10,11,15,18,24,25]
private noncomputable def box40 : List (Fin 30) := [4,9,11,14,17,25,27]
private noncomputable def box41 : List (Fin 30) := [2,9,10,16,17,25,29]
private noncomputable def leaf8 : SignCertificate.Tree 30 := .leaf [(60,box10),(60,box33),(330,box32),(30,box34),(30,box35),(60,box36),(150,box9),(60,box37),(30,box38),(30,box39),(30,box40),(30,box41)] [] 210
private theorem checked8 : leaf8.checkCount tally 6 475020 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box42 : List (Fin 30) := [3,6,7,10,14,22,25]
private noncomputable def pos9 := box42 :: pos7
private noncomputable def neg9 := box42 :: neg0
private noncomputable def mask9 := fullMask 1 box42 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box42 ||| a) eq7
private noncomputable def box43 : List (Fin 30) := [2,6,9,16,21,24,29]
private noncomputable def box44 : List (Fin 30) := [2,8,13,17,20,23,27]
private noncomputable def box45 : List (Fin 30) := [1,8,17,21,23,24,27]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(150,box10),(270,box42),(240,box9),(30,box43),(180,box44),(30,box45)] [] 210
private theorem checked10 : leaf10.checkCount tally 6 475020 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box46 : List (Fin 30) := [0,2,7,14,22,26,29]
private noncomputable def pos11 := box46 :: pos9
private noncomputable def neg11 := box46 :: neg0
private noncomputable def mask11 := fullMask 1 box46 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box46 ||| a) eq9
private noncomputable def box47 : List (Fin 30) := [1,5,10,15,17,20,25]
private noncomputable def pos12 := box47 :: pos9
private noncomputable def neg12 := box47 :: neg11
private noncomputable def mask12 := fullMask 1 box47 ||| mask9
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box47 ||| a) eq9
private noncomputable def box48 : List (Fin 30) := [4,7,8,12,23,24,29]
private noncomputable def box49 : List (Fin 30) := [4,7,8,14,22,24,28]
private noncomputable def box50 : List (Fin 30) := [2,4,8,17,23,27,29]
private noncomputable def box51 : List (Fin 30) := [4,8,11,13,19,24,27]
private noncomputable def box52 : List (Fin 30) := [3,9,12,13,18,23,28]
private noncomputable def box53 : List (Fin 30) := [4,9,11,12,19,23,28]
private noncomputable def box54 : List (Fin 30) := [3,7,9,18,22,24,27]
private noncomputable def box55 : List (Fin 30) := [3,7,9,13,21,23,29]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(60,box48),(450,box49),(30,box50),(1020,box46),(540,box9),(2400,box47),(780,box51),(330,box52),(150,box53),(180,box54),(360,box55)] [] 1470
private theorem checked13 : leaf13.checkCount tally 6 475020 mask9 pos9 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos9 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq9 checked13
private noncomputable def box56 : List (Fin 30) := [4,6,10,12,15,19,24]
private noncomputable def pos14 := box56 :: pos12
private noncomputable def neg14 := box56 :: neg11
private noncomputable def mask14 := fullMask 1 box56 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box56 ||| a) eq12
private noncomputable def box57 : List (Fin 30) := [1,8,15,17,20,24,28]
private noncomputable def box58 : List (Fin 30) := [3,7,9,17,23,24,27]
private noncomputable def box59 : List (Fin 30) := [3,9,11,17,18,23,27]
private noncomputable def box60 : List (Fin 30) := [1,8,11,18,21,25,28]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(210,box46),(30,box57),(270,box56),(150,box9),(90,box58),(120,box59),(30,box60)] [] 210
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box61 : List (Fin 30) := [0,7,9,15,18,23,28]
private noncomputable def pos16 := box61 :: pos14
private noncomputable def neg16 := box61 :: neg11
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,6,8,10,16,22,27] [3,6,9,10,13,17,24] [2,6,9,13,16,20,23] [1,3,7,13,20,22,26] [3,6,7,10,14,22,25] [1,5,10,15,17,20,25] [4,6,10,12,15,19,24] [0,7,9,15,18,23,28]
private theorem cached16 : fullMask 1 box61 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box61 ||| a) eq14).trans cached16
private noncomputable def box62 : List (Fin 30) := [1,3,5,8,13,25,29]
private noncomputable def pos17 := box62 :: pos14
private noncomputable def neg17 := box62 :: neg16
private noncomputable def mask17 : Nat := unionDigits% 30 1 1 seedMask [1,6,8,10,16,22,27] [3,6,9,10,13,17,24] [2,6,9,13,16,20,23] [1,3,7,13,20,22,26] [3,6,7,10,14,22,25] [1,5,10,15,17,20,25] [4,6,10,12,15,19,24] [1,3,5,8,13,25,29]
private theorem cached17 : fullMask 1 box62 ||| mask14 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box62 ||| a) eq14).trans cached17
private noncomputable def box63 : List (Fin 30) := [2,10,12,17,20,22,27]
private noncomputable def box64 : List (Fin 30) := [6,9,11,14,18,21,27]
private noncomputable def box65 : List (Fin 30) := [2,6,13,18,20,24,27]
private noncomputable def box66 : List (Fin 30) := [4,7,14,16,19,22,26]
private noncomputable def box67 : List (Fin 30) := [2,10,14,17,19,24,26]
private noncomputable def box68 : List (Fin 30) := [2,7,14,18,21,24,26]
private noncomputable def box69 : List (Fin 30) := [4,6,11,15,21,23,27]
private noncomputable def box70 : List (Fin 30) := [4,9,11,16,19,22,26]
private noncomputable def box71 : List (Fin 30) := [6,10,12,17,20,22,24]
private noncomputable def box72 : List (Fin 30) := [2,7,13,17,20,23,27]
private noncomputable def box73 : List (Fin 30) := [4,11,13,16,18,21,26]
private noncomputable def box74 : List (Fin 30) := [4,10,14,18,20,23,24]
private noncomputable def box75 : List (Fin 30) := [4,9,11,15,20,21,27]
private noncomputable def box76 : List (Fin 30) := [4,7,11,15,18,24,27]
private noncomputable def box77 : List (Fin 30) := [2,9,11,15,21,24,27]
private noncomputable def box78 : List (Fin 30) := [4,9,12,14,18,24,26]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(1260,box62),(690,box61),(60,box10),(270,box63),(30,box64),(90,box65),(150,box66),(300,box67),(60,box68),(240,box69),(450,box70),(390,box71),(510,box9),(300,box72),(150,box73),(30,box74),(30,box75),(60,box76),(240,box77),(90,box78)] [] 1260
private theorem checked18 : leaf18.checkCount tally 6 475020 mask14 pos14 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos14 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq14 checked18
private noncomputable def box79 : List (Fin 30) := [4,8,11,12,15,17,23]
private noncomputable def pos19 := box79 :: pos17
private noncomputable def neg19 := box79 :: neg16
private noncomputable def mask19 := fullMask 1 box79 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box79 ||| a) eq17
private noncomputable def box80 : List (Fin 30) := [3,6,10,18,20,24,27]
private noncomputable def box81 : List (Fin 30) := [1,9,10,18,21,25,28]
private noncomputable def box82 : List (Fin 30) := [5,9,10,17,20,24,25]
private noncomputable def box83 : List (Fin 30) := [3,6,9,16,22,25,27]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(210,box46),(240,box79),(150,box80),(150,box9),(30,box81),(30,box82),(30,box61),(60,box83)] [] 210
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box84 : List (Fin 30) := [0,6,8,12,18,25,28]
private noncomputable def pos21 := box84 :: pos19
private noncomputable def neg21 := box84 :: neg16
private noncomputable def mask21 := fullMask 1 box84 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box84 ||| a) eq19
private noncomputable def box85 : List (Fin 30) := [2,4,9,13,17,20,27]
private noncomputable def pos22 := box85 :: pos19
private noncomputable def neg22 := box85 :: neg21
private noncomputable def mask22 := fullMask 1 box85 ||| mask19
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box85 ||| a) eq19
private noncomputable def box86 : List (Fin 30) := [4,6,11,16,21,24,26]
private noncomputable def box87 : List (Fin 30) := [3,10,11,17,22,24,25]
private noncomputable def box88 : List (Fin 30) := [3,10,13,16,19,24,25]
private noncomputable def box89 : List (Fin 30) := [6,10,13,15,19,23,24]
private noncomputable def box90 : List (Fin 30) := [3,8,11,15,21,24,26]
private noncomputable def box91 : List (Fin 30) := [5,11,14,16,19,22,24]
private noncomputable def box92 : List (Fin 30) := [5,8,11,15,22,23,25]
private noncomputable def box93 : List (Fin 30) := [3,10,12,16,21,23,25]
private noncomputable def box94 : List (Fin 30) := [5,9,11,16,21,22,25]
private noncomputable def box95 : List (Fin 30) := [6,10,11,19,20,23,24]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(240,box46),(150,box9),(420,box85),(210,box61),(240,box84),(90,box86),(30,box87),(30,box88),(60,box89),(90,box90),(90,box91),(60,box92),(30,box93),(30,box94),(30,box95)] [] 420
private theorem checked23 : leaf23.checkCount tally 6 475020 mask19 pos19 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos19 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq19 checked23
private noncomputable def box96 : List (Fin 30) := [3,5,10,16,17,21,24]
private noncomputable def pos24 := box96 :: pos22
private noncomputable def neg24 := box96 :: neg21
private noncomputable def mask24 := fullMask 1 box96 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box96 ||| a) eq22
private noncomputable def box97 : List (Fin 30) := [7,10,13,14,19,20,26]
private noncomputable def box98 : List (Fin 30) := [4,9,11,13,19,20,29]
private noncomputable def box99 : List (Fin 30) := [6,9,11,13,18,22,27]
private noncomputable def box100 : List (Fin 30) := [5,9,11,13,20,23,26]
private noncomputable def box101 : List (Fin 30) := [4,9,13,15,20,22,25]
private noncomputable def box102 : List (Fin 30) := [4,10,12,15,20,22,25]
private noncomputable def box103 : List (Fin 30) := [2,8,13,15,20,23,27]
private noncomputable def box104 : List (Fin 30) := [1,9,13,19,22,23,27]
private noncomputable def box105 : List (Fin 30) := [4,7,11,14,19,23,27]
private noncomputable def box106 : List (Fin 30) := [4,9,12,13,20,22,27]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(900,box46),(2100,box96),(90,box97),(840,box10),(60,box98),(240,box99),(60,box100),(1500,box84),(480,box61),(90,box101),(90,box102),(990,box103),(60,box104),(300,box105),(300,box106)] [] 1890
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box107 : List (Fin 30) := [1,4,6,10,16,22,29]
private noncomputable def pos26 := box107 :: pos24
private noncomputable def neg26 := box107 :: neg21
private noncomputable def mask26 := fullMask 1 box107 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box107 ||| a) eq24
private noncomputable def box108 : List (Fin 30) := [3,9,13,15,18,23,26]
private noncomputable def box109 : List (Fin 30) := [3,8,14,18,19,23,25]
private noncomputable def box110 : List (Fin 30) := [3,8,11,15,21,23,26]
private noncomputable def box111 : List (Fin 30) := [2,10,13,17,20,21,27]
private noncomputable def box112 : List (Fin 30) := [2,7,12,14,20,25,27]
private noncomputable def box113 : List (Fin 30) := [3,8,11,15,18,24,27]
private noncomputable def box114 : List (Fin 30) := [3,7,11,16,20,24,26]
private noncomputable def box115 : List (Fin 30) := [2,9,13,15,20,24,26]
private noncomputable def box116 : List (Fin 30) := [5,7,11,15,19,23,26]
private noncomputable def box117 : List (Fin 30) := [5,9,12,14,19,23,25]
private noncomputable def box118 : List (Fin 30) := [3,9,11,14,19,23,27]
private noncomputable def box119 : List (Fin 30) := [2,5,14,17,21,24,27]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(210,box107),(90,box9),(30,box108),(30,box109),(30,box110),(120,box84),(30,box111),(30,box112),(30,box113),(30,box114),(90,box115),(30,box116),(30,box117),(60,box118),(60,box119)] [] 210
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box120 : List (Fin 30) := [2,3,10,13,20,22,25]
private noncomputable def pos28 := box120 :: pos26
private noncomputable def neg28 := box120 :: neg21
private noncomputable def mask28 := fullMask 1 box120 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box120 ||| a) eq26
private noncomputable def box121 : List (Fin 30) := [6,10,13,16,17,19,27]
private noncomputable def box122 : List (Fin 30) := [4,6,8,16,17,24,29]
private noncomputable def box123 : List (Fin 30) := [5,7,11,15,17,23,27]
private noncomputable def box124 : List (Fin 30) := [5,9,11,14,17,24,26]
private noncomputable def box125 : List (Fin 30) := [5,8,12,15,17,23,26]
private noncomputable def box126 : List (Fin 30) := [1,9,12,17,21,24,27]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(300,box120),(90,box9),(150,box61),(150,box84),(30,box121),(30,box122),(60,box123),(30,box124),(30,box125),(30,box126)] [] 210
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box127 : List (Fin 30) := [4,7,10,14,17,20,23]
private noncomputable def pos30 := box127 :: pos28
private noncomputable def neg30 := box127 :: neg21
private noncomputable def mask30 := fullMask 1 box127 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box127 ||| a) eq28
private noncomputable def box128 : List (Fin 30) := [2,6,13,18,21,24,26]
private noncomputable def box129 : List (Fin 30) := [3,9,12,13,19,23,27]
private noncomputable def box130 : List (Fin 30) := [1,5,13,21,22,25,27]
private noncomputable def box131 : List (Fin 30) := [2,5,12,16,21,25,27]
private noncomputable def box132 : List (Fin 30) := [3,5,11,16,21,24,27]
private noncomputable def box133 : List (Fin 30) := [3,10,13,16,19,21,26]
private noncomputable def box134 : List (Fin 30) := [3,5,10,13,19,24,29]
private noncomputable def box135 : List (Fin 30) := [3,6,10,16,19,25,27]
private noncomputable def box136 : List (Fin 30) := [2,11,13,17,19,22,26]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(60,box128),(1080,box46),(1440,box127),(420,box129),(990,box84),(30,box130),(30,box131),(570,box132),(30,box133),(420,box9),(30,box134),(210,box135),(90,box136)] [] 1260
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box137 : List (Fin 30) := [1,5,15,16,17,20,24]
private noncomputable def pos32 := box137 :: pos30
private noncomputable def neg32 := box137 :: neg21
private noncomputable def mask32 := fullMask 1 box137 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box137 ||| a) eq30
private noncomputable def box138 : List (Fin 30) := [4,7,10,13,21,23,27]
private noncomputable def box139 : List (Fin 30) := [3,9,11,12,19,21,29]
private noncomputable def box140 : List (Fin 30) := [4,9,10,14,19,22,27]
private noncomputable def box141 : List (Fin 30) := [4,10,11,14,19,22,26]
private noncomputable def box142 : List (Fin 30) := [3,9,10,13,20,24,27]
private noncomputable def box143 : List (Fin 30) := [3,9,11,14,21,23,26]
private noncomputable def box144 : List (Fin 30) := [3,7,9,11,22,23,29]
private noncomputable def box145 : List (Fin 30) := [2,4,10,13,19,27,29]
private noncomputable def box146 : List (Fin 30) := [2,9,11,16,19,23,27]
private noncomputable def box147 : List (Fin 30) := [3,8,10,13,19,25,27]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(90,box46),(240,box137),(90,box138),(180,box84),(30,box139),(30,box10),(30,box140),(30,box141),(30,box142),(30,box143),(60,box144),(30,box145),(30,box146),(60,box147)] [(60,box0)] 210
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box148 : List (Fin 30) := [2,5,6,10,16,24,27]
private noncomputable def pos34 := box148 :: pos32
private noncomputable def neg34 := box148 :: neg21
private noncomputable def mask34 : Nat := unionDigits% 30 1 1 mask17 [4,8,11,12,15,17,23] [2,4,9,13,17,20,27] [3,5,10,16,17,21,24] [1,4,6,10,16,22,29] [2,3,10,13,20,22,25] [4,7,10,14,17,20,23] [1,5,15,16,17,20,24] [2,5,6,10,16,24,27]
private theorem cached34 : fullMask 1 box148 ||| mask32 = mask34 := by decide +kernel
private theorem eq34 : fullUnion 1 pos34 = mask34 := (congrArg (fun a => fullMask 1 box148 ||| a) eq32).trans cached34
private noncomputable def box149 : List (Fin 30) := [4,8,12,17,19,22,25]
private noncomputable def box150 : List (Fin 30) := [4,9,12,16,19,22,25]
private noncomputable def box151 : List (Fin 30) := [3,9,12,17,20,22,25]
private noncomputable def box152 : List (Fin 30) := [3,11,13,15,20,22,25]
private noncomputable def box153 : List (Fin 30) := [3,8,12,14,20,23,26]
private noncomputable def box154 : List (Fin 30) := [3,9,11,14,20,23,26]
private noncomputable def box155 : List (Fin 30) := [1,8,12,13,21,23,29]
private noncomputable def box156 : List (Fin 30) := [1,4,13,19,21,23,29]
private noncomputable def box157 : List (Fin 30) := [4,8,13,15,19,21,26]
private noncomputable def box158 : List (Fin 30) := [4,9,14,16,19,21,25]
private noncomputable def box159 : List (Fin 30) := [4,9,13,14,20,21,26]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(90,box46),(90,box149),(30,box150),(420,box148),(60,box84),(240,box9),(210,box61),(150,box10),(30,box151),(180,box152),(30,box153),(90,box154),(30,box155),(60,box156),(30,box157),(30,box158),(30,box159)] [] 420
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box160 : List (Fin 30) := [3,5,11,15,19,21,24]
private noncomputable def pos36 := box160 :: pos34
private noncomputable def neg36 := box160 :: neg21
private noncomputable def mask36 := fullMask 1 box160 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box160 ||| a) eq34
private noncomputable def box161 : List (Fin 30) := [4,10,13,16,17,20,27]
private noncomputable def box162 : List (Fin 30) := [4,7,10,13,20,23,27]
private noncomputable def box163 : List (Fin 30) := [2,8,10,14,17,23,29]
private noncomputable def box164 : List (Fin 30) := [4,9,13,14,17,23,26]
private noncomputable def box165 : List (Fin 30) := [6,9,12,15,17,22,25]
private noncomputable def box166 : List (Fin 30) := [1,8,14,17,20,23,27]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(180,box46),(210,box160),(30,box61),(180,box84),(90,box161),(90,box162),(30,box163),(30,box164),(30,box165),(30,box166)] [] 210
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box167 : List (Fin 30) := [1,6,8,14,18,22,26]
private noncomputable def pos38 := box167 :: pos36
private noncomputable def neg38 := box167 :: neg21
private noncomputable def mask38 := fullMask 1 box167 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box167 ||| a) eq36
private noncomputable def box168 : List (Fin 30) := [2,5,11,13,17,25,29]
private noncomputable def box169 : List (Fin 30) := [2,3,11,16,20,25,29]
private noncomputable def box170 : List (Fin 30) := [2,4,11,15,19,24,29]
private noncomputable def box171 : List (Fin 30) := [3,5,10,14,17,23,29]
private noncomputable def box172 : List (Fin 30) := [3,9,11,15,17,23,27]
private noncomputable def box173 : List (Fin 30) := [3,4,11,17,23,24,27]
private noncomputable def box174 : List (Fin 30) := [3,9,11,17,20,23,25]
private noncomputable def box175 : List (Fin 30) := [3,4,9,13,21,24,29]
private noncomputable def box176 : List (Fin 30) := [4,9,13,16,17,24,25]
private noncomputable def box177 : List (Fin 30) := [4,9,11,13,16,24,27]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(120,box168),(150,box84),(690,box167),(30,box169),(90,box170),(30,box171),(270,box9),(60,box172),(30,box173),(30,box174),(150,box175),(90,box176),(60,box177)] [] 420
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box178 : List (Fin 30) := [3,4,7,10,15,19,29]
private noncomputable def pos40 := box178 :: pos38
private noncomputable def neg40 := box178 :: neg21
private noncomputable def mask40 := fullMask 1 box178 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box178 ||| a) eq38
private noncomputable def box179 : List (Fin 30) := [1,9,14,17,21,23,26]
private noncomputable def box180 : List (Fin 30) := [3,10,12,14,17,22,27]
private noncomputable def box181 : List (Fin 30) := [2,4,12,14,22,24,28]
private noncomputable def box182 : List (Fin 30) := [5,9,13,16,18,22,24]
private noncomputable def box183 : List (Fin 30) := [2,6,13,17,21,22,27]
private noncomputable def box184 : List (Fin 30) := [2,10,11,16,19,22,27]
private noncomputable def box185 : List (Fin 30) := [2,9,14,16,18,23,26]
private noncomputable def box186 : List (Fin 30) := [2,8,13,15,20,23,26]
private noncomputable def box187 : List (Fin 30) := [2,5,12,17,20,24,27]
private noncomputable def box188 : List (Fin 30) := [1,10,13,18,20,23,26]
private noncomputable def box189 : List (Fin 30) := [1,5,13,16,23,25,27]
private noncomputable def box190 : List (Fin 30) := [2,8,11,16,21,22,27]
private noncomputable def box191 : List (Fin 30) := [2,9,11,14,22,24,26]
private noncomputable def box192 : List (Fin 30) := [5,8,11,14,19,23,25]
private noncomputable def box193 : List (Fin 30) := [1,6,13,17,21,24,27]
private noncomputable def box194 : List (Fin 30) := [1,6,11,19,22,24,27]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(390,box46),(11970,box84),(16200,box178),(8910,box179),(390,box180),(4230,box9),(390,box181),(3510,box182),(750,box183),(2940,box184),(300,box185),(1590,box186),(4230,box187),(810,box188),(3000,box189),(1410,box190),(4590,box191),(1620,box192),(2310,box193),(1560,box194)] [] 16590
private theorem checked41 : leaf41.checkCount tally 6 475020 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box195 : List (Fin 30) := [1,4,9,15,21,23,26]
private noncomputable def pos42 := box195 :: pos40
private noncomputable def neg42 := box195 :: neg21
private noncomputable def mask42 := fullMask 1 box195 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box195 ||| a) eq40
private noncomputable def box196 : List (Fin 30) := [3,7,11,14,20,22,27]
private noncomputable def box197 : List (Fin 30) := [3,5,10,14,16,24,29]
private noncomputable def box198 : List (Fin 30) := [2,6,11,14,18,22,29]
private noncomputable def box199 : List (Fin 30) := [2,5,11,13,18,24,29]
private noncomputable def box200 : List (Fin 30) := [2,7,9,13,17,24,29]
private noncomputable def box201 : List (Fin 30) := [2,5,11,14,17,24,29]
private noncomputable def box202 : List (Fin 30) := [2,6,10,17,20,24,27]
private noncomputable def box203 : List (Fin 30) := [3,8,13,16,19,20,27]
private noncomputable def box204 : List (Fin 30) := [5,10,11,17,19,20,25]
private noncomputable def box205 : List (Fin 30) := [2,7,10,15,17,22,29]
private noncomputable def box206 : List (Fin 30) := [3,6,13,16,18,22,27]
private noncomputable def box207 : List (Fin 30) := [2,7,12,14,19,24,27]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(630,box195),(450,box84),(180,box9),(240,box196),(120,box197),(60,box198),(30,box199),(240,box200),(120,box201),(30,box202),(180,box203),(180,box204),(60,box205),(90,box206),(90,box207)] [] 630
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box208 : List (Fin 30) := [4,8,10,12,17,20,25]
private noncomputable def pos44 := box208 :: pos42
private noncomputable def neg44 := box208 :: neg21
private noncomputable def mask44 := fullMask 1 box208 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box208 ||| a) eq42
private noncomputable def box209 : List (Fin 30) := [3,6,9,13,18,24,28]
private noncomputable def box210 : List (Fin 30) := [3,6,9,16,19,24,27]
private noncomputable def box211 : List (Fin 30) := [5,10,11,15,18,23,24]
private noncomputable def box212 : List (Fin 30) := [3,6,10,15,20,23,27]
private noncomputable def box213 : List (Fin 30) := [1,5,13,18,21,24,27]
private noncomputable def box214 : List (Fin 30) := [2,6,14,15,19,23,27]
private noncomputable def box215 : List (Fin 30) := [1,5,11,16,18,24,29]
private noncomputable def box216 : List (Fin 30) := [3,9,11,13,18,24,26]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(180,box46),(210,box208),(60,box61),(120,box9),(30,box209),(60,box210),(30,box211),(90,box212),(30,box213),(30,box214),(30,box215),(30,box216)] [] 210
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box217 : List (Fin 30) := [3,10,13,15,17,19,24]
private noncomputable def pos46 := box217 :: pos44
private noncomputable def neg46 := box217 :: neg21
private noncomputable def mask46 := fullMask 1 box217 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box217 ||| a) eq44
private noncomputable def box218 : List (Fin 30) := [4,7,11,16,21,22,25]
private noncomputable def box219 : List (Fin 30) := [3,5,11,16,21,22,27]
private noncomputable def box220 : List (Fin 30) := [4,9,11,16,20,22,24]
private noncomputable def box221 : List (Fin 30) := [5,7,9,11,20,23,27]
private noncomputable def box222 : List (Fin 30) := [2,9,11,16,19,21,27]
private noncomputable def box223 : List (Fin 30) := [1,4,9,18,21,23,29]
private noncomputable def box224 : List (Fin 30) := [4,5,11,13,17,21,29]
private noncomputable def box225 : List (Fin 30) := [1,4,8,13,20,26,29]
private noncomputable def box226 : List (Fin 30) := [4,5,9,14,18,21,29]
private noncomputable def box227 : List (Fin 30) := [3,6,9,15,20,23,27]
private noncomputable def box228 : List (Fin 30) := [4,5,9,16,20,23,27]
private noncomputable def box229 : List (Fin 30) := [4,6,9,14,19,23,27]
private noncomputable def box230 : List (Fin 30) := [2,5,11,15,21,24,27]
private noncomputable def box231 : List (Fin 30) := [2,6,11,17,21,23,26]
private noncomputable def box232 : List (Fin 30) := [4,10,11,15,20,21,25]
private noncomputable def box233 : List (Fin 30) := [4,8,11,14,17,23,26]
private noncomputable def box234 : List (Fin 30) := [4,9,11,13,18,22,26]
private noncomputable def box235 : List (Fin 30) := [1,9,11,14,21,24,27]
private noncomputable def box236 : List (Fin 30) := [3,6,11,14,18,23,27]
private noncomputable def box237 : List (Fin 30) := [1,5,10,14,20,23,29]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(5640,box84),(4890,box46),(5850,box217),(840,box218),(480,box219),(480,box220),(1200,box221),(1110,box222),(510,box223),(60,box224),(750,box225),(90,box226),(180,box227),(2730,box228),(210,box229),(450,box230),(480,box231),(1290,box9),(450,box232),(540,box233),(270,box234),(150,box235),(420,box236),(630,box237)] [] 6930
private theorem checked47 : leaf47.checkCount tally 6 475020 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box238 : List (Fin 30) := [1,8,11,13,20,21,28]
private noncomputable def box239 : List (Fin 30) := [1,8,10,18,21,23,26]
private noncomputable def box240 : List (Fin 30) := [1,8,10,15,21,23,27]
private noncomputable def box241 : List (Fin 30) := [2,9,10,18,19,23,25]
private noncomputable def box242 : List (Fin 30) := [2,4,12,16,18,20,29]
private noncomputable def box243 : List (Fin 30) := [2,4,11,16,18,22,28]
private noncomputable def box244 : List (Fin 30) := [3,4,10,13,17,22,29]
private noncomputable def box245 : List (Fin 30) := [3,4,13,16,19,22,27]
private noncomputable def box246 : List (Fin 30) := [7,9,11,15,16,21,24]
private noncomputable def box247 : List (Fin 30) := [6,10,13,15,16,22,23]
private noncomputable def box248 : List (Fin 30) := [1,3,14,19,20,24,27]
private noncomputable def box249 : List (Fin 30) := [1,3,7,19,20,24,29]
private noncomputable def box250 : List (Fin 30) := [1,6,16,17,20,22,26]
private noncomputable def box251 : List (Fin 30) := [1,5,7,17,20,24,28]
private noncomputable def box252 : List (Fin 30) := [4,5,11,14,20,23,26]
private noncomputable def box253 : List (Fin 30) := [2,5,10,11,17,23,29]
private noncomputable def box254 : List (Fin 30) := [2,5,11,13,20,24,27]
private noncomputable def box255 : List (Fin 30) := [4,5,10,14,21,23,26]
private noncomputable def box256 : List (Fin 30) := [2,9,12,15,19,21,26]
private noncomputable def box257 : List (Fin 30) := [5,7,13,15,16,20,26]
private noncomputable def box258 : List (Fin 30) := [1,7,13,15,19,22,27]
private noncomputable def box259 : List (Fin 30) := [3,6,9,16,17,23,27]
private noncomputable def box260 : List (Fin 30) := [1,7,9,16,20,24,27]
private noncomputable def box261 : List (Fin 30) := [2,4,8,17,21,24,27]
private noncomputable def box262 : List (Fin 30) := [1,4,9,13,17,25,29]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(9690,box238),(8430,box239),(24540,box240),(21690,box241),(192690,box84),(12450,box242),(30750,box243),(89070,box244),(17490,box245),(95640,box246),(10200,box247),(96750,box248),(6990,box249),(7410,box250),(15930,box251),(50310,box252),(49500,box253),(13170,box254),(56370,box46),(45630,box255),(51420,box256),(29490,box257),(37770,box258),(38760,box259),(6870,box260),(13710,box261),(34680,box262)] [] 249060
private theorem checked48 : leaf48.checkCount tally 6 475020 mask46 pos46 neg21 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq46 checked48
private theorem ok46 : SignCertificate.Excludes 29 6 pos44 neg21 := SignCertificate.splitExcludes box217 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg21 := SignCertificate.splitExcludes box208 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg21 := SignCertificate.splitExcludes box195 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg21 := SignCertificate.splitExcludes box178 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg21 := SignCertificate.splitExcludes box167 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg21 := SignCertificate.splitExcludes box160 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg21 := SignCertificate.splitExcludes box148 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg21 := SignCertificate.splitExcludes box137 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg21 := SignCertificate.splitExcludes box127 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg21 := SignCertificate.splitExcludes box120 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg21 := SignCertificate.splitExcludes box107 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg21 := SignCertificate.splitExcludes box96 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.splitExcludes box85 (by decide) ok24 ok23
private noncomputable def box263 : List (Fin 30) := [1,5,8,16,19,21,25]
private noncomputable def pos49 := box263 :: pos21
private noncomputable def neg49 := box263 :: neg16
private noncomputable def mask49 := fullMask 1 box263 ||| mask21
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box263 ||| a) eq21
private noncomputable def box264 : List (Fin 30) := [3,8,11,13,19,22,28]
private noncomputable def box265 : List (Fin 30) := [4,8,11,13,15,24,29]
private noncomputable def box266 : List (Fin 30) := [3,9,13,14,18,22,27]
private noncomputable def box267 : List (Fin 30) := [3,7,11,13,21,24,27]
private noncomputable def box268 : List (Fin 30) := [3,8,10,12,17,24,29]
private noncomputable def box269 : List (Fin 30) := [3,6,11,12,20,23,29]
private noncomputable def box270 : List (Fin 30) := [3,7,11,13,16,24,29]
private noncomputable def box271 : List (Fin 30) := [3,6,13,14,17,24,28]
private noncomputable def box272 : List (Fin 30) := [3,6,12,15,20,23,27]
private noncomputable def box273 : List (Fin 30) := [4,9,12,13,17,24,27]
private noncomputable def box274 : List (Fin 30) := [3,7,10,14,20,24,27]
private noncomputable def box275 : List (Fin 30) := [3,8,11,14,18,24,27]
private noncomputable def box276 : List (Fin 30) := [2,8,11,13,20,24,28]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(60,box264),(690,box46),(2670,box263),(480,box265),(660,box10),(240,box266),(960,box61),(120,box267),(210,box268),(480,box269),(30,box270),(180,box271),(450,box272),(750,box273),(90,box274),(30,box275),(30,box276)] [(30,box0)] 1890
private theorem checked50 : leaf50.checkCount tally 6 475020 mask21 pos21 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos21 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq21 checked50
private noncomputable def box277 : List (Fin 30) := [3,6,9,12,15,22,25]
private noncomputable def pos51 := box277 :: pos49
private noncomputable def neg51 := box277 :: neg16
private noncomputable def mask51 := fullMask 1 box277 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box277 ||| a) eq49
private noncomputable def box278 : List (Fin 30) := [2,7,11,16,20,24,27]
private noncomputable def box279 : List (Fin 30) := [4,10,11,17,19,20,27]
private noncomputable def box280 : List (Fin 30) := [4,5,11,17,19,24,27]
private noncomputable def box281 : List (Fin 30) := [3,8,11,17,20,21,27]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(120,box46),(180,box9),(300,box277),(90,box278),(30,box279),(90,box61),(30,box280),(30,box281),(30,box10)] [] 210
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box282 : List (Fin 30) := [4,6,11,13,17,20,24]
private noncomputable def pos53 := box282 :: pos51
private noncomputable def neg53 := box282 :: neg16
private noncomputable def mask53 := fullMask 1 box282 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box282 ||| a) eq51
private noncomputable def box283 : List (Fin 30) := [3,5,10,16,21,25,27]
private noncomputable def box284 : List (Fin 30) := [1,9,12,16,22,25,27]
private noncomputable def box285 : List (Fin 30) := [3,9,12,15,18,23,26]
private noncomputable def box286 : List (Fin 30) := [3,8,10,15,19,23,27]
private noncomputable def box287 : List (Fin 30) := [2,9,10,12,19,24,29]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(180,box46),(90,box9),(240,box282),(90,box283),(120,box61),(30,box284),(30,box285),(90,box286),(30,box287)] [] 210
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box288 : List (Fin 30) := [1,2,5,12,17,25,29]
private noncomputable def pos55 := box288 :: pos53
private noncomputable def neg55 := box288 :: neg16
private noncomputable def mask55 := fullMask 1 box288 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box288 ||| a) eq53
private noncomputable def box289 : List (Fin 30) := [4,7,11,14,20,24,26]
private noncomputable def box290 : List (Fin 30) := [4,9,11,13,19,22,27]
private noncomputable def box291 : List (Fin 30) := [3,8,10,16,20,24,26]
private noncomputable def box292 : List (Fin 30) := [6,8,10,14,20,22,26]
private noncomputable def box293 : List (Fin 30) := [6,8,13,16,20,22,24]
private noncomputable def box294 : List (Fin 30) := [4,10,14,16,20,22,24]
private noncomputable def box295 : List (Fin 30) := [4,8,14,18,20,23,24]
private noncomputable def box296 : List (Fin 30) := [3,8,11,16,18,22,27]
private noncomputable def box297 : List (Fin 30) := [3,6,10,15,20,24,27]
private noncomputable def box298 : List (Fin 30) := [3,6,10,14,21,24,27]
private noncomputable def box299 : List (Fin 30) := [6,8,11,13,19,23,26]
private noncomputable def box300 : List (Fin 30) := [4,8,10,16,20,21,27]
private noncomputable def box301 : List (Fin 30) := [4,7,11,13,20,23,27]
private noncomputable def box302 : List (Fin 30) := [3,11,13,15,19,21,26]
private noncomputable def box303 : List (Fin 30) := [3,11,12,14,20,22,26]
private noncomputable def box304 : List (Fin 30) := [3,9,12,18,19,21,26]
private noncomputable def box305 : List (Fin 30) := [3,6,11,19,21,23,26]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(2520,box288),(420,box289),(690,box9),(1830,box61),(630,box290),(480,box291),(540,box292),(60,box293),(570,box294),(90,box295),(690,box296),(30,box297),(870,box298),(120,box299),(30,box300),(270,box301),(150,box302),(510,box157),(30,box303),(60,box304),(210,box305)] [] 2520
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box306 : List (Fin 30) := [2,4,8,12,13,23,27]
private noncomputable def pos57 := box306 :: pos55
private noncomputable def neg57 := box306 :: neg16
private noncomputable def mask57 := fullMask 1 box306 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box306 ||| a) eq55
private noncomputable def box307 : List (Fin 30) := [1,6,11,17,20,23,29]
private noncomputable def box308 : List (Fin 30) := [1,6,10,15,20,25,29]
private noncomputable def box309 : List (Fin 30) := [6,10,11,17,19,22,24]
private noncomputable def box310 : List (Fin 30) := [6,9,11,16,19,21,25]
private noncomputable def box311 : List (Fin 30) := [5,10,11,17,19,21,25]
private noncomputable def box312 : List (Fin 30) := [5,10,14,17,18,20,25]
private noncomputable def box313 : List (Fin 30) := [3,6,11,17,20,24,26]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(30,box307),(330,box46),(420,box306),(60,box308),(210,box9),(90,box309),(210,box61),(90,box310),(120,box311),(150,box312),(90,box313)] [] 420
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box314 : List (Fin 30) := [3,4,8,11,20,23,25]
private noncomputable def pos59 := box314 :: pos57
private noncomputable def neg59 := box314 :: neg16
private noncomputable def mask59 : Nat := unionDigits% 30 1 1 mask17 [4,8,11,12,15,17,23] [0,6,8,12,18,25,28] [1,5,8,16,19,21,25] [3,6,9,12,15,22,25] [4,6,11,13,17,20,24] [1,2,5,12,17,25,29] [2,4,8,12,13,23,27] [3,4,8,11,20,23,25]
private theorem cached59 : fullMask 1 box314 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box314 ||| a) eq57).trans cached59
private noncomputable def box315 : List (Fin 30) := [5,10,12,13,17,21,27]
private noncomputable def box316 : List (Fin 30) := [5,9,10,14,17,22,27]
private noncomputable def box317 : List (Fin 30) := [1,6,14,15,17,26,29]
private noncomputable def box318 : List (Fin 30) := [2,9,13,16,18,24,26]
private noncomputable def box319 : List (Fin 30) := [6,8,13,15,18,19,27]
private noncomputable def box320 : List (Fin 30) := [2,10,13,15,18,22,27]
private noncomputable def box321 : List (Fin 30) := [6,8,10,13,17,23,27]
private noncomputable def box322 : List (Fin 30) := [5,6,13,15,17,23,27]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(120,box46),(210,box314),(90,box61),(180,box9),(30,box315),(60,box316),(30,box317),(60,box318),(30,box319),(30,box320),(30,box321),(30,box322)] [] 210
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box323 : List (Fin 30) := [1,3,6,13,20,25,27]
private noncomputable def pos61 := box323 :: pos59
private noncomputable def neg61 := box323 :: neg16
private noncomputable def mask61 := fullMask 1 box323 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box323 ||| a) eq59
private noncomputable def box324 : List (Fin 30) := [4,7,9,15,21,24,26]
private noncomputable def box325 : List (Fin 30) := [4,10,12,15,21,23,24]
private noncomputable def box326 : List (Fin 30) := [2,8,11,14,16,23,29]
private noncomputable def box327 : List (Fin 30) := [4,9,13,17,19,22,24]
private noncomputable def box328 : List (Fin 30) := [4,8,11,15,19,22,26]
private noncomputable def box329 : List (Fin 30) := [4,8,10,17,18,23,26]
private noncomputable def box330 : List (Fin 30) := [4,7,12,14,19,23,26]
private noncomputable def box331 : List (Fin 30) := [2,5,11,15,17,24,29]
private noncomputable def box332 : List (Fin 30) := [4,7,11,14,19,24,26]
private noncomputable def box333 : List (Fin 30) := [2,9,11,17,19,24,26]
private noncomputable def box334 : List (Fin 30) := [5,9,11,14,18,21,26]
private noncomputable def box335 : List (Fin 30) := [4,8,12,17,21,23,24]
private noncomputable def box336 : List (Fin 30) := [4,8,11,12,16,22,29]
private noncomputable def box337 : List (Fin 30) := [5,8,12,14,17,22,26]
private noncomputable def box338 : List (Fin 30) := [5,10,12,16,18,22,24]
private noncomputable def box339 : List (Fin 30) := [4,7,10,11,17,24,29]
private noncomputable def box340 : List (Fin 30) := [2,8,10,15,17,22,29]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(1020,box46),(5250,box323),(2580,box61),(2670,box9),(270,box324),(720,box325),(900,box326),(660,box327),(480,box328),(420,box329),(390,box330),(60,box331),(660,box332),(390,box333),(1350,box334),(240,box335),(60,box336),(270,box337),(900,box338),(1350,box339),(1860,box340)] [] 5250
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box341 : List (Fin 30) := [1,3,8,15,19,23,27]
private noncomputable def pos63 := box341 :: pos61
private noncomputable def neg63 := box341 :: neg16
private noncomputable def mask63 := fullMask 1 box341 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box341 ||| a) eq61
private noncomputable def box342 : List (Fin 30) := [2,6,9,13,18,25,29]
private noncomputable def box343 : List (Fin 30) := [6,9,11,16,17,22,25]
private noncomputable def box344 : List (Fin 30) := [4,9,11,14,17,24,26]
private noncomputable def box345 : List (Fin 30) := [4,10,11,13,18,24,26]
private noncomputable def box346 : List (Fin 30) := [6,10,11,13,18,21,26]
private noncomputable def box347 : List (Fin 30) := [4,7,10,13,18,20,29]
private noncomputable def box348 : List (Fin 30) := [4,7,10,12,17,24,28]
private noncomputable def box349 : List (Fin 30) := [5,6,10,11,17,24,29]
private noncomputable def box350 : List (Fin 30) := [5,10,13,14,18,21,25]
private noncomputable def box351 : List (Fin 30) := [6,9,12,13,18,24,25]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(30,box342),(120,box46),(270,box341),(120,box9),(90,box343),(30,box344),(30,box345),(30,box346),(30,box347),(60,box348),(30,box349),(60,box350),(30,box351)] [(30,box0)] 210
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box352 : List (Fin 30) := [1,5,12,14,19,21,25]
private noncomputable def pos65 := box352 :: pos63
private noncomputable def neg65 := box352 :: neg16
private noncomputable def mask65 := fullMask 1 box352 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box352 ||| a) eq63
private noncomputable def box353 : List (Fin 30) := [2,6,8,13,18,26,29]
private noncomputable def box354 : List (Fin 30) := [4,6,10,13,17,24,28]
private noncomputable def box355 : List (Fin 30) := [3,7,11,15,17,24,27]
private noncomputable def box356 : List (Fin 30) := [3,9,11,15,18,23,26]
private noncomputable def box357 : List (Fin 30) := [4,6,9,11,18,24,29]
private noncomputable def box358 : List (Fin 30) := [4,8,9,13,17,23,28]
private noncomputable def box359 : List (Fin 30) := [3,6,9,13,20,24,28]
private noncomputable def box360 : List (Fin 30) := [2,8,11,16,20,22,27]
private noncomputable def box361 : List (Fin 30) := [2,8,11,17,20,23,26]
private noncomputable def box362 : List (Fin 30) := [2,7,11,15,20,23,27]
private noncomputable def box363 : List (Fin 30) := [3,8,10,13,19,24,27]
private noncomputable def box364 : List (Fin 30) := [2,8,10,16,20,23,27]
private noncomputable def box365 : List (Fin 30) := [3,4,11,16,18,23,29]
private noncomputable def box366 : List (Fin 30) := [3,6,10,13,17,23,29]
private noncomputable def box367 : List (Fin 30) := [4,6,10,15,18,24,27]
private noncomputable def box368 : List (Fin 30) := [4,8,10,16,17,22,27]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(30,box353),(540,box46),(1410,box352),(30,box354),(210,box355),(30,box356),(330,box357),(60,box358),(480,box61),(360,box359),(120,box360),(180,box361),(30,box362),(300,box363),(120,box364),(30,box365),(330,box366),(30,box367),(330,box10),(450,box368)] [] 1260
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box369 : List (Fin 30) := [1,5,10,13,19,21,27]
private noncomputable def pos67 := box369 :: pos65
private noncomputable def neg67 := box369 :: neg16
private noncomputable def mask67 := fullMask 1 box369 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box369 ||| a) eq65
private noncomputable def box370 : List (Fin 30) := [3,4,12,16,20,23,28]
private noncomputable def box371 : List (Fin 30) := [3,9,12,16,18,24,25]
private noncomputable def box372 : List (Fin 30) := [4,9,12,15,17,24,25]
private noncomputable def box373 : List (Fin 30) := [3,7,12,16,18,23,26]
private noncomputable def box374 : List (Fin 30) := [3,8,11,15,18,23,26]
private noncomputable def box375 : List (Fin 30) := [3,6,8,15,18,22,29]
private noncomputable def box376 : List (Fin 30) := [3,7,8,16,17,25,28]
private noncomputable def box377 : List (Fin 30) := [3,6,11,17,20,23,26]
private noncomputable def box378 : List (Fin 30) := [2,4,8,16,20,25,29]
private noncomputable def box379 : List (Fin 30) := [3,6,14,17,20,24,25]
private noncomputable def box380 : List (Fin 30) := [2,6,12,15,17,24,28]
private noncomputable def box381 : List (Fin 30) := [4,6,9,11,17,24,29]
private noncomputable def box382 : List (Fin 30) := [3,6,10,12,16,24,29]
private noncomputable def box383 : List (Fin 30) := [4,8,13,16,17,24,25]
private noncomputable def box384 : List (Fin 30) := [4,8,12,14,17,23,26]
private noncomputable def box385 : List (Fin 30) := [4,8,11,16,20,22,25]
private noncomputable def box386 : List (Fin 30) := [3,8,12,15,17,24,26]
private noncomputable def leaf68 : SignCertificate.Tree 30 := .leaf [(1530,box46),(120,box370),(4230,box369),(990,box371),(210,box372),(30,box373),(180,box374),(330,box375),(150,box10),(1890,box61),(120,box376),(570,box377),(750,box378),(420,box379),(630,box380),(480,box381),(480,box382),(30,box383),(780,box384),(1050,box385),(330,box386)] [] 3570
private theorem checked68 : leaf68.checkCount tally 6 475020 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 29 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box387 : List (Fin 30) := [3,6,8,10,17,23,27]
private noncomputable def pos69 := box387 :: pos67
private noncomputable def neg69 := box387 :: neg16
private noncomputable def mask69 := fullMask 1 box387 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box387 ||| a) eq67
private noncomputable def box388 : List (Fin 30) := [4,9,12,15,19,21,25]
private noncomputable def box389 : List (Fin 30) := [1,10,11,13,18,24,29]
private noncomputable def box390 : List (Fin 30) := [4,8,10,15,20,24,25]
private noncomputable def box391 : List (Fin 30) := [2,11,12,15,20,24,25]
private noncomputable def box392 : List (Fin 30) := [5,9,13,15,18,20,25]
private noncomputable def box393 : List (Fin 30) := [4,8,13,16,19,22,24]
private noncomputable def box394 : List (Fin 30) := [4,7,13,18,20,22,24]
private noncomputable def leaf70 : SignCertificate.Tree 30 := .leaf [(150,box46),(210,box387),(150,box9),(60,box388),(30,box389),(30,box390),(60,box10),(60,box391),(30,box61),(60,box392),(30,box393),(30,box394)] [] 210
private theorem checked70 : leaf70.checkCount tally 6 475020 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 29 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box395 : List (Fin 30) := [6,8,10,13,15,18,21]
private noncomputable def pos71 := box395 :: pos69
private noncomputable def neg71 := box395 :: neg16
private noncomputable def mask71 := fullMask 1 box395 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box395 ||| a) eq69
private noncomputable def box396 : List (Fin 30) := [3,9,11,12,19,24,27]
private noncomputable def box397 : List (Fin 30) := [3,4,9,13,20,24,29]
private noncomputable def box398 : List (Fin 30) := [3,4,9,16,19,25,28]
private noncomputable def box399 : List (Fin 30) := [3,5,11,14,20,25,27]
private noncomputable def box400 : List (Fin 30) := [3,5,10,16,20,24,27]
private noncomputable def box401 : List (Fin 30) := [1,4,11,16,22,25,28]
private noncomputable def box402 : List (Fin 30) := [1,4,12,17,24,26,27]
private noncomputable def box403 : List (Fin 30) := [1,7,11,17,20,25,27]
private noncomputable def box404 : List (Fin 30) := [1,8,11,16,20,25,27]
private noncomputable def box405 : List (Fin 30) := [2,4,10,17,22,25,27]
private noncomputable def box406 : List (Fin 30) := [1,4,9,16,22,24,29]
private noncomputable def box407 : List (Fin 30) := [2,9,12,17,19,22,25]
private noncomputable def box408 : List (Fin 30) := [4,8,10,14,20,24,25]
private noncomputable def box409 : List (Fin 30) := [3,7,12,16,20,22,25]
private noncomputable def box410 : List (Fin 30) := [3,5,9,18,23,24,26]
private noncomputable def box411 : List (Fin 30) := [3,6,12,17,20,24,25]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(1020,box46),(210,box396),(1380,box395),(90,box397),(150,box10),(300,box398),(210,box61),(750,box9),(240,box399),(360,box400),(60,box401),(180,box402),(180,box403),(30,box404),(270,box405),(360,box406),(180,box407),(60,box408),(60,box409),(120,box410),(90,box411)] [] 1470
private theorem checked72 : leaf72.checkCount tally 6 475020 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box412 : List (Fin 30) := [1,2,8,14,23,25,27]
private noncomputable def pos73 := box412 :: pos71
private noncomputable def neg73 := box412 :: neg16
private noncomputable def mask73 := fullMask 1 box412 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box412 ||| a) eq71
private noncomputable def box413 : List (Fin 30) := [1,10,12,19,20,24,25]
private noncomputable def box414 : List (Fin 30) := [5,6,13,17,19,20,26]
private noncomputable def box415 : List (Fin 30) := [6,9,11,14,18,20,25]
private noncomputable def box416 : List (Fin 30) := [3,9,12,17,18,22,24]
private noncomputable def box417 : List (Fin 30) := [3,7,10,11,18,22,29]
private noncomputable def box418 : List (Fin 30) := [3,7,11,16,18,22,26]
private noncomputable def box419 : List (Fin 30) := [3,10,13,16,18,20,25]
private noncomputable def box420 : List (Fin 30) := [4,6,9,13,17,21,29]
private noncomputable def box421 : List (Fin 30) := [4,6,10,12,17,21,29]
private noncomputable def box422 : List (Fin 30) := [4,5,10,15,17,20,29]
private noncomputable def box423 : List (Fin 30) := [4,7,9,13,16,20,29]
private noncomputable def box424 : List (Fin 30) := [6,9,11,13,17,21,26]
private noncomputable def box425 : List (Fin 30) := [3,6,10,13,17,24,28]
private noncomputable def box426 : List (Fin 30) := [1,10,11,17,20,24,26]
private noncomputable def box427 : List (Fin 30) := [3,6,11,13,20,24,27]
private noncomputable def box428 : List (Fin 30) := [1,6,13,15,18,22,29]
private noncomputable def box429 : List (Fin 30) := [1,6,11,15,18,23,29]
private noncomputable def box430 : List (Fin 30) := [3,6,10,15,20,24,26]
private noncomputable def box431 : List (Fin 30) := [3,10,12,15,19,22,24]
private noncomputable def box432 : List (Fin 30) := [5,8,11,15,19,22,24]
private noncomputable def box433 : List (Fin 30) := [2,4,11,13,18,24,29]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(3990,box413),(5010,box46),(39750,box412),(12450,box61),(28110,box9),(2820,box414),(1500,box415),(1560,box416),(3300,box417),(14730,box418),(330,box419),(7500,box420),(7080,box421),(10500,box422),(10080,box423),(2880,box424),(5010,box425),(540,box426),(5820,box427),(720,box428),(570,box429),(9990,box430),(4830,box431),(5820,box432),(9600,box234),(810,box433)] [] 45570
private theorem checked74 : leaf74.checkCount tally 6 475020 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box434 : List (Fin 30) := [4,8,11,15,17,20,23]
private noncomputable def pos75 := box434 :: pos73
private noncomputable def neg75 := box434 :: neg16
private noncomputable def mask75 : Nat := unionDigits% 30 1 1 mask59 [1,3,6,13,20,25,27] [1,3,8,15,19,23,27] [1,5,12,14,19,21,25] [1,5,10,13,19,21,27] [3,6,8,10,17,23,27] [6,8,10,13,15,18,21] [1,2,8,14,23,25,27] [4,8,11,15,17,20,23]
private theorem cached75 : fullMask 1 box434 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box434 ||| a) eq73).trans cached75
private noncomputable def box435 : List (Fin 30) := [1,5,8,14,18,27,29]
private noncomputable def box436 : List (Fin 30) := [1,5,8,11,23,26,29]
private noncomputable def box437 : List (Fin 30) := [3,6,9,16,19,23,27]
private noncomputable def box438 : List (Fin 30) := [1,8,10,13,17,24,29]
private noncomputable def box439 : List (Fin 30) := [5,8,10,13,18,24,25]
private noncomputable def box440 : List (Fin 30) := [3,6,9,13,21,25,27]
private noncomputable def box441 : List (Fin 30) := [1,6,10,13,18,25,29]
private noncomputable def box442 : List (Fin 30) := [1,5,12,17,22,24,27]
private noncomputable def box443 : List (Fin 30) := [3,7,10,13,20,24,26]
private noncomputable def box444 : List (Fin 30) := [2,9,12,16,18,22,25]
private noncomputable def box445 : List (Fin 30) := [3,6,10,14,19,24,27]
private noncomputable def box446 : List (Fin 30) := [2,6,10,16,19,24,27]
private noncomputable def box447 : List (Fin 30) := [2,5,10,14,18,24,28]
private noncomputable def box448 : List (Fin 30) := [3,8,10,13,17,25,27]
private noncomputable def box449 : List (Fin 30) := [3,4,10,12,18,24,29]
private noncomputable def box450 : List (Fin 30) := [1,5,10,12,22,24,29]
private noncomputable def box451 : List (Fin 30) := [3,5,9,13,19,24,28]
private noncomputable def box452 : List (Fin 30) := [3,5,9,17,19,24,27]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(60,box435),(60,box436),(1260,box46),(360,box10),(150,box437),(30,box438),(1680,box434),(180,box439),(1200,box9),(900,box440),(450,box441),(180,box442),(420,box443),(420,box61),(480,box444),(330,box445),(270,box446),(90,box447),(90,box448),(60,box449),(180,box450),(30,box451),(120,box452)] [] 2100
private theorem checked76 : leaf76.checkCount tally 6 475020 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box453 : List (Fin 30) := [1,9,13,16,21,23,24]
private noncomputable def box454 : List (Fin 30) := [1,9,13,15,16,25,27]
private noncomputable def box455 : List (Fin 30) := [1,9,12,17,18,22,26]
private noncomputable def box456 : List (Fin 30) := [1,8,11,15,19,24,27]
private noncomputable def box457 : List (Fin 30) := [2,10,12,15,17,23,25]
private noncomputable def box458 : List (Fin 30) := [3,4,7,11,18,25,29]
private noncomputable def box459 : List (Fin 30) := [5,6,8,12,15,20,29]
private noncomputable def box460 : List (Fin 30) := [5,9,10,14,19,20,25]
private noncomputable def box461 : List (Fin 30) := [6,8,10,11,18,21,27]
private noncomputable def box462 : List (Fin 30) := [3,6,10,14,19,23,26]
private noncomputable def box463 : List (Fin 30) := [3,4,12,13,20,25,27]
private noncomputable def box464 : List (Fin 30) := [3,5,11,13,21,24,26]
private noncomputable def box465 : List (Fin 30) := [3,9,11,13,18,20,27]
private noncomputable def box466 : List (Fin 30) := [3,6,12,13,18,24,26]
private noncomputable def box467 : List (Fin 30) := [5,8,9,16,17,23,25]
private noncomputable def box468 : List (Fin 30) := [4,7,8,14,17,24,27]
private noncomputable def box469 : List (Fin 30) := [4,8,10,15,21,22,24]
private noncomputable def box470 : List (Fin 30) := [1,4,8,13,20,25,29]
private noncomputable def box471 : List (Fin 30) := [2,4,10,13,17,22,29]
private noncomputable def box472 : List (Fin 30) := [4,8,10,13,20,22,25]
private noncomputable def box473 : List (Fin 30) := [2,6,11,15,17,24,27]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(2430,box453),(30,box454),(3900,box455),(480,box456),(1110,box457),(4140,box458),(570,box459),(14490,box9),(8430,box46),(240,box460),(1050,box461),(9930,box462),(2910,box463),(720,box464),(5280,box465),(120,box466),(2610,box467),(8610,box61),(1920,box468),(4410,box469),(7830,box470),(2130,box471),(4230,box472),(11430,box473)] [] 23100
private theorem checked77 : leaf77.checkCount tally 6 475020 mask75 pos75 neg16 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos75 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq75 checked77
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg16 := SignCertificate.splitExcludes box434 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 29 6 pos71 neg16 := SignCertificate.splitExcludes box412 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 29 6 pos69 neg16 := SignCertificate.splitExcludes box395 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 29 6 pos67 neg16 := SignCertificate.splitExcludes box387 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg16 := SignCertificate.splitExcludes box369 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg16 := SignCertificate.splitExcludes box352 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg16 := SignCertificate.splitExcludes box341 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg16 := SignCertificate.splitExcludes box323 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg16 := SignCertificate.splitExcludes box314 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg16 := SignCertificate.splitExcludes box306 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg16 := SignCertificate.splitExcludes box288 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg16 := SignCertificate.splitExcludes box282 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg16 := SignCertificate.splitExcludes box277 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos21 neg16 := SignCertificate.splitExcludes box263 (by decide) ok51 ok50
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg16 := SignCertificate.splitExcludes box84 (by decide) ok49 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg16 := SignCertificate.splitExcludes box79 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.splitExcludes box62 (by decide) ok19 ok18
private noncomputable def box474 : List (Fin 30) := [1,4,6,12,16,20,28]
private noncomputable def pos78 := box474 :: pos16
private noncomputable def neg78 := box474 :: neg11
private noncomputable def mask78 := fullMask 1 box474 ||| mask16
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box474 ||| a) eq16
private noncomputable def box475 : List (Fin 30) := [2,8,12,17,21,24,26]
private noncomputable def box476 : List (Fin 30) := [9,10,11,17,19,23,24]
private noncomputable def box477 : List (Fin 30) := [3,8,10,15,19,24,27]
private noncomputable def box478 : List (Fin 30) := [5,9,11,15,18,22,26]
private noncomputable def box479 : List (Fin 30) := [5,10,11,16,19,22,25]
private noncomputable def box480 : List (Fin 30) := [5,10,11,15,19,23,25]
private noncomputable def box481 : List (Fin 30) := [6,10,13,15,18,21,25]
private noncomputable def box482 : List (Fin 30) := [5,9,10,16,18,23,26]
private noncomputable def box483 : List (Fin 30) := [5,8,10,18,21,23,25]
private noncomputable def box484 : List (Fin 30) := [7,9,12,17,18,21,25]
private noncomputable def box485 : List (Fin 30) := [3,8,13,17,21,23,25]
private noncomputable def box486 : List (Fin 30) := [3,9,11,14,21,24,26]
private noncomputable def box487 : List (Fin 30) := [2,9,11,16,21,23,27]
private noncomputable def box488 : List (Fin 30) := [5,8,10,13,18,24,27]
private noncomputable def box489 : List (Fin 30) := [5,9,13,14,19,23,25]
private noncomputable def box490 : List (Fin 30) := [5,10,13,14,18,24,25]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(30,box475),(1020,box46),(1260,box474),(240,box9),(120,box476),(450,box113),(420,box477),(150,box478),(90,box479),(210,box480),(30,box481),(30,box482),(150,box483),(210,box484),(360,box485),(30,box486),(210,box487),(180,box488),(180,box489),(30,box490)] [] 1260
private theorem checked79 : leaf79.checkCount tally 6 475020 mask16 pos16 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos16 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq16 checked79
private noncomputable def box491 : List (Fin 30) := [3,8,10,13,17,20,23]
private noncomputable def pos80 := box491 :: pos78
private noncomputable def neg80 := box491 :: neg11
private noncomputable def mask80 := fullMask 1 box491 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box491 ||| a) eq78
private noncomputable def box492 : List (Fin 30) := [1,6,11,17,24,25,28]
private noncomputable def box493 : List (Fin 30) := [4,6,9,15,20,25,27]
private noncomputable def box494 : List (Fin 30) := [5,8,9,16,17,25,27]
private noncomputable def box495 : List (Fin 30) := [4,6,10,15,19,25,27]
private noncomputable def box496 : List (Fin 30) := [6,9,10,12,18,25,27]
private noncomputable def box497 : List (Fin 30) := [4,6,11,16,18,24,27]
private noncomputable def box498 : List (Fin 30) := [4,6,10,17,18,25,27]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(630,box46),(870,box491),(60,box10),(30,box492),(540,box9),(240,box493),(30,box494),(90,box495),(90,box496),(60,box497),(60,box498)] [] 630
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box499 : List (Fin 30) := [1,6,11,13,18,19,25]
private noncomputable def pos82 := box499 :: pos80
private noncomputable def neg82 := box499 :: neg11
private noncomputable def mask82 := fullMask 1 box499 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box499 ||| a) eq80
private noncomputable def box500 : List (Fin 30) := [4,5,10,14,20,24,28]
private noncomputable def box501 : List (Fin 30) := [5,8,9,15,17,23,28]
private noncomputable def box502 : List (Fin 30) := [2,4,9,17,21,24,29]
private noncomputable def box503 : List (Fin 30) := [3,8,10,15,17,24,28]
private noncomputable def box504 : List (Fin 30) := [4,8,10,15,16,24,28]
private noncomputable def box505 : List (Fin 30) := [4,5,9,12,20,24,29]
private noncomputable def box506 : List (Fin 30) := [4,7,9,12,20,24,28]
private noncomputable def box507 : List (Fin 30) := [3,5,10,16,23,24,27]
private noncomputable def box508 : List (Fin 30) := [3,5,9,16,20,24,28]
private noncomputable def box509 : List (Fin 30) := [3,8,10,15,20,23,27]
private noncomputable def box510 : List (Fin 30) := [4,6,9,15,17,23,29]
private noncomputable def box511 : List (Fin 30) := [3,4,9,15,22,26,28]
private noncomputable def box512 : List (Fin 30) := [4,8,12,15,17,22,27]
private noncomputable def box513 : List (Fin 30) := [4,9,11,14,17,23,27]
private noncomputable def box514 : List (Fin 30) := [4,9,12,16,17,21,27]
private noncomputable def box515 : List (Fin 30) := [4,8,9,16,21,24,26]
private noncomputable def box516 : List (Fin 30) := [4,5,9,17,20,23,28]
private noncomputable def box517 : List (Fin 30) := [4,9,10,16,21,22,26]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(7320,box46),(420,box500),(12510,box499),(1590,box501),(1590,box502),(2310,box503),(360,box504),(870,box505),(660,box506),(3390,box9),(2790,box507),(1350,box508),(3930,box509),(930,box510),(330,box511),(2160,box512),(1170,box513),(660,box514),(360,box515),(300,box516),(900,box517)] [] 10710
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box518 : List (Fin 30) := [1,2,6,12,14,24,29]
private noncomputable def pos84 := box518 :: pos82
private noncomputable def neg84 := box518 :: neg11
private noncomputable def mask84 := fullMask 1 box518 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box518 ||| a) eq82
private noncomputable def box519 : List (Fin 30) := [5,9,10,17,20,23,25]
private noncomputable def box520 : List (Fin 30) := [4,8,10,17,21,22,26]
private noncomputable def box521 : List (Fin 30) := [4,8,10,15,19,22,27]
private noncomputable def box522 : List (Fin 30) := [3,7,11,17,19,22,27]
private noncomputable def box523 : List (Fin 30) := [4,8,13,15,18,22,26]
private noncomputable def box524 : List (Fin 30) := [3,8,10,13,20,25,27]
private noncomputable def box525 : List (Fin 30) := [3,7,9,17,22,25,26]
private noncomputable def box526 : List (Fin 30) := [3,8,9,16,21,23,27]
private noncomputable def box527 : List (Fin 30) := [4,8,10,16,20,23,26]
private noncomputable def box528 : List (Fin 30) := [4,8,11,17,20,23,25]
private noncomputable def box529 : List (Fin 30) := [7,9,11,15,18,23,25]
private noncomputable def box530 : List (Fin 30) := [3,9,10,14,18,25,27]
private noncomputable def box531 : List (Fin 30) := [3,9,10,18,20,23,26]
private noncomputable def box532 : List (Fin 30) := [4,7,9,15,18,25,27]
private noncomputable def box533 : List (Fin 30) := [6,7,10,15,18,22,27]
private noncomputable def box534 : List (Fin 30) := [5,7,10,17,20,22,26]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(420,box518),(60,box519),(120,box10),(300,box9),(30,box520),(60,box521),(120,box522),(60,box523),(60,box524),(60,box525),(90,box526),(30,box527),(90,box528),(90,box529),(30,box530),(60,box531),(30,box532),(30,box533),(60,box534)] [] 420
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box535 : List (Fin 30) := [3,6,9,11,13,20,27]
private noncomputable def pos86 := box535 :: pos84
private noncomputable def neg86 := box535 :: neg11
private noncomputable def mask86 := fullMask 1 box535 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box535 ||| a) eq84
private noncomputable def box536 : List (Fin 30) := [4,10,15,16,17,24,25]
private noncomputable def box537 : List (Fin 30) := [4,8,13,17,18,23,25]
private noncomputable def box538 : List (Fin 30) := [4,8,10,18,21,24,25]
private noncomputable def box539 : List (Fin 30) := [8,9,13,15,18,23,24]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(210,box46),(210,box535),(60,box536),(60,box537),(210,box9),(90,box538),(60,box539)] [] 210
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box540 : List (Fin 30) := [3,6,9,13,17,22,24]
private noncomputable def pos88 := box540 :: pos86
private noncomputable def neg88 := box540 :: neg11
private noncomputable def mask88 := fullMask 1 box540 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box540 ||| a) eq86
private noncomputable def box541 : List (Fin 30) := [2,5,9,11,21,27,29]
private noncomputable def box542 : List (Fin 30) := [2,8,10,16,20,24,27]
private noncomputable def box543 : List (Fin 30) := [1,11,12,15,20,26,27]
private noncomputable def box544 : List (Fin 30) := [7,8,11,15,18,20,27]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(120,box46),(330,box540),(180,box9),(90,box10),(30,box541),(60,box542),(30,box543),(60,box544)] [] 210
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box545 : List (Fin 30) := [1,2,6,10,14,26,29]
private noncomputable def pos90 := box545 :: pos88
private noncomputable def neg90 := box545 :: neg11
private noncomputable def mask90 := fullMask 1 box545 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box545 ||| a) eq88
private noncomputable def box546 : List (Fin 30) := [3,7,11,18,22,24,25]
private noncomputable def box547 : List (Fin 30) := [4,8,9,15,18,24,27]
private noncomputable def box548 : List (Fin 30) := [3,9,13,17,18,24,25]
private noncomputable def box549 : List (Fin 30) := [4,7,9,16,21,22,27]
private noncomputable def box550 : List (Fin 30) := [4,7,9,14,21,23,27]
private noncomputable def box551 : List (Fin 30) := [4,9,11,16,20,22,25]
private noncomputable def box552 : List (Fin 30) := [3,7,11,15,19,23,27]
private noncomputable def box553 : List (Fin 30) := [6,8,11,15,18,23,25]
private noncomputable def box554 : List (Fin 30) := [3,8,11,15,19,22,27]
private noncomputable def box555 : List (Fin 30) := [4,7,12,13,19,23,27]
private noncomputable def box556 : List (Fin 30) := [4,8,13,17,20,23,24]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(210,box545),(210,box9),(30,box546),(30,box547),(90,box548),(30,box549),(30,box550),(30,box551),(30,box552),(60,box553),(60,box554),(30,box555),(60,box556)] [] 210
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box557 : List (Fin 30) := [1,5,10,12,15,18,28]
private noncomputable def pos92 := box557 :: pos90
private noncomputable def neg92 := box557 :: neg11
private noncomputable def mask92 : Nat := unionDigits% 30 1 1 mask16 [1,4,6,12,16,20,28] [3,8,10,13,17,20,23] [1,6,11,13,18,19,25] [1,2,6,12,14,24,29] [3,6,9,11,13,20,27] [3,6,9,13,17,22,24] [1,2,6,10,14,26,29] [1,5,10,12,15,18,28]
private theorem cached92 : fullMask 1 box557 ||| mask90 = mask92 := by decide +kernel
private theorem eq92 : fullUnion 1 pos92 = mask92 := (congrArg (fun a => fullMask 1 box557 ||| a) eq90).trans cached92
private noncomputable def box558 : List (Fin 30) := [2,6,12,16,19,24,27]
private noncomputable def box559 : List (Fin 30) := [4,9,11,18,21,23,24]
private noncomputable def box560 : List (Fin 30) := [3,8,12,18,21,22,25]
private noncomputable def box561 : List (Fin 30) := [4,6,9,16,21,25,26]
private noncomputable def box562 : List (Fin 30) := [4,8,11,16,20,23,25]
private noncomputable def box563 : List (Fin 30) := [4,9,13,16,19,21,25]
private noncomputable def box564 : List (Fin 30) := [3,9,12,14,20,21,27]
private noncomputable def box565 : List (Fin 30) := [3,8,11,13,19,24,27]
private noncomputable def box566 : List (Fin 30) := [6,8,11,13,21,24,25]
private noncomputable def box567 : List (Fin 30) := [4,7,9,14,19,24,27]
private noncomputable def box568 : List (Fin 30) := [4,9,12,17,21,22,24]
private noncomputable def box569 : List (Fin 30) := [4,6,12,17,21,23,25]
private noncomputable def box570 : List (Fin 30) := [6,8,13,16,20,21,24]
private noncomputable def box571 : List (Fin 30) := [3,6,11,16,19,23,27]
private noncomputable def box572 : List (Fin 30) := [3,7,9,15,20,24,27]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(120,box558),(2610,box46),(240,box559),(120,box9),(2730,box557),(150,box560),(120,box561),(990,box562),(720,box563),(90,box564),(240,box565),(150,box566),(30,box567),(30,box568),(600,box569),(510,box570),(1110,box571),(1140,box572)] [] 2730
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box573 : List (Fin 30) := [1,2,6,15,22,23,26]
private noncomputable def pos94 := box573 :: pos92
private noncomputable def neg94 := box573 :: neg11
private noncomputable def mask94 := fullMask 1 box573 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box573 ||| a) eq92
private noncomputable def box574 : List (Fin 30) := [8,9,11,14,17,24,25]
private noncomputable def box575 : List (Fin 30) := [8,10,13,14,18,20,25]
private noncomputable def box576 : List (Fin 30) := [8,10,12,14,19,20,25]
private noncomputable def box577 : List (Fin 30) := [3,5,10,13,18,24,29]
private noncomputable def box578 : List (Fin 30) := [4,8,10,17,20,24,25]
private noncomputable def box579 : List (Fin 30) := [4,7,10,13,18,25,27]
private noncomputable def box580 : List (Fin 30) := [4,8,9,13,20,24,27]
private noncomputable def box581 : List (Fin 30) := [3,6,8,11,20,25,29]
private noncomputable def box582 : List (Fin 30) := [7,9,11,14,17,20,27]
private noncomputable def box583 : List (Fin 30) := [3,9,10,11,17,25,29]
private noncomputable def box584 : List (Fin 30) := [4,7,11,14,17,20,29]
private noncomputable def box585 : List (Fin 30) := [3,6,9,13,18,24,29]
private noncomputable def box586 : List (Fin 30) := [3,5,9,14,18,24,29]
private noncomputable def box587 : List (Fin 30) := [3,8,11,14,17,21,29]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(60,box574),(90,box575),(120,box576),(90,box577),(930,box9),(150,box578),(390,box579),(150,box580),(1170,box573),(30,box581),(270,box582),(120,box10),(210,box583),(240,box584),(330,box585),(30,box586),(120,box587)] [] 1050
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box588 : List (Fin 30) := [5,8,9,12,16,19,23]
private noncomputable def pos96 := box588 :: pos94
private noncomputable def neg96 := box588 :: neg11
private noncomputable def mask96 := fullMask 1 box588 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box588 ||| a) eq94
private noncomputable def box589 : List (Fin 30) := [2,4,10,17,20,25,28]
private noncomputable def box590 : List (Fin 30) := [1,3,11,19,22,25,29]
private noncomputable def box591 : List (Fin 30) := [3,9,13,17,20,21,25]
private noncomputable def box592 : List (Fin 30) := [3,7,13,15,21,24,25]
private noncomputable def box593 : List (Fin 30) := [1,6,13,18,21,24,27]
private noncomputable def box594 : List (Fin 30) := [3,6,15,16,21,24,25]
private noncomputable def box595 : List (Fin 30) := [3,6,13,17,21,24,25]
private noncomputable def box596 : List (Fin 30) := [3,6,10,15,21,23,27]
private noncomputable def box597 : List (Fin 30) := [3,4,11,18,20,25,27]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(180,box46),(270,box588),(30,box589),(150,box10),(30,box590),(30,box591),(30,box9),(30,box592),(30,box593),(30,box594),(30,box595),(30,box596),(30,box597)] [] 210
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box598 : List (Fin 30) := [2,6,8,9,13,17,29]
private noncomputable def pos98 := box598 :: pos96
private noncomputable def neg98 := box598 :: neg11
private noncomputable def mask98 := fullMask 1 box598 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box598 ||| a) eq96
private noncomputable def box599 : List (Fin 30) := [1,5,15,18,20,25,27]
private noncomputable def box600 : List (Fin 30) := [3,7,8,17,20,24,27]
private noncomputable def box601 : List (Fin 30) := [3,4,11,17,21,24,27]
private noncomputable def box602 : List (Fin 30) := [1,10,12,19,22,23,26]
private noncomputable def box603 : List (Fin 30) := [1,10,11,18,21,23,27]
private noncomputable def box604 : List (Fin 30) := [1,7,15,16,22,23,27]
private noncomputable def box605 : List (Fin 30) := [3,9,10,18,22,23,25]
private noncomputable def box606 : List (Fin 30) := [1,9,14,20,22,24,25]
private noncomputable def box607 : List (Fin 30) := [1,10,15,18,21,24,25]
private noncomputable def box608 : List (Fin 30) := [3,10,12,15,20,22,25]
private noncomputable def box609 : List (Fin 30) := [3,7,10,14,21,25,26]
private noncomputable def box610 : List (Fin 30) := [4,7,10,15,19,23,26]
private noncomputable def box611 : List (Fin 30) := [3,7,11,14,20,24,26]
private noncomputable def box612 : List (Fin 30) := [4,7,11,15,20,24,25]
private noncomputable def box613 : List (Fin 30) := [4,7,11,16,20,23,25]
private noncomputable def box614 : List (Fin 30) := [3,7,12,14,20,23,26]
private noncomputable def box615 : List (Fin 30) := [1,5,13,19,22,24,27]
private noncomputable def box616 : List (Fin 30) := [3,6,13,18,20,23,25]
private noncomputable def box617 : List (Fin 30) := [1,8,12,15,22,24,27]
private noncomputable def box618 : List (Fin 30) := [1,5,11,19,23,25,27]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(30,box599),(240,box46),(1650,box598),(840,box10),(1050,box9),(90,box600),(270,box601),(90,box602),(150,box603),(390,box604),(210,box605),(30,box606),(300,box607),(390,box608),(120,box609),(330,box610),(300,box400),(60,box611),(300,box612),(150,box613),(210,box614),(390,box615),(240,box616),(150,box617),(120,box618)] [] 1890
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box619 : List (Fin 30) := [1,2,8,11,20,22,29]
private noncomputable def pos100 := box619 :: pos98
private noncomputable def neg100 := box619 :: neg11
private noncomputable def mask100 := fullMask 1 box619 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box619 ||| a) eq98
private noncomputable def box620 : List (Fin 30) := [3,6,9,17,18,25,27]
private noncomputable def box621 : List (Fin 30) := [3,7,9,13,22,24,27]
private noncomputable def box622 : List (Fin 30) := [4,7,10,14,17,24,27]
private noncomputable def box623 : List (Fin 30) := [3,6,13,17,18,23,26]
private noncomputable def box624 : List (Fin 30) := [3,8,10,15,19,24,26]
private noncomputable def box625 : List (Fin 30) := [6,9,10,14,19,23,25]
private noncomputable def box626 : List (Fin 30) := [6,10,13,15,16,22,25]
private noncomputable def box627 : List (Fin 30) := [5,7,9,15,18,25,26]
private noncomputable def box628 : List (Fin 30) := [3,7,9,15,18,25,27]
private noncomputable def box629 : List (Fin 30) := [5,9,13,15,18,22,24]
private noncomputable def box630 : List (Fin 30) := [4,9,13,15,18,21,25]
private noncomputable def box631 : List (Fin 30) := [3,6,9,15,19,25,27]
private noncomputable def box632 : List (Fin 30) := [2,6,10,13,24,25,27]
private noncomputable def box633 : List (Fin 30) := [3,5,9,14,21,25,27]
private noncomputable def box634 : List (Fin 30) := [3,6,9,14,21,24,27]
private noncomputable def box635 : List (Fin 30) := [4,7,12,15,17,23,26]
private noncomputable def box636 : List (Fin 30) := [3,7,13,16,17,24,26]
private noncomputable def box637 : List (Fin 30) := [4,6,10,17,22,24,25]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(120,box620),(2910,box9),(3990,box619),(210,box621),(1590,box622),(1020,box623),(360,box624),(480,box625),(870,box626),(540,box627),(660,box628),(330,box629),(240,box630),(1080,box10),(210,box631),(360,box632),(210,box633),(630,box634),(30,box610),(750,box635),(210,box636),(300,box637)] [] 3990
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box638 : List (Fin 30) := [1,4,6,12,15,25,28]
private noncomputable def pos102 := box638 :: pos100
private noncomputable def neg102 := box638 :: neg11
private noncomputable def mask102 := fullMask 1 box638 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box638 ||| a) eq100
private noncomputable def box639 : List (Fin 30) := [8,10,11,14,17,19,27]
private noncomputable def box640 : List (Fin 30) := [8,10,11,14,17,20,26]
private noncomputable def box641 : List (Fin 30) := [5,9,12,15,18,23,24]
private noncomputable def box642 : List (Fin 30) := [3,9,13,16,20,22,24]
private noncomputable def box643 : List (Fin 30) := [3,10,12,17,19,23,24]
private noncomputable def box644 : List (Fin 30) := [3,8,13,16,18,20,27]
private noncomputable def box645 : List (Fin 30) := [3,8,10,13,20,23,27]
private noncomputable def box646 : List (Fin 30) := [3,8,9,18,19,22,27]
private noncomputable def box647 : List (Fin 30) := [8,9,11,17,18,21,24]
private noncomputable def box648 : List (Fin 30) := [2,9,11,15,20,23,26]
private noncomputable def box649 : List (Fin 30) := [2,5,11,16,20,24,27]
private noncomputable def box650 : List (Fin 30) := [2,7,10,16,20,23,27]
private noncomputable def box651 : List (Fin 30) := [3,5,11,15,20,23,27]
private noncomputable def box652 : List (Fin 30) := [3,7,11,14,19,24,26]
private noncomputable def box653 : List (Fin 30) := [3,5,10,17,20,23,27]
private noncomputable def box654 : List (Fin 30) := [5,9,10,16,18,21,26]
private noncomputable def box655 : List (Fin 30) := [3,10,11,14,19,22,26]
private noncomputable def box656 : List (Fin 30) := [5,10,13,14,18,23,24]
private noncomputable def box657 : List (Fin 30) := [5,8,11,14,18,21,26]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(1920,box46),(30,box639),(240,box640),(540,box641),(3570,box638),(360,box642),(180,box643),(120,box644),(510,box645),(780,box646),(1650,box647),(1650,box9),(210,box648),(210,box649),(1230,box650),(60,box651),(420,box652),(630,box653),(30,box654),(510,box655),(210,box656),(240,box657)] [] 3570
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box658 : List (Fin 30) := [1,3,4,8,23,25,29]
private noncomputable def pos104 := box658 :: pos102
private noncomputable def neg104 := box658 :: neg11
private noncomputable def mask104 := fullMask 1 box658 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box658 ||| a) eq102
private noncomputable def box659 : List (Fin 30) := [7,9,12,16,18,20,24]
private noncomputable def box660 : List (Fin 30) := [6,10,13,15,17,21,24]
private noncomputable def box661 : List (Fin 30) := [2,7,11,15,18,24,27]
private noncomputable def box662 : List (Fin 30) := [2,9,12,14,17,24,27]
private noncomputable def box663 : List (Fin 30) := [2,10,14,15,19,20,27]
private noncomputable def box664 : List (Fin 30) := [2,9,11,13,19,24,27]
private noncomputable def box665 : List (Fin 30) := [5,6,11,14,20,22,26]
private noncomputable def box666 : List (Fin 30) := [6,8,11,14,17,21,26]
private noncomputable def box667 : List (Fin 30) := [6,9,10,14,18,21,26]
private noncomputable def box668 : List (Fin 30) := [2,7,10,17,20,24,26]
private noncomputable def box669 : List (Fin 30) := [7,10,12,14,17,19,26]
private noncomputable def box670 : List (Fin 30) := [2,10,13,17,18,20,27]
private noncomputable def box671 : List (Fin 30) := [9,10,12,13,17,20,26]
private noncomputable def box672 : List (Fin 30) := [7,9,11,13,17,20,27]
private noncomputable def box673 : List (Fin 30) := [2,9,13,14,18,24,26]
private noncomputable def box674 : List (Fin 30) := [2,7,14,15,20,22,26]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(90,box659),(4620,box658),(1230,box660),(4620,box9),(2340,box661),(390,box662),(450,box663),(30,box664),(600,box665),(510,box666),(1680,box667),(300,box668),(150,box669),(270,box670),(540,box671),(1140,box672),(240,box673),(600,box674)] [] 4620
private theorem checked105 : leaf105.checkCount tally 6 475020 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box675 : List (Fin 30) := [4,9,10,12,15,20,25]
private noncomputable def pos106 := box675 :: pos104
private noncomputable def neg106 := box675 :: neg11
private noncomputable def mask106 := fullMask 1 box675 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box675 ||| a) eq104
private noncomputable def box676 : List (Fin 30) := [3,6,8,17,19,24,27]
private noncomputable def box677 : List (Fin 30) := [1,6,11,18,21,24,27]
private noncomputable def box678 : List (Fin 30) := [4,8,12,17,18,23,24]
private noncomputable def box679 : List (Fin 30) := [2,8,11,16,18,22,27]
private noncomputable def box680 : List (Fin 30) := [3,7,8,16,18,23,28]
private noncomputable def box681 : List (Fin 30) := [1,6,13,17,21,23,27]
private noncomputable def box682 : List (Fin 30) := [3,5,11,15,18,24,27]
private noncomputable def box683 : List (Fin 30) := [3,6,10,14,18,23,28]
private noncomputable def box684 : List (Fin 30) := [5,8,11,15,19,23,24]
private noncomputable def box685 : List (Fin 30) := [3,6,11,13,17,24,28]
private noncomputable def box686 : List (Fin 30) := [3,7,11,15,18,23,26]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(960,box46),(1050,box675),(270,box676),(90,box366),(300,box677),(60,box678),(60,box679),(270,box680),(210,box681),(630,box9),(210,box682),(90,box683),(150,box684),(60,box685),(30,box231),(60,box686)] [] 1050
private theorem checked107 : leaf107.checkCount tally 6 475020 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box687 : List (Fin 30) := [1,7,9,16,20,22,25]
private noncomputable def pos108 := box687 :: pos106
private noncomputable def neg108 := box687 :: neg11
private noncomputable def mask108 : Nat := unionDigits% 30 1 1 mask92 [1,2,6,15,22,23,26] [5,8,9,12,16,19,23] [2,6,8,9,13,17,29] [1,2,8,11,20,22,29] [1,4,6,12,15,25,28] [1,3,4,8,23,25,29] [4,9,10,12,15,20,25] [1,7,9,16,20,22,25]
private theorem cached108 : fullMask 1 box687 ||| mask106 = mask108 := by decide +kernel
private theorem eq108 : fullUnion 1 pos108 = mask108 := (congrArg (fun a => fullMask 1 box687 ||| a) eq106).trans cached108
private noncomputable def box688 : List (Fin 30) := [3,6,12,14,18,24,26]
private noncomputable def box689 : List (Fin 30) := [4,6,10,13,17,21,29]
private noncomputable def box690 : List (Fin 30) := [3,5,8,12,17,26,29]
private noncomputable def box691 : List (Fin 30) := [3,6,10,13,19,24,27]
private noncomputable def box692 : List (Fin 30) := [2,6,11,15,18,24,27]
private noncomputable def box693 : List (Fin 30) := [3,6,8,15,19,24,27]
private noncomputable def box694 : List (Fin 30) := [4,5,10,13,21,23,27]
private noncomputable def box695 : List (Fin 30) := [2,6,12,13,21,23,27]
private noncomputable def box696 : List (Fin 30) := [2,8,12,13,17,23,28]
private noncomputable def box697 : List (Fin 30) := [2,8,11,14,18,23,27]
private noncomputable def box698 : List (Fin 30) := [2,5,10,15,19,23,28]
private noncomputable def box699 : List (Fin 30) := [2,5,10,12,19,24,29]
private noncomputable def box700 : List (Fin 30) := [4,7,10,12,15,23,29]
private noncomputable def box701 : List (Fin 30) := [3,5,10,14,18,21,29]
private noncomputable def box702 : List (Fin 30) := [5,8,12,15,19,21,24]
private noncomputable def box703 : List (Fin 30) := [5,8,12,13,15,23,27]
private noncomputable def box704 : List (Fin 30) := [2,8,13,15,17,24,26]
private noncomputable def box705 : List (Fin 30) := [3,8,11,12,17,23,28]
private noncomputable def box706 : List (Fin 30) := [3,4,11,15,17,23,29]
private noncomputable def leaf109 : SignCertificate.Tree 30 := .leaf [(1200,box46),(1740,box9),(6090,box687),(120,box688),(3150,box10),(1050,box689),(630,box690),(1920,box691),(1200,box692),(780,box693),(390,box694),(1020,box695),(300,box696),(360,box697),(570,box698),(450,box699),(450,box700),(1260,box701),(630,box702),(420,box703),(990,box704),(330,box705),(1050,box706)] [] 6090
private theorem checked109 : leaf109.checkCount tally 6 475020 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 29 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box707 : List (Fin 30) := [1,10,13,15,17,21,25]
private noncomputable def pos110 := box707 :: pos108
private noncomputable def neg110 := box707 :: neg11
private noncomputable def mask110 := fullMask 1 box707 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box707 ||| a) eq108
private noncomputable def box708 : List (Fin 30) := [1,5,11,15,18,24,29]
private noncomputable def box709 : List (Fin 30) := [1,5,12,15,17,24,29]
private noncomputable def box710 : List (Fin 30) := [4,5,8,13,18,24,28]
private noncomputable def box711 : List (Fin 30) := [4,7,8,11,18,24,28]
private noncomputable def box712 : List (Fin 30) := [4,6,8,13,18,25,27]
private noncomputable def box713 : List (Fin 30) := [3,4,12,16,18,20,29]
private noncomputable def box714 : List (Fin 30) := [3,6,11,16,20,23,25]
private noncomputable def box715 : List (Fin 30) := [3,5,9,17,20,22,27]
private noncomputable def box716 : List (Fin 30) := [3,6,9,16,19,24,26]
private noncomputable def box717 : List (Fin 30) := [3,6,8,16,19,23,27]
private noncomputable def box718 : List (Fin 30) := [3,8,9,12,19,24,27]
private noncomputable def box719 : List (Fin 30) := [2,8,9,15,19,23,27]
private noncomputable def box720 : List (Fin 30) := [3,5,9,16,18,24,27]
private noncomputable def box721 : List (Fin 30) := [2,6,12,13,20,23,27]
private noncomputable def box722 : List (Fin 30) := [2,6,12,17,18,20,28]
private noncomputable def box723 : List (Fin 30) := [4,9,11,14,18,20,26]
private noncomputable def box724 : List (Fin 30) := [4,6,9,12,18,23,28]
private noncomputable def box725 : List (Fin 30) := [3,5,9,11,19,23,29]
private noncomputable def box726 : List (Fin 30) := [4,6,10,11,20,24,27]
private noncomputable def box727 : List (Fin 30) := [4,5,10,16,19,23,26]
private noncomputable def box728 : List (Fin 30) := [2,5,10,14,20,24,27]
private noncomputable def box729 : List (Fin 30) := [3,5,7,11,20,24,29]
private noncomputable def box730 : List (Fin 30) := [2,5,8,10,20,26,29]
private noncomputable def leaf111 : SignCertificate.Tree 30 := .leaf [(5070,box708),(3660,box709),(43230,box46),(5490,box710),(16680,box711),(360,box712),(23220,box9),(1470,box713),(49980,box707),(12240,box714),(8730,box715),(2460,box716),(17760,box717),(10290,box718),(6660,box719),(1590,box720),(6750,box721),(210,box722),(14730,box723),(16980,box724),(1140,box725),(5820,box726),(1050,box727),(4620,box728),(6900,box729),(1110,box730)] [] 62580
private theorem checked111 : leaf111.checkCount tally 6 475020 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 29 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box731 : List (Fin 30) := [1,9,14,16,17,23,27]
private noncomputable def box732 : List (Fin 30) := [1,8,10,13,18,22,29]
private noncomputable def box733 : List (Fin 30) := [3,6,7,15,19,25,26]
private noncomputable def box734 : List (Fin 30) := [5,7,12,15,17,20,25]
private noncomputable def box735 : List (Fin 30) := [4,7,12,15,17,21,25]
private noncomputable def box736 : List (Fin 30) := [2,3,8,13,20,26,28]
private noncomputable def box737 : List (Fin 30) := [2,3,8,14,22,24,28]
private noncomputable def box738 : List (Fin 30) := [3,6,10,13,16,24,27]
private noncomputable def box739 : List (Fin 30) := [2,4,11,14,18,24,27]
private noncomputable def box740 : List (Fin 30) := [2,4,9,13,21,24,27]
private noncomputable def box741 : List (Fin 30) := [3,6,9,11,19,24,27]
private noncomputable def box742 : List (Fin 30) := [2,7,10,16,21,23,25]
private noncomputable def box743 : List (Fin 30) := [2,6,9,15,20,23,26]
private noncomputable def box744 : List (Fin 30) := [2,6,11,15,21,23,25]
private noncomputable def box745 : List (Fin 30) := [4,5,8,14,17,24,27]
private noncomputable def box746 : List (Fin 30) := [3,4,8,15,20,23,27]
private noncomputable def box747 : List (Fin 30) := [1,4,8,16,23,24,28]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(360,box731),(2370,box732),(150,box733),(1380,box734),(270,box735),(330,box736),(30,box737),(300,box738),(600,box739),(150,box740),(810,box741),(990,box10),(570,box742),(1110,box743),(780,box744),(780,box46),(1380,box9),(390,box745),(330,box746),(420,box747)] [] 3150
private theorem checked112 : leaf112.checkCount tally 6 475020 mask110 pos110 neg11 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos110 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq110 checked112
private theorem ok110 : SignCertificate.Excludes 29 6 pos108 neg11 := SignCertificate.splitExcludes box707 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 29 6 pos106 neg11 := SignCertificate.splitExcludes box687 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 neg11 := SignCertificate.splitExcludes box675 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 neg11 := SignCertificate.splitExcludes box658 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 neg11 := SignCertificate.splitExcludes box638 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 neg11 := SignCertificate.splitExcludes box619 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg11 := SignCertificate.splitExcludes box598 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg11 := SignCertificate.splitExcludes box588 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg11 := SignCertificate.splitExcludes box573 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg11 := SignCertificate.splitExcludes box557 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg11 := SignCertificate.splitExcludes box545 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg11 := SignCertificate.splitExcludes box540 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg11 := SignCertificate.splitExcludes box535 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg11 := SignCertificate.splitExcludes box518 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg11 := SignCertificate.splitExcludes box499 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg11 := SignCertificate.splitExcludes box491 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos16 neg11 := SignCertificate.splitExcludes box474 (by decide) ok80 ok79
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg11 := SignCertificate.splitExcludes box61 (by decide) ok78 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg11 := SignCertificate.splitExcludes box56 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.splitExcludes box47 (by decide) ok14 ok13
private noncomputable def box748 : List (Fin 30) := [1,5,7,9,12,17,29]
private noncomputable def pos113 := box748 :: pos11
private noncomputable def neg113 := box748 :: neg0
private noncomputable def mask113 := fullMask 1 box748 ||| mask11
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box748 ||| a) eq11
private noncomputable def box749 : List (Fin 30) := [3,6,12,15,19,24,27]
private noncomputable def box750 : List (Fin 30) := [3,6,11,18,22,24,26]
private noncomputable def box751 : List (Fin 30) := [4,6,14,19,21,23,25]
private noncomputable def box752 : List (Fin 30) := [2,8,12,16,20,23,27]
private noncomputable def box753 : List (Fin 30) := [3,10,14,16,21,22,25]
private noncomputable def box754 : List (Fin 30) := [3,10,13,15,22,23,25]
private noncomputable def box755 : List (Fin 30) := [3,8,13,16,21,24,25]
private noncomputable def box756 : List (Fin 30) := [4,8,10,18,22,24,25]
private noncomputable def box757 : List (Fin 30) := [4,8,15,18,20,23,24]
private noncomputable def box758 : List (Fin 30) := [3,8,10,18,20,22,27]
private noncomputable def box759 : List (Fin 30) := [2,6,10,18,23,25,27]
private noncomputable def box760 : List (Fin 30) := [2,6,14,17,20,24,27]
private noncomputable def box761 : List (Fin 30) := [2,6,15,20,22,24,26]
private noncomputable def box762 : List (Fin 30) := [2,10,16,19,21,23,25]
private noncomputable def box763 : List (Fin 30) := [2,9,15,20,21,24,25]
private noncomputable def box764 : List (Fin 30) := [4,10,11,17,20,22,25]
private noncomputable def box765 : List (Fin 30) := [4,6,11,16,20,22,27]
private noncomputable def box766 : List (Fin 30) := [2,8,11,15,22,24,27]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(3300,box10),(4620,box748),(690,box749),(210,box750),(720,box751),(870,box752),(330,box753),(810,box754),(930,box755),(1320,box9),(120,box756),(210,box757),(930,box758),(720,box509),(210,box759),(270,box760),(1110,box761),(1080,box762),(240,box763),(180,box764),(90,box765),(840,box766)] [] 4620
private theorem checked114 : leaf114.checkCount tally 6 475020 mask11 pos11 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos11 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq11 checked114
private theorem ok113 : SignCertificate.Excludes 29 6 pos11 neg0 := SignCertificate.splitExcludes box748 (by decide) region9 ok114
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box46 (by decide) ok113 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box42 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box32 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box26 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box20 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box11 (by decide) ok3 ok2
private noncomputable def box767 : List (Fin 30) := [1,3,7,9,13,22,29]
private noncomputable def pos116 := box767 :: pos0
private noncomputable def neg116 := box767 :: seedNeg
private noncomputable def mask116 := fullMask 1 box767 ||| mask0
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box767 ||| a) eq0
private noncomputable def box768 : List (Fin 30) := [4,6,10,17,23,24,26]
private noncomputable def box769 : List (Fin 30) := [4,6,11,17,20,24,26]
private noncomputable def box770 : List (Fin 30) := [2,8,14,18,20,25,26]
private noncomputable def box771 : List (Fin 30) := [2,8,15,17,20,25,26]
private noncomputable def box772 : List (Fin 30) := [2,6,14,15,23,25,27]
private noncomputable def box773 : List (Fin 30) := [2,8,13,15,20,24,27]
private noncomputable def box774 : List (Fin 30) := [4,8,11,15,18,24,26]
private noncomputable def box775 : List (Fin 30) := [4,8,10,15,18,23,27]
private noncomputable def box776 : List (Fin 30) := [4,9,14,16,18,24,25]
private noncomputable def box777 : List (Fin 30) := [6,9,10,14,17,23,27]
private noncomputable def box778 : List (Fin 30) := [6,10,12,14,18,24,25]
private noncomputable def box779 : List (Fin 30) := [6,9,10,16,20,24,25]
private noncomputable def box780 : List (Fin 30) := [4,9,11,17,20,23,25]
private noncomputable def box781 : List (Fin 30) := [2,10,13,15,20,23,27]
private noncomputable def box782 : List (Fin 30) := [2,6,11,17,23,25,27]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(630,box767),(630,box9),(30,box768),(180,box769),(150,box770),(60,box771),(30,box772),(60,box773),(210,box774),(150,box775),(30,box776),(60,box777),(90,box778),(30,box779),(30,box780),(120,box781),(210,box782)] [] 630
private theorem checked117 : leaf117.checkCount tally 6 475020 mask0 pos0 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos0 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq0 checked117
private noncomputable def box783 : List (Fin 30) := [1,3,6,9,20,24,27]
private noncomputable def pos118 := box783 :: pos116
private noncomputable def neg118 := box783 :: seedNeg
private noncomputable def mask118 := fullMask 1 box783 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box783 ||| a) eq116
private noncomputable def box784 : List (Fin 30) := [4,8,13,14,18,23,26]
private noncomputable def box785 : List (Fin 30) := [2,11,14,15,17,24,28]
private noncomputable def box786 : List (Fin 30) := [2,7,13,15,17,24,29]
private noncomputable def box787 : List (Fin 30) := [9,10,11,15,18,22,25]
private noncomputable def box788 : List (Fin 30) := [6,9,14,15,17,23,25]
private noncomputable def box789 : List (Fin 30) := [2,7,13,16,18,22,29]
private noncomputable def box790 : List (Fin 30) := [6,9,11,14,17,23,26]
private noncomputable def box791 : List (Fin 30) := [2,8,12,14,18,23,29]
private noncomputable def box792 : List (Fin 30) := [8,10,11,14,17,22,26]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(300,box783),(210,box9),(120,box784),(30,box785),(30,box786),(30,box787),(30,box788),(30,box789),(30,box790),(30,box791),(60,box792)] [] 210
private theorem checked119 : leaf119.checkCount tally 6 475020 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box793 : List (Fin 30) := [1,4,10,14,17,22,25]
private noncomputable def pos120 := box793 :: pos118
private noncomputable def neg120 := box793 :: seedNeg
private noncomputable def mask120 := fullMask 1 box793 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box793 ||| a) eq118
private noncomputable def box794 : List (Fin 30) := [6,7,8,18,20,24,27]
private noncomputable def box795 : List (Fin 30) := [6,7,9,11,20,24,29]
private noncomputable def box796 : List (Fin 30) := [3,8,9,17,21,23,27]
private noncomputable def box797 : List (Fin 30) := [3,8,11,13,19,25,27]
private noncomputable def box798 : List (Fin 30) := [3,7,9,15,20,26,27]
private noncomputable def box799 : List (Fin 30) := [3,7,9,13,20,23,29]
private noncomputable def box800 : List (Fin 30) := [2,7,8,13,23,27,29]
private noncomputable def box801 : List (Fin 30) := [6,8,9,13,18,26,27]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(30,box794),(60,box795),(420,box9),(750,box793),(30,box796),(30,box797),(90,box798),(210,box799),(150,box800),(30,box801)] [] 420
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box802 : List (Fin 30) := [0,7,9,19,20,23,27]
private noncomputable def pos122 := box802 :: pos120
private noncomputable def neg122 := box802 :: seedNeg
private noncomputable def mask122 := fullMask 1 box802 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box802 ||| a) eq120
private noncomputable def box803 : List (Fin 30) := [2,4,8,10,17,22,26]
private noncomputable def pos123 := box803 :: pos120
private noncomputable def neg123 := box803 :: neg122
private noncomputable def mask123 := fullMask 1 box803 ||| mask120
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box803 ||| a) eq120
private noncomputable def box804 : List (Fin 30) := [6,10,14,15,17,18,29]
private noncomputable def box805 : List (Fin 30) := [9,10,12,14,15,23,27]
private noncomputable def box806 : List (Fin 30) := [1,8,12,14,22,25,29]
private noncomputable def box807 : List (Fin 30) := [1,12,13,14,20,25,29]
private noncomputable def box808 : List (Fin 30) := [1,7,13,15,23,24,29]
private noncomputable def box809 : List (Fin 30) := [3,11,14,15,20,23,25]
private noncomputable def box810 : List (Fin 30) := [3,7,13,15,18,20,29]
private noncomputable def box811 : List (Fin 30) := [5,7,14,15,19,23,25]
private noncomputable def leaf124 : SignCertificate.Tree 30 := .leaf [(630,box9),(30,box804),(1110,box803),(30,box805),(90,box806),(120,box807),(300,box808),(60,box809),(90,box810),(120,box811),(120,box802)] [] 630
private theorem checked124 : leaf124.checkCount tally 6 475020 mask120 pos120 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 29 6 pos120 neg123 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf124 thresholdOK eq120 checked124
private noncomputable def box812 : List (Fin 30) := [3,6,9,11,13,17,24]
private noncomputable def pos125 := box812 :: pos123
private noncomputable def neg125 := box812 :: neg122
private noncomputable def mask125 := fullMask 1 box812 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box812 ||| a) eq123
private noncomputable def box813 : List (Fin 30) := [2,4,13,16,20,26,29]
private noncomputable def box814 : List (Fin 30) := [2,7,8,14,21,26,29]
private noncomputable def box815 : List (Fin 30) := [2,8,10,15,23,26,27]
private noncomputable def box816 : List (Fin 30) := [1,4,14,18,23,26,29]
private noncomputable def box817 : List (Fin 30) := [2,4,8,18,25,27,29]
private noncomputable def box818 : List (Fin 30) := [2,8,13,16,21,25,26]
private noncomputable def box819 : List (Fin 30) := [1,4,15,21,23,25,29]
private noncomputable def box820 : List (Fin 30) := [2,8,12,15,20,25,27]
private noncomputable def leaf126 : SignCertificate.Tree 30 := .leaf [(210,box9),(270,box812),(30,box813),(60,box814),(30,box815),(120,box802),(60,box816),(30,box817),(30,box818),(30,box819),(30,box820)] [] 210
private theorem checked126 : leaf126.checkCount tally 6 475020 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 29 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box821 : List (Fin 30) := [2,6,10,12,15,18,24]
private noncomputable def pos127 := box821 :: pos125
private noncomputable def neg127 := box821 :: neg122
private noncomputable def mask127 := fullMask 1 box821 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box821 ||| a) eq125
private noncomputable def box822 : List (Fin 30) := [1,5,8,21,25,27,29]
private noncomputable def box823 : List (Fin 30) := [1,8,10,13,24,27,29]
private noncomputable def box824 : List (Fin 30) := [1,4,11,17,24,28,29]
private noncomputable def box825 : List (Fin 30) := [3,4,9,14,23,26,29]
private noncomputable def box826 : List (Fin 30) := [3,4,8,17,24,25,29]
private noncomputable def leaf128 : SignCertificate.Tree 30 := .leaf [(30,box822),(180,box9),(360,box821),(150,box802),(30,box823),(30,box824),(60,box825),(60,box826)] [] 210
private theorem checked128 : leaf128.checkCount tally 6 475020 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 29 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf128 thresholdOK eq125 checked128
private theorem ok127 : SignCertificate.Excludes 29 6 pos125 neg122 := SignCertificate.splitExcludes box821 (by decide) region10 ok128
private theorem ok125 : SignCertificate.Excludes 29 6 pos123 neg122 := SignCertificate.splitExcludes box812 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.splitExcludes box803 (by decide) ok125 ok124
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box802 (by decide) region11 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 seedNeg := SignCertificate.splitExcludes box793 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos116 seedNeg := SignCertificate.splitExcludes box783 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box767 (by decide) ok118 ok117
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box10 (by decide) ok116 ok1

theorem region12 : SignCertificate.Excludes 29 6 [[0,8,10,16,17,24,27],[0,3,6,13,19,23,29],[1,6,8,11,17,23,25],[2,4,8,11,15,23,25],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,5,12,16,19,21,28]] := ok0

end MMSConjecture.N30K7
