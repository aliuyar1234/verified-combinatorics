import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00026

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,4,9,19,23,24,27]
private noncomputable def box1 : List (Fin 30) := [0,2,9,15,19,24,29]
private noncomputable def box2 : List (Fin 30) := [1,4,7,10,14,22,28]
private noncomputable def box3 : List (Fin 30) := [2,5,8,11,15,19,23]
private noncomputable def box4 : List (Fin 30) := [1,5,9,12,17,19,24]
private noncomputable def box5 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def box6 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def box7 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def box8 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box9 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box10 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box11 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box12 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12]
private noncomputable def box13 : List (Fin 30) := [0,6,13,16,20,25,27]
private noncomputable def seedNeg : List (List (Fin 30)) := [box13]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [0,8,12,16,18,23,27] [1,5,9,12,17,19,24] [2,5,8,11,15,19,23] [1,4,7,10,14,22,28] [0,2,9,15,19,24,29] [0,4,9,19,23,24,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box14 : List (Fin 30) := [0,4,6,15,18,26,29]
private noncomputable def pos0 := box14 :: seedPos
private noncomputable def neg0 := box14 :: seedNeg
private noncomputable def mask0 := fullMask 1 box14 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 30) := [1,7,9,13,17,21,25]
private noncomputable def pos1 := box15 :: seedPos
private noncomputable def neg1 := box15 :: neg0
private noncomputable def mask1 := fullMask 1 box15 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 30) := [3,5,10,17,21,23,28]
private noncomputable def box17 : List (Fin 30) := [3,9,10,12,22,23,28]
private noncomputable def box18 : List (Fin 30) := [5,10,12,16,19,23,24]
private noncomputable def box19 : List (Fin 30) := [5,8,14,16,20,23,24]
private noncomputable def box20 : List (Fin 30) := [3,5,12,15,20,23,28]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(210,box14),(420,box15),(30,box16),(60,box17),(30,box18),(30,box19),(120,box20)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box21 : List (Fin 30) := [3,5,9,11,17,19,23]
private noncomputable def pos3 := box21 :: pos1
private noncomputable def neg3 := box21 :: neg0
private noncomputable def mask3 := fullMask 1 box21 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box21 ||| a) eq1
private noncomputable def box22 : List (Fin 30) := [2,10,12,14,20,24,27]
private noncomputable def box23 : List (Fin 30) := [1,11,13,15,21,25,28]
private noncomputable def box24 : List (Fin 30) := [1,10,13,16,23,24,28]
private noncomputable def box25 : List (Fin 30) := [2,8,12,16,20,22,28]
private noncomputable def box26 : List (Fin 30) := [2,8,12,15,21,22,28]
private noncomputable def box27 : List (Fin 30) := [2,9,10,13,20,25,28]
private noncomputable def box28 : List (Fin 30) := [1,8,10,14,22,26,29]
private noncomputable def box29 : List (Fin 30) := [2,8,12,14,20,23,28]
private noncomputable def box30 : List (Fin 30) := [1,7,14,20,22,24,28]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(240,box22),(1050,box14),(1620,box21),(30,box23),(30,box24),(1020,box13),(210,box25),(180,box26),(210,box27),(210,box28),(420,box29),(180,box30)] [] 1260
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box31 : List (Fin 30) := [2,8,10,12,14,21,23]
private noncomputable def pos5 := box31 :: pos3
private noncomputable def neg5 := box31 :: neg0
private noncomputable def mask5 := fullMask 1 box31 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box31 ||| a) eq3
private noncomputable def box32 : List (Fin 30) := [1,9,14,18,22,23,28]
private noncomputable def box33 : List (Fin 30) := [3,5,11,17,19,23,28]
private noncomputable def box34 : List (Fin 30) := [4,5,9,17,20,23,28]
private noncomputable def box35 : List (Fin 30) := [3,5,7,18,22,27,28]
private noncomputable def box36 : List (Fin 30) := [1,6,11,19,22,26,28]
private noncomputable def leaf6 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box32),(330,box31),(60,box33),(60,box34),(30,box35),(30,box36),(150,box13)] [] 210
private theorem checked6 : leaf6.checkCount tally 6 475020 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box37 : List (Fin 30) := [0,8,11,14,21,23,28]
private noncomputable def pos7 := box37 :: pos5
private noncomputable def neg7 := box37 :: neg0
private noncomputable def mask7 := fullMask 1 box37 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box37 ||| a) eq5
private noncomputable def box38 : List (Fin 30) := [2,7,9,13,16,20,24]
private noncomputable def pos8 := box38 :: pos5
private noncomputable def neg8 := box38 :: neg7
private noncomputable def mask8 := fullMask 1 box38 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box38 ||| a) eq5
private noncomputable def box39 : List (Fin 30) := [3,5,12,16,21,22,28]
private noncomputable def box40 : List (Fin 30) := [1,12,16,18,22,25,26]
private noncomputable def box41 : List (Fin 30) := [1,9,12,17,22,26,27]
private noncomputable def box42 : List (Fin 30) := [1,5,11,18,23,27,28]
private noncomputable def box43 : List (Fin 30) := [4,5,10,12,21,25,28]
private noncomputable def box44 : List (Fin 30) := [4,5,12,17,21,22,27]
private noncomputable def box45 : List (Fin 30) := [5,10,11,12,21,23,26]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(630,box14),(90,box39),(1170,box38),(60,box40),(60,box41),(210,box37),(300,box42),(30,box43),(30,box44),(120,box45)] [] 630
private theorem checked9 : leaf9.checkCount tally 6 475020 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box46 : List (Fin 30) := [2,4,8,12,14,20,26]
private noncomputable def pos10 := box46 :: pos8
private noncomputable def neg10 := box46 :: neg7
private noncomputable def mask10 := fullMask 1 box46 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box46 ||| a) eq8
private noncomputable def box47 : List (Fin 30) := [1,6,11,18,22,25,28]
private noncomputable def box48 : List (Fin 30) := [3,7,14,18,20,23,25]
private noncomputable def box49 : List (Fin 30) := [1,6,10,15,22,25,29]
private noncomputable def box50 : List (Fin 30) := [1,7,12,17,19,24,29]
private noncomputable def box51 : List (Fin 30) := [1,7,10,19,22,25,28]
private noncomputable def box52 : List (Fin 30) := [6,9,11,17,19,23,24]
private noncomputable def box53 : List (Fin 30) := [3,10,16,17,18,23,25]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(90,box14),(330,box46),(30,box47),(60,box48),(30,box49),(120,box37),(90,box50),(60,box51),(60,box52),(30,box53)] [] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box54 : List (Fin 30) := [1,5,10,12,16,20,27]
private noncomputable def pos12 := box54 :: pos10
private noncomputable def neg12 := box54 :: neg7
private noncomputable def mask12 := fullMask 1 box54 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box54 ||| a) eq10
private noncomputable def box55 : List (Fin 30) := [3,8,9,14,19,23,28]
private noncomputable def box56 : List (Fin 30) := [3,9,14,18,19,22,25]
private noncomputable def box57 : List (Fin 30) := [4,7,13,18,19,22,25]
private noncomputable def box58 : List (Fin 30) := [4,9,14,15,21,23,24]
private noncomputable def box59 : List (Fin 30) := [2,8,11,19,21,24,26]
private noncomputable def box60 : List (Fin 30) := [2,9,13,20,22,24,25]
private noncomputable def box61 : List (Fin 30) := [2,6,8,14,23,24,29]
private noncomputable def box62 : List (Fin 30) := [2,7,8,17,19,24,29]
private noncomputable def box63 : List (Fin 30) := [5,8,9,17,23,24,25]
private noncomputable def box64 : List (Fin 30) := [3,8,9,17,23,24,26]
private noncomputable def box65 : List (Fin 30) := [3,7,13,17,20,24,25]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(330,box14),(660,box54),(90,box55),(150,box56),(60,box57),(30,box58),(30,box59),(60,box60),(150,box37),(60,box61),(30,box62),(30,box63),(60,box64),(120,box65)] [(60,box5)] 420
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box66 : List (Fin 30) := [2,4,7,15,18,20,24]
private noncomputable def pos14 := box66 :: pos12
private noncomputable def neg14 := box66 :: neg7
private noncomputable def mask14 := fullMask 1 box66 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box66 ||| a) eq12
private noncomputable def box67 : List (Fin 30) := [1,10,12,13,23,24,29]
private noncomputable def box68 : List (Fin 30) := [1,7,11,13,23,25,29]
private noncomputable def box69 : List (Fin 30) := [1,10,12,14,21,25,28]
private noncomputable def box70 : List (Fin 30) := [1,7,9,13,22,27,29]
private noncomputable def box71 : List (Fin 30) := [3,9,12,13,17,26,27]
private noncomputable def box72 : List (Fin 30) := [1,9,12,16,17,26,29]
private noncomputable def box73 : List (Fin 30) := [5,9,10,12,17,25,27]
private noncomputable def box74 : List (Fin 30) := [1,5,12,13,22,27,29]
private noncomputable def box75 : List (Fin 30) := [6,9,12,13,17,21,27]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(330,box14),(990,box66),(60,box67),(30,box68),(30,box69),(600,box37),(120,box70),(270,box71),(30,box72),(150,box73),(60,box74),(30,box75),(60,box13)] [(60,box0)] 630
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box76 : List (Fin 30) := [0,3,8,15,20,27,28]
private noncomputable def pos16 := box76 :: pos14
private noncomputable def neg16 := box76 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [1,7,9,13,17,21,25] [3,5,9,11,17,19,23] [2,8,10,12,14,21,23] [2,7,9,13,16,20,24] [2,4,8,12,14,20,26] [1,5,10,12,16,20,27] [2,4,7,15,18,20,24] [0,3,8,15,20,27,28]
private theorem cached16 : fullMask 1 box76 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box76 ||| a) eq14).trans cached16
private noncomputable def box77 : List (Fin 30) := [2,5,9,12,19,23,24]
private noncomputable def pos17 := box77 :: pos14
private noncomputable def neg17 := box77 :: neg16
private noncomputable def mask17 : Nat := unionDigits% 30 1 1 seedMask [1,7,9,13,17,21,25] [3,5,9,11,17,19,23] [2,8,10,12,14,21,23] [2,7,9,13,16,20,24] [2,4,8,12,14,20,26] [1,5,10,12,16,20,27] [2,4,7,15,18,20,24] [2,5,9,12,19,23,24]
private theorem cached17 : fullMask 1 box77 ||| mask14 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box77 ||| a) eq14).trans cached17
private noncomputable def box78 : List (Fin 30) := [4,9,11,14,20,23,25]
private noncomputable def box79 : List (Fin 30) := [4,7,11,14,21,22,26]
private noncomputable def box80 : List (Fin 30) := [1,10,12,17,20,22,29]
private noncomputable def box81 : List (Fin 30) := [1,11,15,17,21,22,28]
private noncomputable def box82 : List (Fin 30) := [4,7,10,14,19,22,27]
private noncomputable def box83 : List (Fin 30) := [3,9,11,15,18,22,27]
private noncomputable def box84 : List (Fin 30) := [4,9,10,16,17,22,27]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(90,box76),(300,box77),(30,box78),(30,box79),(180,box14),(90,box37),(120,box13),(30,box80),(30,box81),(30,box82),(30,box83),(60,box84)] [(120,box0)] 210
private theorem checked18 : leaf18.checkCount tally 6 475020 mask14 pos14 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos14 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq14 checked18
private noncomputable def box85 : List (Fin 30) := [5,7,9,12,14,17,22]
private noncomputable def pos19 := box85 :: pos17
private noncomputable def neg19 := box85 :: neg16
private noncomputable def mask19 := fullMask 1 box85 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box85 ||| a) eq17
private noncomputable def box86 : List (Fin 30) := [2,10,13,18,21,24,25]
private noncomputable def leaf20 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box85),(210,box76),(210,box86),(30,box37)] [(30,box7)] 210
private theorem checked20 : leaf20.checkCount tally 6 475020 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box87 : List (Fin 30) := [1,3,7,11,17,25,27]
private noncomputable def pos21 := box87 :: pos19
private noncomputable def neg21 := box87 :: neg16
private noncomputable def mask21 := fullMask 1 box87 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box87 ||| a) eq19
private noncomputable def box88 : List (Fin 30) := [2,7,10,17,20,21,29]
private noncomputable def box89 : List (Fin 30) := [6,9,13,15,19,21,24]
private noncomputable def box90 : List (Fin 30) := [5,10,14,15,19,21,24]
private noncomputable def box91 : List (Fin 30) := [7,9,13,16,20,22,23]
private noncomputable def box92 : List (Fin 30) := [2,6,11,13,19,23,29]
private noncomputable def box93 : List (Fin 30) := [2,5,11,19,20,23,28]
private noncomputable def box94 : List (Fin 30) := [4,9,11,13,20,22,26]
private noncomputable def box95 : List (Fin 30) := [5,8,13,16,19,22,24]
private noncomputable def box96 : List (Fin 30) := [4,10,12,16,20,22,24]
private noncomputable def box97 : List (Fin 30) := [2,8,10,14,20,23,28]
private noncomputable def leaf22 : SignCertificate.Tree 30 := .leaf [(60,box88),(480,box87),(60,box89),(60,box90),(150,box37),(330,box14),(30,box91),(30,box92),(60,box93),(30,box94),(270,box95),(90,box96),(210,box97)] [(60,box0)] 420
private theorem checked22 : leaf22.checkCount tally 6 475020 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 29 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box98 : List (Fin 30) := [1,4,10,14,20,22,25]
private noncomputable def pos23 := box98 :: pos21
private noncomputable def neg23 := box98 :: neg16
private noncomputable def mask23 := fullMask 1 box98 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box98 ||| a) eq21
private noncomputable def box99 : List (Fin 30) := [2,7,11,12,18,24,29]
private noncomputable def box100 : List (Fin 30) := [5,7,9,13,18,24,27]
private noncomputable def box101 : List (Fin 30) := [3,7,12,13,19,23,27]
private noncomputable def box102 : List (Fin 30) := [3,8,9,12,17,23,29]
private noncomputable def box103 : List (Fin 30) := [2,7,12,13,19,24,28]
private noncomputable def box104 : List (Fin 30) := [2,7,9,16,19,24,28]
private noncomputable def box105 : List (Fin 30) := [6,9,11,15,17,19,27]
private noncomputable def box106 : List (Fin 30) := [3,8,11,12,17,24,28]
private noncomputable def box107 : List (Fin 30) := [8,9,13,16,17,21,24]
private noncomputable def box108 : List (Fin 30) := [2,6,11,16,18,24,28]
private noncomputable def box109 : List (Fin 30) := [6,7,11,13,18,23,26]
private noncomputable def box110 : List (Fin 30) := [3,7,11,13,18,22,28]
private noncomputable def box111 : List (Fin 30) := [2,8,11,17,18,22,28]
private noncomputable def leaf24 : SignCertificate.Tree 30 := .leaf [(90,box99),(390,box14),(840,box98),(30,box100),(240,box76),(180,box101),(150,box102),(180,box103),(90,box104),(180,box105),(30,box106),(180,box107),(30,box108),(30,box109),(30,box110),(30,box111)] [] 630
private theorem checked24 : leaf24.checkCount tally 6 475020 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 29 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box112 : List (Fin 30) := [2,6,12,14,16,19,22]
private noncomputable def pos25 := box112 :: pos23
private noncomputable def neg25 := box112 :: neg16
private noncomputable def mask25 := fullMask 1 box112 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box112 ||| a) eq23
private noncomputable def box113 : List (Fin 30) := [5,8,9,11,20,25,27]
private noncomputable def box114 : List (Fin 30) := [5,7,10,11,21,24,27]
private noncomputable def box115 : List (Fin 30) := [1,9,10,13,23,24,29]
private noncomputable def box116 : List (Fin 30) := [4,8,10,15,20,24,25]
private noncomputable def box117 : List (Fin 30) := [3,9,10,17,21,24,25]
private noncomputable def box118 : List (Fin 30) := [1,5,11,18,22,25,28]
private noncomputable def box119 : List (Fin 30) := [1,5,11,13,21,26,29]
private noncomputable def box120 : List (Fin 30) := [4,9,10,12,21,24,26]
private noncomputable def leaf26 : SignCertificate.Tree 30 := .leaf [(270,box112),(120,box76),(60,box113),(30,box114),(120,box14),(60,box115),(30,box116),(30,box117),(90,box118),(30,box119),(60,box120)] [] 210
private theorem checked26 : leaf26.checkCount tally 6 475020 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 29 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box121 : List (Fin 30) := [1,8,12,16,17,20,23]
private noncomputable def pos27 := box121 :: pos25
private noncomputable def neg27 := box121 :: neg16
private noncomputable def mask27 := fullMask 1 box121 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box121 ||| a) eq25
private noncomputable def box122 : List (Fin 30) := [3,5,9,13,19,25,28]
private noncomputable def box123 : List (Fin 30) := [2,7,11,14,19,26,27]
private noncomputable def box124 : List (Fin 30) := [2,8,10,14,22,24,27]
private noncomputable def box125 : List (Fin 30) := [5,7,11,13,22,24,25]
private noncomputable def box126 : List (Fin 30) := [3,6,10,12,22,25,27]
private noncomputable def box127 : List (Fin 30) := [3,8,10,13,18,24,27]
private noncomputable def box128 : List (Fin 30) := [5,7,10,14,17,22,27]
private noncomputable def leaf28 : SignCertificate.Tree 30 := .leaf [(60,box76),(300,box121),(210,box14),(90,box122),(60,box123),(60,box124),(90,box125),(60,box37),(30,box126),(30,box127),(30,box128)] [(120,box5)] 210
private theorem checked28 : leaf28.checkCount tally 6 475020 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 29 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box129 : List (Fin 30) := [1,4,6,10,14,24,29]
private noncomputable def pos29 := box129 :: pos27
private noncomputable def neg29 := box129 :: neg16
private noncomputable def mask29 := fullMask 1 box129 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box129 ||| a) eq27
private noncomputable def box130 : List (Fin 30) := [2,7,12,17,22,23,26]
private noncomputable def box131 : List (Fin 30) := [2,9,12,16,19,22,27]
private noncomputable def box132 : List (Fin 30) := [2,10,13,18,20,23,25]
private noncomputable def box133 : List (Fin 30) := [3,10,13,16,19,21,25]
private noncomputable def box134 : List (Fin 30) := [2,8,13,17,19,23,26]
private noncomputable def box135 : List (Fin 30) := [5,12,13,17,19,21,23]
private noncomputable def box136 : List (Fin 30) := [2,7,16,19,20,22,26]
private noncomputable def box137 : List (Fin 30) := [6,7,11,16,19,21,25]
private noncomputable def box138 : List (Fin 30) := [5,7,11,15,18,21,26]
private noncomputable def box139 : List (Fin 30) := [5,7,11,17,18,22,25]
private noncomputable def box140 : List (Fin 30) := [5,8,12,15,18,21,25]
private noncomputable def box141 : List (Fin 30) := [5,7,12,15,18,22,25]
private noncomputable def box142 : List (Fin 30) := [5,9,11,13,18,21,26]
private noncomputable def leaf30 : SignCertificate.Tree 30 := .leaf [(330,box76),(420,box129),(90,box130),(90,box131),(30,box132),(90,box133),(180,box134),(30,box135),(90,box37),(30,box136),(30,box137),(30,box138),(60,box139),(60,box140),(150,box141),(90,box142)] [] 420
private theorem checked30 : leaf30.checkCount tally 6 475020 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 29 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box143 : List (Fin 30) := [3,5,8,9,11,22,26]
private noncomputable def pos31 := box143 :: pos29
private noncomputable def neg31 := box143 :: neg16
private noncomputable def mask31 := fullMask 1 box143 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box143 ||| a) eq29
private noncomputable def box144 : List (Fin 30) := [2,4,11,13,19,25,29]
private noncomputable def box145 : List (Fin 30) := [4,10,12,15,17,21,25]
private noncomputable def box146 : List (Fin 30) := [4,7,13,16,19,21,25]
private noncomputable def box147 : List (Fin 30) := [1,7,14,18,19,23,28]
private noncomputable def box148 : List (Fin 30) := [2,12,15,17,19,22,25]
private noncomputable def box149 : List (Fin 30) := [2,7,10,16,18,21,29]
private noncomputable def box150 : List (Fin 30) := [1,10,13,16,19,21,29]
private noncomputable def box151 : List (Fin 30) := [1,6,13,16,20,24,28]
private noncomputable def box152 : List (Fin 30) := [1,7,12,14,19,24,29]
private noncomputable def box153 : List (Fin 30) := [1,7,12,16,20,24,28]
private noncomputable def box154 : List (Fin 30) := [4,10,13,14,19,23,24]
private noncomputable def box155 : List (Fin 30) := [2,10,14,16,18,21,27]
private noncomputable def box156 : List (Fin 30) := [2,8,14,17,20,24,25]
private noncomputable def box157 : List (Fin 30) := [2,6,13,17,19,20,29]
private noncomputable def box158 : List (Fin 30) := [2,7,11,15,20,23,27]
private noncomputable def box159 : List (Fin 30) := [2,4,13,17,21,23,28]
private noncomputable def box160 : List (Fin 30) := [1,7,13,17,21,24,27]
private noncomputable def leaf32 : SignCertificate.Tree 30 := .leaf [(2520,box143),(30,box144),(270,box145),(510,box13),(270,box146),(630,box147),(1440,box14),(690,box148),(330,box149),(300,box150),(420,box151),(270,box152),(570,box153),(570,box37),(180,box154),(120,box155),(750,box156),(150,box157),(120,box158),(330,box159),(330,box160)] [] 2520
private theorem checked32 : leaf32.checkCount tally 6 475020 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 29 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box161 : List (Fin 30) := [0,1,5,15,19,26,29]
private noncomputable def pos33 := box161 :: pos31
private noncomputable def neg33 := box161 :: neg16
private noncomputable def mask33 : Nat := unionDigits% 30 1 1 mask17 [5,7,9,12,14,17,22] [1,3,7,11,17,25,27] [1,4,10,14,20,22,25] [2,6,12,14,16,19,22] [1,8,12,16,17,20,23] [1,4,6,10,14,24,29] [3,5,8,9,11,22,26] [0,1,5,15,19,26,29]
private theorem cached33 : fullMask 1 box161 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box161 ||| a) eq31).trans cached33
private noncomputable def box162 : List (Fin 30) := [3,8,11,13,17,21,28]
private noncomputable def box163 : List (Fin 30) := [3,8,9,14,17,22,28]
private noncomputable def box164 : List (Fin 30) := [4,9,12,17,18,22,24]
private noncomputable def box165 : List (Fin 30) := [2,9,12,14,20,22,27]
private noncomputable def box166 : List (Fin 30) := [4,7,11,14,17,21,27]
private noncomputable def box167 : List (Fin 30) := [2,6,10,14,20,23,28]
private noncomputable def box168 : List (Fin 30) := [2,6,9,13,21,24,28]
private noncomputable def box169 : List (Fin 30) := [2,7,10,14,18,24,28]
private noncomputable def box170 : List (Fin 30) := [4,8,11,16,17,23,25]
private noncomputable def box171 : List (Fin 30) := [4,7,9,13,18,23,27]
private noncomputable def box172 : List (Fin 30) := [3,7,11,13,19,22,27]
private noncomputable def box173 : List (Fin 30) := [3,8,10,13,17,24,27]
private noncomputable def box174 : List (Fin 30) := [4,7,10,13,18,22,27]
private noncomputable def box175 : List (Fin 30) := [6,8,12,14,17,21,25]
private noncomputable def box176 : List (Fin 30) := [3,7,10,12,18,23,28]
private noncomputable def box177 : List (Fin 30) := [3,9,12,15,18,23,25]
private noncomputable def box178 : List (Fin 30) := [4,8,11,14,19,22,25]
private noncomputable def box179 : List (Fin 30) := [3,9,11,16,20,22,25]
private noncomputable def box180 : List (Fin 30) := [2,6,11,16,20,23,27]
private noncomputable def box181 : List (Fin 30) := [4,7,10,16,21,22,25]
private noncomputable def box182 : List (Fin 30) := [4,8,12,16,20,22,24]
private noncomputable def leaf34 : SignCertificate.Tree 30 := .leaf [(1680,box161),(270,box162),(30,box163),(240,box164),(90,box165),(210,box166),(270,box167),(480,box168),(390,box169),(120,box170),(210,box171),(180,box172),(330,box173),(210,box174),(480,box175),(240,box176),(390,box177),(210,box178),(240,box179),(450,box180),(240,box181),(240,box182)] [] 1680
private theorem checked34 : leaf34.checkCount tally 6 475020 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 29 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box183 : List (Fin 30) := [4,6,10,13,17,19,21]
private noncomputable def pos35 := box183 :: pos33
private noncomputable def neg35 := box183 :: neg16
private noncomputable def mask35 := fullMask 1 box183 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box183 ||| a) eq33
private noncomputable def box184 : List (Fin 30) := [2,11,12,16,18,23,26]
private noncomputable def box185 : List (Fin 30) := [2,10,12,16,22,23,25]
private noncomputable def box186 : List (Fin 30) := [1,9,14,16,22,24,26]
private noncomputable def box187 : List (Fin 30) := [1,7,9,14,21,24,29]
private noncomputable def box188 : List (Fin 30) := [1,3,12,18,22,25,29]
private noncomputable def box189 : List (Fin 30) := [2,5,12,14,21,25,27]
private noncomputable def box190 : List (Fin 30) := [1,10,12,16,23,25,26]
private noncomputable def box191 : List (Fin 30) := [2,5,8,11,23,25,29]
private noncomputable def box192 : List (Fin 30) := [2,7,9,12,22,24,28]
private noncomputable def box193 : List (Fin 30) := [2,7,8,12,18,25,29]
private noncomputable def leaf36 : SignCertificate.Tree 30 := .leaf [(180,box76),(270,box183),(30,box184),(30,box185),(60,box14),(90,box186),(30,box187),(30,box188),(30,box189),(30,box190),(60,box191),(30,box192),(30,box193)] [] 210
private theorem checked36 : leaf36.checkCount tally 6 475020 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 29 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box194 : List (Fin 30) := [1,5,7,13,19,24,27]
private noncomputable def pos37 := box194 :: pos35
private noncomputable def neg37 := box194 :: neg16
private noncomputable def mask37 := fullMask 1 box194 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box194 ||| a) eq35
private noncomputable def box195 : List (Fin 30) := [3,10,11,17,18,22,25]
private noncomputable def box196 : List (Fin 30) := [3,9,11,14,17,23,26]
private noncomputable def box197 : List (Fin 30) := [3,9,12,16,17,21,26]
private noncomputable def box198 : List (Fin 30) := [2,9,13,17,19,23,25]
private noncomputable def box199 : List (Fin 30) := [3,9,10,12,16,23,28]
private noncomputable def box200 : List (Fin 30) := [2,6,9,12,17,25,29]
private noncomputable def box201 : List (Fin 30) := [2,7,10,12,19,22,29]
private noncomputable def box202 : List (Fin 30) := [2,6,9,15,20,23,28]
private noncomputable def box203 : List (Fin 30) := [2,4,11,17,21,23,28]
private noncomputable def box204 : List (Fin 30) := [4,8,12,16,17,22,25]
private noncomputable def box205 : List (Fin 30) := [3,8,12,15,19,23,25]
private noncomputable def box206 : List (Fin 30) := [3,8,11,16,20,22,25]
private noncomputable def box207 : List (Fin 30) := [4,8,12,14,20,21,25]
private noncomputable def box208 : List (Fin 30) := [2,7,10,14,18,21,29]
private noncomputable def box209 : List (Fin 30) := [2,9,11,14,17,22,28]
private noncomputable def box210 : List (Fin 30) := [2,9,10,14,18,22,28]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(420,box194),(270,box14),(30,box195),(30,box196),(120,box197),(150,box37),(30,box198),(30,box199),(30,box200),(30,box201),(120,box202),(30,box203),(90,box204),(30,box205),(180,box206),(30,box207),(90,box208),(60,box209),(30,box210)] [] 420
private theorem checked38 : leaf38.checkCount tally 6 475020 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box211 : List (Fin 30) := [1,5,9,10,17,23,29]
private noncomputable def pos39 := box211 :: pos37
private noncomputable def neg39 := box211 :: neg16
private noncomputable def mask39 := fullMask 1 box211 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box211 ||| a) eq37
private noncomputable def box212 : List (Fin 30) := [2,11,12,16,18,22,26]
private noncomputable def box213 : List (Fin 30) := [4,7,13,14,18,22,25]
private noncomputable def box214 : List (Fin 30) := [3,7,12,15,20,22,25]
private noncomputable def box215 : List (Fin 30) := [4,7,11,15,18,22,25]
private noncomputable def box216 : List (Fin 30) := [2,6,13,16,19,24,26]
private noncomputable def box217 : List (Fin 30) := [2,6,11,16,21,24,26]
private noncomputable def box218 : List (Fin 30) := [4,7,12,13,19,21,26]
private noncomputable def box219 : List (Fin 30) := [2,6,12,14,19,22,28]
private noncomputable def box220 : List (Fin 30) := [4,9,11,16,19,21,24]
private noncomputable def box221 : List (Fin 30) := [2,7,14,18,19,24,25]
private noncomputable def box222 : List (Fin 30) := [4,8,12,14,18,21,25]
private noncomputable def box223 : List (Fin 30) := [3,6,11,14,18,22,27]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(150,box76),(30,box212),(210,box211),(60,box213),(30,box214),(30,box215),(30,box37),(60,box216),(60,box217),(30,box13),(60,box218),(30,box219),(30,box220),(30,box221),(30,box222),(30,box223)] [] 210
private theorem checked40 : leaf40.checkCount tally 6 475020 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box224 : List (Fin 30) := [2,7,10,13,17,24,25]
private noncomputable def pos41 := box224 :: pos39
private noncomputable def neg41 := box224 :: neg16
private noncomputable def mask41 := fullMask 1 box224 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box224 ||| a) eq39
private noncomputable def box225 : List (Fin 30) := [1,5,11,16,21,23,29]
private noncomputable def box226 : List (Fin 30) := [5,9,10,11,19,22,26]
private noncomputable def box227 : List (Fin 30) := [4,5,11,14,19,21,27]
private noncomputable def box228 : List (Fin 30) := [5,6,12,16,19,22,24]
private noncomputable def box229 : List (Fin 30) := [2,10,12,16,19,22,25]
private noncomputable def box230 : List (Fin 30) := [5,9,12,14,20,21,23]
private noncomputable def box231 : List (Fin 30) := [3,8,9,14,17,22,27]
private noncomputable def box232 : List (Fin 30) := [1,8,12,14,20,22,29]
private noncomputable def box233 : List (Fin 30) := [3,8,9,12,21,22,27]
private noncomputable def box234 : List (Fin 30) := [3,9,11,16,19,22,24]
private noncomputable def box235 : List (Fin 30) := [3,7,11,13,19,22,26]
private noncomputable def box236 : List (Fin 30) := [1,7,11,16,19,22,29]
private noncomputable def box237 : List (Fin 30) := [1,9,11,18,19,22,28]
private noncomputable def box238 : List (Fin 30) := [5,8,12,16,18,22,23]
private noncomputable def box239 : List (Fin 30) := [5,6,10,12,17,22,27]
private noncomputable def box240 : List (Fin 30) := [3,5,12,13,19,23,27]
private noncomputable def box241 : List (Fin 30) := [3,9,11,12,18,23,26]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(330,box225),(1230,box37),(2370,box76),(3600,box14),(90,box226),(3510,box224),(600,box227),(390,box228),(690,box229),(1800,box230),(480,box231),(30,box232),(240,box233),(300,box234),(450,box235),(240,box236),(600,box237),(480,box238),(210,box239),(300,box240),(60,box241)] [] 4200
private theorem checked42 : leaf42.checkCount tally 6 475020 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box242 : List (Fin 30) := [1,7,10,17,21,23,26]
private noncomputable def pos43 := box242 :: pos41
private noncomputable def neg43 := box242 :: neg16
private noncomputable def mask43 := fullMask 1 box242 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box242 ||| a) eq41
private noncomputable def box243 : List (Fin 30) := [1,5,8,13,22,25,29]
private noncomputable def box244 : List (Fin 30) := [3,6,8,12,17,23,28]
private noncomputable def box245 : List (Fin 30) := [4,8,12,14,17,20,25]
private noncomputable def box246 : List (Fin 30) := [4,8,13,14,17,21,24]
private noncomputable def box247 : List (Fin 30) := [1,5,10,16,21,24,28]
private noncomputable def box248 : List (Fin 30) := [2,5,12,13,19,23,28]
private noncomputable def box249 : List (Fin 30) := [2,7,11,14,19,22,27]
private noncomputable def box250 : List (Fin 30) := [5,8,11,14,16,20,25]
private noncomputable def box251 : List (Fin 30) := [3,7,12,14,19,22,25]
private noncomputable def box252 : List (Fin 30) := [5,9,11,13,16,20,25]
private noncomputable def box253 : List (Fin 30) := [2,6,9,13,18,22,29]
private noncomputable def box254 : List (Fin 30) := [3,9,11,16,18,22,24]
private noncomputable def box255 : List (Fin 30) := [2,3,10,13,22,24,29]
private noncomputable def box256 : List (Fin 30) := [4,9,12,13,18,21,24]
private noncomputable def box257 : List (Fin 30) := [1,10,14,17,19,23,25]
private noncomputable def box258 : List (Fin 30) := [2,5,9,13,16,25,29]
private noncomputable def box259 : List (Fin 30) := [3,5,9,12,17,24,28]
private noncomputable def box260 : List (Fin 30) := [2,5,8,16,22,24,27]
private noncomputable def box261 : List (Fin 30) := [2,6,10,12,16,24,29]
private noncomputable def box262 : List (Fin 30) := [2,5,9,16,20,24,27]
private noncomputable def box263 : List (Fin 30) := [4,9,11,14,19,20,24]
private noncomputable def box264 : List (Fin 30) := [1,9,14,17,21,22,25]
private noncomputable def box265 : List (Fin 30) := [2,5,8,11,22,25,28]
private noncomputable def box266 : List (Fin 30) := [2,6,8,12,19,23,29]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(270,box243),(1620,box14),(1170,box76),(570,box244),(180,box245),(120,box246),(600,box247),(1110,box242),(270,box248),(1230,box249),(60,box250),(390,box251),(990,box252),(30,box253),(330,box254),(210,box255),(750,box256),(540,box257),(90,box258),(60,box259),(60,box260),(270,box261),(270,box262),(60,box263),(150,box264),(60,box265),(240,box266)] [] 2730
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box267 : List (Fin 30) := [1,6,11,16,22,23,27]
private noncomputable def box268 : List (Fin 30) := [1,6,11,15,18,22,28]
private noncomputable def box269 : List (Fin 30) := [2,5,14,16,19,21,25]
private noncomputable def box270 : List (Fin 30) := [3,5,7,9,18,23,28]
private noncomputable def box271 : List (Fin 30) := [3,7,8,9,20,22,27]
private noncomputable def box272 : List (Fin 30) := [3,5,8,9,18,20,29]
private noncomputable def box273 : List (Fin 30) := [0,6,10,13,15,27,29]
private noncomputable def box274 : List (Fin 30) := [0,6,10,14,19,26,28]
private noncomputable def box275 : List (Fin 30) := [0,6,10,17,20,23,29]
private noncomputable def box276 : List (Fin 30) := [0,6,10,19,23,25,27]
private noncomputable def box277 : List (Fin 30) := [0,6,11,13,21,25,28]
private noncomputable def box278 : List (Fin 30) := [0,6,11,18,20,22,29]
private noncomputable def box279 : List (Fin 30) := [3,4,9,14,17,25,26]
private noncomputable def box280 : List (Fin 30) := [2,3,4,15,20,26,29]
private noncomputable def box281 : List (Fin 30) := [2,4,12,17,18,23,26]
private noncomputable def box282 : List (Fin 30) := [4,9,11,13,14,20,24]
private noncomputable def box283 : List (Fin 30) := [1,10,14,15,20,21,24]
private noncomputable def box284 : List (Fin 30) := [5,8,10,13,14,20,24]
private noncomputable def box285 : List (Fin 30) := [5,8,10,12,14,21,24]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(630,box267),(660,box268),(270,box269),(90,box270),(120,box271),(540,box272),(420,box273),(60,box274),(120,box275),(90,box276),(450,box277),(120,box278),(450,box279),(60,box280),(690,box281),(60,box282),(210,box283),(30,box284),(330,box285)] [] 1260
private theorem checked45 : leaf45.checkCount tally 6 475020 mask43 pos43 neg16 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq43 checked45
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg16 := SignCertificate.splitExcludes box242 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg16 := SignCertificate.splitExcludes box224 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos37 neg16 := SignCertificate.splitExcludes box211 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 29 6 pos35 neg16 := SignCertificate.splitExcludes box194 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 29 6 pos33 neg16 := SignCertificate.splitExcludes box183 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 29 6 pos31 neg16 := SignCertificate.splitExcludes box161 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 29 6 pos29 neg16 := SignCertificate.splitExcludes box143 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 29 6 pos27 neg16 := SignCertificate.splitExcludes box129 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 29 6 pos25 neg16 := SignCertificate.splitExcludes box121 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 29 6 pos23 neg16 := SignCertificate.splitExcludes box112 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 29 6 pos21 neg16 := SignCertificate.splitExcludes box98 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 29 6 pos19 neg16 := SignCertificate.splitExcludes box87 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg16 := SignCertificate.splitExcludes box85 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.splitExcludes box77 (by decide) ok19 ok18
private noncomputable def box286 : List (Fin 30) := [1,3,4,17,19,23,27]
private noncomputable def pos46 := box286 :: pos16
private noncomputable def neg46 := box286 :: neg7
private noncomputable def mask46 := fullMask 1 box286 ||| mask16
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box286 ||| a) eq16
private noncomputable def box287 : List (Fin 30) := [2,7,10,12,22,25,28]
private noncomputable def box288 : List (Fin 30) := [6,9,12,15,16,23,25]
private noncomputable def box289 : List (Fin 30) := [6,9,10,13,19,24,25]
private noncomputable def box290 : List (Fin 30) := [5,8,12,13,16,22,27]
private noncomputable def box291 : List (Fin 30) := [7,9,12,13,15,22,27]
private noncomputable def box292 : List (Fin 30) := [2,9,12,16,20,22,27]
private noncomputable def box293 : List (Fin 30) := [2,9,10,15,20,24,27]
private noncomputable def box294 : List (Fin 30) := [2,7,9,15,20,24,28]
private noncomputable def box295 : List (Fin 30) := [8,9,10,16,20,22,24]
private noncomputable def box296 : List (Fin 30) := [5,9,12,13,19,22,25]
private noncomputable def leaf47 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box286),(30,box287),(210,box37),(30,box288),(90,box289),(30,box290),(30,box291),(30,box292),(60,box293),(30,box294),(30,box295),(60,box296)] [(150,box0),(60,box76)] 210
private theorem checked47 : leaf47.checkCount tally 6 475020 mask16 pos16 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 29 6 pos16 neg46 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf47 thresholdOK eq16 checked47
private noncomputable def box297 : List (Fin 30) := [1,2,6,10,17,26,28]
private noncomputable def pos48 := box297 :: pos46
private noncomputable def neg48 := box297 :: neg7
private noncomputable def mask48 := fullMask 1 box297 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box297 ||| a) eq46
private noncomputable def box298 : List (Fin 30) := [3,9,11,16,20,23,25]
private noncomputable def box299 : List (Fin 30) := [3,9,13,17,20,23,24]
private noncomputable def box300 : List (Fin 30) := [3,7,13,16,20,23,25]
private noncomputable def box301 : List (Fin 30) := [5,8,12,15,19,23,24]
private noncomputable def box302 : List (Fin 30) := [5,8,11,17,19,22,24]
private noncomputable def box303 : List (Fin 30) := [5,9,12,15,19,20,25]
private noncomputable def box304 : List (Fin 30) := [5,7,9,13,20,22,27]
private noncomputable def box305 : List (Fin 30) := [5,8,12,13,20,22,25]
private noncomputable def box306 : List (Fin 30) := [3,9,11,13,19,22,27]
private noncomputable def box307 : List (Fin 30) := [3,8,12,16,21,22,25]
private noncomputable def box308 : List (Fin 30) := [3,11,14,16,21,22,24]
private noncomputable def box309 : List (Fin 30) := [4,9,14,16,18,22,24]
private noncomputable def box310 : List (Fin 30) := [5,8,12,14,20,23,24]
private noncomputable def box311 : List (Fin 30) := [5,9,11,14,19,21,25]
private noncomputable def box312 : List (Fin 30) := [5,10,12,14,19,22,24]
private noncomputable def box313 : List (Fin 30) := [4,8,13,16,20,22,24]
private noncomputable def box314 : List (Fin 30) := [5,10,12,16,18,21,24]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(1800,box14),(720,box37),(2520,box297),(90,box298),(330,box299),(690,box300),(450,box301),(30,box302),(360,box303),(30,box304),(210,box305),(690,box306),(300,box307),(420,box308),(150,box309),(240,box310),(870,box311),(120,box312),(570,box313),(210,box314)] [] 2520
private theorem checked49 : leaf49.checkCount tally 6 475020 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box315 : List (Fin 30) := [3,6,9,12,14,17,25]
private noncomputable def pos50 := box315 :: pos48
private noncomputable def neg50 := box315 :: neg7
private noncomputable def mask50 := fullMask 1 box315 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box315 ||| a) eq48
private noncomputable def box316 : List (Fin 30) := [1,5,11,17,21,24,29]
private noncomputable def box317 : List (Fin 30) := [2,5,10,18,22,23,28]
private noncomputable def box318 : List (Fin 30) := [1,11,15,20,21,22,27]
private noncomputable def box319 : List (Fin 30) := [2,5,12,19,20,24,27]
private noncomputable def box320 : List (Fin 30) := [2,5,10,17,20,22,29]
private noncomputable def box321 : List (Fin 30) := [2,9,10,16,19,24,27]
private noncomputable def box322 : List (Fin 30) := [1,8,12,19,22,24,27]
private noncomputable def leaf51 : SignCertificate.Tree 30 := .leaf [(150,box14),(270,box315),(30,box316),(60,box317),(150,box37),(30,box318),(90,box319),(30,box320),(30,box321),(60,box322)] [] 210
private theorem checked51 : leaf51.checkCount tally 6 475020 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box323 : List (Fin 30) := [2,3,7,11,16,22,28]
private noncomputable def pos52 := box323 :: pos50
private noncomputable def neg52 := box323 :: neg7
private noncomputable def mask52 := fullMask 1 box323 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box323 ||| a) eq50
private noncomputable def box324 : List (Fin 30) := [1,9,13,16,21,24,27]
private noncomputable def box325 : List (Fin 30) := [5,9,12,14,18,21,25]
private noncomputable def box326 : List (Fin 30) := [1,10,13,16,20,24,27]
private noncomputable def box327 : List (Fin 30) := [5,8,10,14,20,22,25]
private noncomputable def box328 : List (Fin 30) := [5,8,12,17,19,21,24]
private noncomputable def box329 : List (Fin 30) := [5,8,10,12,18,22,27]
private noncomputable def box330 : List (Fin 30) := [1,10,13,19,20,23,27]
private noncomputable def box331 : List (Fin 30) := [1,9,14,16,20,24,27]
private noncomputable def box332 : List (Fin 30) := [6,9,11,15,19,21,24]
private noncomputable def box333 : List (Fin 30) := [5,8,10,13,20,24,25]
private noncomputable def box334 : List (Fin 30) := [1,9,13,15,21,25,27]
private noncomputable def leaf53 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box324),(60,box325),(240,box323),(30,box326),(60,box327),(30,box328),(30,box37),(30,box329),(30,box13),(60,box330),(60,box331),(30,box332),(30,box333),(30,box334)] [(60,box76)] 210
private theorem checked53 : leaf53.checkCount tally 6 475020 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 29 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box335 : List (Fin 30) := [1,5,8,11,16,23,28]
private noncomputable def pos54 := box335 :: pos52
private noncomputable def neg54 := box335 :: neg7
private noncomputable def mask54 := fullMask 1 box335 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box335 ||| a) eq52
private noncomputable def box336 : List (Fin 30) := [3,10,13,14,20,22,25]
private noncomputable def box337 : List (Fin 30) := [4,9,12,14,19,21,25]
private noncomputable def box338 : List (Fin 30) := [3,9,12,14,18,21,27]
private noncomputable def box339 : List (Fin 30) := [2,9,11,18,21,22,26]
private noncomputable def box340 : List (Fin 30) := [2,10,13,16,19,21,27]
private noncomputable def box341 : List (Fin 30) := [2,9,14,18,20,21,26]
private noncomputable def box342 : List (Fin 30) := [2,7,10,16,19,21,29]
private noncomputable def box343 : List (Fin 30) := [7,9,10,15,19,22,24]
private noncomputable def box344 : List (Fin 30) := [3,7,13,16,20,22,25]
private noncomputable def box345 : List (Fin 30) := [6,7,12,17,20,21,24]
private noncomputable def box346 : List (Fin 30) := [2,10,13,17,21,22,25]
private noncomputable def box347 : List (Fin 30) := [2,9,11,13,21,24,27]
private noncomputable def box348 : List (Fin 30) := [2,7,11,15,19,24,27]
private noncomputable def box349 : List (Fin 30) := [3,7,9,14,19,24,27]
private noncomputable def box350 : List (Fin 30) := [2,7,11,14,20,24,27]
private noncomputable def box351 : List (Fin 30) := [3,10,12,16,20,21,25]
private noncomputable def box352 : List (Fin 30) := [3,10,12,18,20,22,24]
private noncomputable def leaf55 : SignCertificate.Tree 30 := .leaf [(6510,box14),(1440,box336),(8520,box335),(1050,box337),(750,box338),(780,box339),(60,box37),(1380,box340),(270,box341),(30,box342),(990,box343),(1350,box344),(120,box345),(2010,box346),(990,box13),(390,box347),(60,box348),(2310,box349),(1680,box350),(720,box351),(990,box352)] [] 7560
private theorem checked55 : leaf55.checkCount tally 6 475020 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 29 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box353 : List (Fin 30) := [2,3,7,13,20,22,27]
private noncomputable def pos56 := box353 :: pos54
private noncomputable def neg56 := box353 :: neg7
private noncomputable def mask56 := fullMask 1 box353 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box353 ||| a) eq54
private noncomputable def box354 : List (Fin 30) := [1,9,12,16,19,24,28]
private noncomputable def box355 : List (Fin 30) := [1,10,12,15,19,24,28]
private noncomputable def box356 : List (Fin 30) := [1,9,11,17,19,24,28]
private noncomputable def box357 : List (Fin 30) := [5,9,10,16,17,22,25]
private noncomputable def box358 : List (Fin 30) := [5,7,10,12,17,24,27]
private noncomputable def box359 : List (Fin 30) := [5,9,12,15,17,20,25]
private noncomputable def box360 : List (Fin 30) := [4,9,12,16,17,21,25]
private noncomputable def box361 : List (Fin 30) := [5,8,12,14,18,21,25]
private noncomputable def box362 : List (Fin 30) := [8,10,11,16,18,19,25]
private noncomputable def leaf57 : SignCertificate.Tree 30 := .leaf [(210,box14),(240,box353),(150,box37),(60,box354),(30,box355),(30,box356),(90,box357),(30,box358),(30,box359),(30,box360),(30,box361),(30,box362)] [(60,box76)] 210
private theorem checked57 : leaf57.checkCount tally 6 475020 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 29 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box363 : List (Fin 30) := [1,8,11,13,20,21,24]
private noncomputable def pos58 := box363 :: pos56
private noncomputable def neg58 := box363 :: neg7
private noncomputable def mask58 := fullMask 1 box363 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box363 ||| a) eq56
private noncomputable def box364 : List (Fin 30) := [3,5,10,17,18,25,27]
private noncomputable def box365 : List (Fin 30) := [2,5,9,14,23,25,28]
private noncomputable def box366 : List (Fin 30) := [3,7,10,16,18,22,27]
private noncomputable def box367 : List (Fin 30) := [2,9,12,14,17,23,28]
private noncomputable def box368 : List (Fin 30) := [2,7,12,16,17,23,28]
private noncomputable def box369 : List (Fin 30) := [3,5,10,15,19,23,28]
private noncomputable def box370 : List (Fin 30) := [3,9,10,14,16,25,27]
private noncomputable def box371 : List (Fin 30) := [5,7,10,14,17,21,27]
private noncomputable def box372 : List (Fin 30) := [3,7,12,15,17,22,27]
private noncomputable def box373 : List (Fin 30) := [5,7,9,12,19,23,27]
private noncomputable def box374 : List (Fin 30) := [2,7,9,14,19,25,28]
private noncomputable def leaf59 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box363),(60,box364),(30,box365),(30,box366),(30,box367),(60,box368),(60,box369),(30,box370),(30,box371),(30,box372),(30,box373),(30,box374)] [] 210
private theorem checked59 : leaf59.checkCount tally 6 475020 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 29 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box375 : List (Fin 30) := [3,4,9,13,17,22,24]
private noncomputable def pos60 := box375 :: pos58
private noncomputable def neg60 := box375 :: neg7
private noncomputable def mask60 : Nat := unionDigits% 30 1 1 mask16 [1,3,4,17,19,23,27] [1,2,6,10,17,26,28] [3,6,9,12,14,17,25] [2,3,7,11,16,22,28] [1,5,8,11,16,23,28] [2,3,7,13,20,22,27] [1,8,11,13,20,21,24] [3,4,9,13,17,22,24]
private theorem cached60 : fullMask 1 box375 ||| mask58 = mask60 := by decide +kernel
private theorem eq60 : fullUnion 1 pos60 = mask60 := (congrArg (fun a => fullMask 1 box375 ||| a) eq58).trans cached60
private noncomputable def box376 : List (Fin 30) := [1,6,10,14,19,25,29]
private noncomputable def box377 : List (Fin 30) := [5,7,12,14,16,20,27]
private noncomputable def box378 : List (Fin 30) := [2,8,11,15,19,23,27]
private noncomputable def box379 : List (Fin 30) := [2,10,11,16,18,21,28]
private noncomputable def box380 : List (Fin 30) := [1,7,12,18,20,25,27]
private noncomputable def box381 : List (Fin 30) := [2,6,12,15,20,23,27]
private noncomputable def box382 : List (Fin 30) := [1,7,10,12,20,26,29]
private noncomputable def box383 : List (Fin 30) := [1,7,12,15,20,25,28]
private noncomputable def box384 : List (Fin 30) := [2,9,10,16,20,24,26]
private noncomputable def box385 : List (Fin 30) := [5,7,10,16,19,21,25]
private noncomputable def box386 : List (Fin 30) := [2,10,12,16,18,23,26]
private noncomputable def box387 : List (Fin 30) := [2,8,10,14,19,25,27]
private noncomputable def leaf61 : SignCertificate.Tree 30 := .leaf [(60,box376),(360,box37),(630,box375),(60,box377),(120,box378),(480,box14),(150,box379),(180,box380),(150,box381),(90,box382),(120,box383),(30,box384),(120,box385),(30,box386),(150,box387)] [(30,box0)] 630
private theorem checked61 : leaf61.checkCount tally 6 475020 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 29 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box388 : List (Fin 30) := [1,2,12,14,20,22,28]
private noncomputable def pos62 := box388 :: pos60
private noncomputable def neg62 := box388 :: neg7
private noncomputable def mask62 := fullMask 1 box388 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box388 ||| a) eq60
private noncomputable def box389 : List (Fin 30) := [3,6,11,13,20,23,27]
private noncomputable def box390 : List (Fin 30) := [5,9,10,15,17,21,25]
private noncomputable def box391 : List (Fin 30) := [5,9,10,16,18,22,24]
private noncomputable def box392 : List (Fin 30) := [3,7,11,17,19,21,26]
private noncomputable def box393 : List (Fin 30) := [3,7,10,16,18,23,26]
private noncomputable def box394 : List (Fin 30) := [3,6,9,11,17,24,29]
private noncomputable def box395 : List (Fin 30) := [5,8,10,11,19,22,27]
private noncomputable def box396 : List (Fin 30) := [3,7,8,15,19,24,27]
private noncomputable def box397 : List (Fin 30) := [5,8,11,13,17,23,25]
private noncomputable def box398 : List (Fin 30) := [3,6,10,13,19,24,27]
private noncomputable def box399 : List (Fin 30) := [7,8,10,17,18,21,24]
private noncomputable def box400 : List (Fin 30) := [8,9,11,13,20,21,24]
private noncomputable def box401 : List (Fin 30) := [4,8,10,13,21,23,25]
private noncomputable def box402 : List (Fin 30) := [6,9,10,13,21,23,24]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(30,box389),(60,box37),(540,box14),(240,box390),(30,box391),(630,box388),(60,box392),(30,box393),(30,box394),(30,box13),(90,box395),(330,box396),(270,box397),(150,box398),(30,box399),(30,box400),(90,box401),(30,box402)] [] 630
private theorem checked63 : leaf63.checkCount tally 6 475020 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box403 : List (Fin 30) := [1,5,12,15,17,20,26]
private noncomputable def pos64 := box403 :: pos62
private noncomputable def neg64 := box403 :: neg7
private noncomputable def mask64 := fullMask 1 box403 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box403 ||| a) eq62
private noncomputable def box404 : List (Fin 30) := [3,7,13,16,21,23,24]
private noncomputable def box405 : List (Fin 30) := [2,8,10,13,21,24,27]
private noncomputable def box406 : List (Fin 30) := [2,7,10,13,21,23,28]
private noncomputable def box407 : List (Fin 30) := [4,7,10,14,19,23,25]
private noncomputable def box408 : List (Fin 30) := [3,7,9,10,22,25,28]
private noncomputable def box409 : List (Fin 30) := [3,7,9,11,19,22,29]
private noncomputable def box410 : List (Fin 30) := [3,9,11,16,18,22,25]
private noncomputable def box411 : List (Fin 30) := [3,6,9,11,22,24,28]
private noncomputable def box412 : List (Fin 30) := [2,6,10,14,22,24,27]
private noncomputable def box413 : List (Fin 30) := [3,4,8,13,19,25,29]
private noncomputable def box414 : List (Fin 30) := [2,6,8,13,19,24,29]
private noncomputable def box415 : List (Fin 30) := [2,9,13,18,19,22,25]
private noncomputable def box416 : List (Fin 30) := [2,7,9,14,19,24,28]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(120,box14),(210,box403),(30,box404),(60,box405),(30,box406),(90,box37),(60,box407),(30,box408),(30,box409),(60,box410),(30,box411),(30,box412),(30,box413),(30,box414),(30,box415),(30,box416)] [] 210
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box417 : List (Fin 30) := [3,5,8,10,17,21,27]
private noncomputable def pos66 := box417 :: pos64
private noncomputable def neg66 := box417 :: neg7
private noncomputable def mask66 := fullMask 1 box417 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box417 ||| a) eq64
private noncomputable def box418 : List (Fin 30) := [2,10,13,16,19,22,25]
private noncomputable def box419 : List (Fin 30) := [2,11,14,16,20,23,24]
private noncomputable def box420 : List (Fin 30) := [2,9,13,16,19,23,25]
private noncomputable def box421 : List (Fin 30) := [1,9,12,14,20,24,28]
private noncomputable def box422 : List (Fin 30) := [5,7,11,14,19,22,24]
private noncomputable def box423 : List (Fin 30) := [4,7,12,15,19,22,24]
private noncomputable def box424 : List (Fin 30) := [1,7,11,14,20,23,29]
private noncomputable def box425 : List (Fin 30) := [1,7,12,13,22,25,28]
private noncomputable def box426 : List (Fin 30) := [2,7,12,16,20,23,26]
private noncomputable def box427 : List (Fin 30) := [1,7,10,18,20,24,28]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(180,box14),(30,box37),(210,box417),(60,box418),(30,box419),(90,box420),(90,box421),(30,box422),(30,box423),(30,box424),(60,box425),(30,box426),(30,box427)] [] 210
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box428 : List (Fin 30) := [5,7,10,13,14,19,22]
private noncomputable def pos68 := box428 :: pos66
private noncomputable def neg68 := box428 :: neg7
private noncomputable def mask68 := fullMask 1 box428 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box428 ||| a) eq66
private noncomputable def box429 : List (Fin 30) := [3,9,12,16,20,21,24]
private noncomputable def box430 : List (Fin 30) := [2,6,10,15,17,24,28]
private noncomputable def box431 : List (Fin 30) := [1,5,11,16,21,25,28]
private noncomputable def box432 : List (Fin 30) := [1,5,9,17,22,25,28]
private noncomputable def box433 : List (Fin 30) := [1,9,12,17,20,23,27]
private noncomputable def box434 : List (Fin 30) := [3,8,11,12,17,24,27]
private noncomputable def box435 : List (Fin 30) := [1,3,15,17,24,25,28]
private noncomputable def box436 : List (Fin 30) := [2,8,9,12,20,24,28]
private noncomputable def box437 : List (Fin 30) := [2,3,9,17,20,25,29]
private noncomputable def box438 : List (Fin 30) := [2,3,11,16,20,24,29]
private noncomputable def box439 : List (Fin 30) := [3,6,10,17,20,23,25]
private noncomputable def box440 : List (Fin 30) := [2,4,11,16,21,25,27]
private noncomputable def box441 : List (Fin 30) := [2,7,9,16,20,23,27]
private noncomputable def box442 : List (Fin 30) := [2,5,9,17,21,24,27]
private noncomputable def box443 : List (Fin 30) := [3,6,8,16,20,23,27]
private noncomputable def box444 : List (Fin 30) := [1,3,11,19,23,27,28]
private noncomputable def box445 : List (Fin 30) := [1,3,12,19,23,26,28]
private noncomputable def box446 : List (Fin 30) := [1,3,13,18,22,26,28]
private noncomputable def box447 : List (Fin 30) := [1,3,10,18,21,25,29]
private noncomputable def box448 : List (Fin 30) := [2,6,9,12,20,25,28]
private noncomputable def box449 : List (Fin 30) := [2,8,11,16,21,23,25]
private noncomputable def box450 : List (Fin 30) := [2,8,9,13,20,25,27]
private noncomputable def box451 : List (Fin 30) := [1,7,11,13,21,25,28]
private noncomputable def box452 : List (Fin 30) := [1,8,11,16,21,24,27]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(2790,box429),(570,box430),(990,box431),(240,box432),(2970,box37),(16350,box14),(17250,box428),(5940,box433),(3780,box434),(4860,box435),(4290,box436),(1770,box437),(60,box438),(360,box439),(2970,box440),(1950,box441),(840,box442),(660,box443),(930,box444),(1140,box445),(1830,box446),(1140,box447),(1380,box448),(5370,box449),(120,box450),(120,box451),(2130,box452)] [] 19320
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box453 : List (Fin 30) := [1,9,13,16,20,22,24]
private noncomputable def pos70 := box453 :: pos68
private noncomputable def neg70 := box453 :: neg7
private noncomputable def mask70 := fullMask 1 box453 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box453 ||| a) eq68
private noncomputable def box454 : List (Fin 30) := [4,8,11,12,19,22,25]
private noncomputable def box455 : List (Fin 30) := [2,8,10,12,18,23,28]
private noncomputable def box456 : List (Fin 30) := [2,8,11,13,21,23,26]
private noncomputable def box457 : List (Fin 30) := [2,7,11,15,17,23,27]
private noncomputable def box458 : List (Fin 30) := [3,7,10,13,17,21,28]
private noncomputable def box459 : List (Fin 30) := [3,5,10,13,18,23,28]
private noncomputable def box460 : List (Fin 30) := [2,6,8,14,20,25,27]
private noncomputable def box461 : List (Fin 30) := [3,6,9,12,21,23,27]
private noncomputable def box462 : List (Fin 30) := [2,5,11,14,21,25,26]
private noncomputable def box463 : List (Fin 30) := [5,7,11,14,17,21,25]
private noncomputable def box464 : List (Fin 30) := [3,8,12,14,19,21,25]
private noncomputable def box465 : List (Fin 30) := [2,7,11,12,18,25,27]
private noncomputable def box466 : List (Fin 30) := [3,5,11,14,18,23,27]
private noncomputable def box467 : List (Fin 30) := [3,7,10,12,17,22,28]
private noncomputable def box468 : List (Fin 30) := [2,7,10,12,19,25,27]
private noncomputable def box469 : List (Fin 30) := [3,7,10,14,17,22,27]
private noncomputable def box470 : List (Fin 30) := [2,5,8,12,20,23,29]
private noncomputable def box471 : List (Fin 30) := [3,5,8,16,21,23,27]
private noncomputable def box472 : List (Fin 30) := [2,5,8,11,18,25,29]
private noncomputable def box473 : List (Fin 30) := [3,5,8,14,20,23,28]
private noncomputable def box474 : List (Fin 30) := [2,7,9,12,17,25,28]
private noncomputable def box475 : List (Fin 30) := [3,7,11,16,17,23,25]
private noncomputable def box476 : List (Fin 30) := [3,8,11,14,17,20,27]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(1350,box454),(15870,box14),(4920,box455),(570,box456),(1350,box457),(2250,box458),(900,box459),(3720,box247),(13500,box453),(780,box460),(570,box461),(780,box462),(3570,box463),(1350,box37),(2160,box464),(1260,box465),(4020,box466),(300,box467),(3060,box468),(2070,box469),(450,box470),(2250,box471),(900,box472),(630,box473),(3150,box474),(210,box475),(1860,box476)] [] 17220
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box477 : List (Fin 30) := [1,8,14,16,20,21,27]
private noncomputable def box478 : List (Fin 30) := [1,8,13,17,18,22,27]
private noncomputable def box479 : List (Fin 30) := [1,8,13,14,16,25,27]
private noncomputable def box480 : List (Fin 30) := [1,8,12,17,19,23,26]
private noncomputable def box481 : List (Fin 30) := [2,3,10,14,20,24,28]
private noncomputable def box482 : List (Fin 30) := [2,8,10,12,21,24,25]
private noncomputable def box483 : List (Fin 30) := [3,5,7,9,21,25,28]
private noncomputable def box484 : List (Fin 30) := [2,3,7,9,21,26,29]
private noncomputable def box485 : List (Fin 30) := [2,4,6,9,22,24,29]
private noncomputable def box486 : List (Fin 30) := [0,6,11,18,22,26,27]
private noncomputable def box487 : List (Fin 30) := [0,6,12,18,22,25,27]
private noncomputable def box488 : List (Fin 30) := [7,10,11,13,16,18,23]
private noncomputable def box489 : List (Fin 30) := [7,9,12,15,16,17,23]
private noncomputable def box490 : List (Fin 30) := [6,7,14,15,17,18,23]
private noncomputable def box491 : List (Fin 30) := [5,7,12,15,16,20,23]
private noncomputable def box492 : List (Fin 30) := [4,5,11,13,18,22,25]
private noncomputable def box493 : List (Fin 30) := [1,4,5,11,21,27,29]
private noncomputable def box494 : List (Fin 30) := [4,5,10,13,17,21,27]
private noncomputable def box495 : List (Fin 30) := [4,8,11,14,16,21,23]
private noncomputable def box496 : List (Fin 30) := [0,3,8,16,23,27,29]
private noncomputable def leaf72 : SignCertificate.Tree 30 := .leaf [(4980,box477),(8340,box478),(450,box479),(5730,box480),(14280,box481),(4620,box482),(6210,box483),(1290,box484),(2280,box485),(660,box486),(3900,box487),(6360,box488),(7980,box489),(390,box490),(240,box491),(7290,box492),(2970,box493),(30,box494),(390,box495),(690,box496),(1980,box37),(15240,box14)] [] 22470
private theorem checked72 : leaf72.checkCount tally 6 475020 mask70 pos70 neg7 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg7 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf72 thresholdOK eq70 checked72
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg7 := SignCertificate.splitExcludes box453 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg7 := SignCertificate.splitExcludes box428 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg7 := SignCertificate.splitExcludes box417 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg7 := SignCertificate.splitExcludes box403 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos60 neg7 := SignCertificate.splitExcludes box388 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 29 6 pos58 neg7 := SignCertificate.splitExcludes box375 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 29 6 pos56 neg7 := SignCertificate.splitExcludes box363 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 29 6 pos54 neg7 := SignCertificate.splitExcludes box353 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 29 6 pos52 neg7 := SignCertificate.splitExcludes box335 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 29 6 pos50 neg7 := SignCertificate.splitExcludes box323 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 neg7 := SignCertificate.splitExcludes box315 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos46 neg7 := SignCertificate.splitExcludes box297 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 29 6 pos16 neg7 := SignCertificate.splitExcludes box286 (by decide) ok48 ok47
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg7 := SignCertificate.splitExcludes box76 (by decide) ok46 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg7 := SignCertificate.splitExcludes box66 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg7 := SignCertificate.splitExcludes box54 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg7 := SignCertificate.splitExcludes box46 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos5 neg7 := SignCertificate.splitExcludes box38 (by decide) ok10 ok9
private noncomputable def box497 : List (Fin 30) := [2,3,7,12,19,20,25]
private noncomputable def pos73 := box497 :: pos7
private noncomputable def neg73 := box497 :: neg0
private noncomputable def mask73 := fullMask 1 box497 ||| mask7
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box497 ||| a) eq7
private noncomputable def box498 : List (Fin 30) := [1,10,11,17,23,24,28]
private noncomputable def box499 : List (Fin 30) := [8,11,13,15,17,22,24]
private noncomputable def box500 : List (Fin 30) := [6,9,11,13,17,21,27]
private noncomputable def box501 : List (Fin 30) := [5,9,12,13,16,22,27]
private noncomputable def box502 : List (Fin 30) := [1,9,14,17,21,23,28]
private noncomputable def box503 : List (Fin 30) := [1,10,13,15,22,24,28]
private noncomputable def box504 : List (Fin 30) := [7,9,11,16,19,22,24]
private noncomputable def box505 : List (Fin 30) := [6,8,10,13,17,22,27]
private noncomputable def box506 : List (Fin 30) := [8,9,11,14,21,23,24]
private noncomputable def box507 : List (Fin 30) := [4,9,10,14,17,22,27]
private noncomputable def box508 : List (Fin 30) := [5,8,10,14,16,23,27]
private noncomputable def leaf74 : SignCertificate.Tree 30 := .leaf [(1050,box14),(270,box498),(1230,box497),(30,box499),(120,box500),(90,box501),(300,box502),(480,box503),(120,box504),(60,box505),(150,box506),(270,box507),(330,box508)] [] 1050
private theorem checked74 : leaf74.checkCount tally 6 475020 mask7 pos7 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 29 6 pos7 neg73 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf74 thresholdOK eq7 checked74
private noncomputable def box509 : List (Fin 30) := [1,3,10,17,20,22,23]
private noncomputable def pos75 := box509 :: pos73
private noncomputable def neg75 := box509 :: neg0
private noncomputable def mask75 := fullMask 1 box509 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box509 ||| a) eq73
private noncomputable def box510 : List (Fin 30) := [5,7,11,14,18,21,27]
private noncomputable def box511 : List (Fin 30) := [5,7,11,14,16,21,28]
private noncomputable def box512 : List (Fin 30) := [2,8,11,12,21,25,28]
private noncomputable def box513 : List (Fin 30) := [4,8,11,13,16,24,27]
private noncomputable def box514 : List (Fin 30) := [7,8,11,13,19,24,25]
private noncomputable def box515 : List (Fin 30) := [2,7,13,14,19,25,27]
private noncomputable def box516 : List (Fin 30) := [2,7,9,14,20,25,28]
private noncomputable def box517 : List (Fin 30) := [5,7,9,13,16,24,28]
private noncomputable def box518 : List (Fin 30) := [6,9,12,13,16,21,27]
private noncomputable def box519 : List (Fin 30) := [2,9,12,14,19,24,27]
private noncomputable def leaf76 : SignCertificate.Tree 30 := .leaf [(420,box14),(450,box509),(60,box510),(120,box511),(120,box512),(60,box513),(90,box514),(60,box515),(30,box516),(150,box517),(60,box518),(180,box519)] [] 420
private theorem checked76 : leaf76.checkCount tally 6 475020 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 29 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box520 : List (Fin 30) := [1,5,9,13,19,23,25]
private noncomputable def pos77 := box520 :: pos75
private noncomputable def neg77 := box520 :: neg0
private noncomputable def mask77 := fullMask 1 box520 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box520 ||| a) eq75
private noncomputable def box521 : List (Fin 30) := [3,8,11,16,17,21,28]
private noncomputable def box522 : List (Fin 30) := [8,10,12,16,17,22,24]
private noncomputable def box523 : List (Fin 30) := [3,6,11,12,20,24,28]
private noncomputable def box524 : List (Fin 30) := [2,6,12,17,20,22,28]
private noncomputable def box525 : List (Fin 30) := [8,10,11,14,21,22,24]
private noncomputable def box526 : List (Fin 30) := [3,7,12,14,17,22,28]
private noncomputable def box527 : List (Fin 30) := [3,8,10,14,21,22,27]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(210,box14),(330,box520),(120,box521),(30,box522),(30,box523),(30,box524),(30,box525),(30,box526),(30,box527),(60,box292)] [] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box528 : List (Fin 30) := [1,5,11,14,19,22,24]
private noncomputable def pos79 := box528 :: pos77
private noncomputable def neg79 := box528 :: neg0
private noncomputable def mask79 : Nat := unionDigits% 30 1 1 seedMask [1,7,9,13,17,21,25] [3,5,9,11,17,19,23] [2,8,10,12,14,21,23] [0,8,11,14,21,23,28] [2,3,7,12,19,20,25] [1,3,10,17,20,22,23] [1,5,9,13,19,23,25] [1,5,11,14,19,22,24]
private theorem cached79 : fullMask 1 box528 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box528 ||| a) eq77).trans cached79
private noncomputable def box529 : List (Fin 30) := [2,8,9,13,21,25,28]
private noncomputable def box530 : List (Fin 30) := [3,8,9,14,17,24,28]
private noncomputable def box531 : List (Fin 30) := [3,8,12,13,18,20,29]
private noncomputable def box532 : List (Fin 30) := [3,9,10,12,16,23,29]
private noncomputable def box533 : List (Fin 30) := [5,9,10,12,17,23,27]
private noncomputable def box534 : List (Fin 30) := [6,8,10,12,17,23,27]
private noncomputable def box535 : List (Fin 30) := [3,8,11,16,18,21,27]
private noncomputable def box536 : List (Fin 30) := [3,8,10,17,20,21,27]
private noncomputable def box537 : List (Fin 30) := [3,7,10,16,17,22,28]
private noncomputable def box538 : List (Fin 30) := [3,9,11,13,17,22,28]
private noncomputable def box539 : List (Fin 30) := [6,8,12,13,16,21,27]
private noncomputable def box540 : List (Fin 30) := [3,9,13,15,17,21,27]
private noncomputable def box541 : List (Fin 30) := [4,9,10,13,20,21,27]
private noncomputable def box542 : List (Fin 30) := [2,9,10,12,19,27,28]
private noncomputable def box543 : List (Fin 30) := [2,7,10,12,20,27,28]
private noncomputable def box544 : List (Fin 30) := [3,8,10,12,19,26,27]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(1530,box529),(60,box530),(2940,box14),(4410,box528),(60,box531),(150,box532),(150,box533),(420,box534),(150,box535),(720,box536),(900,box537),(330,box13),(390,box538),(90,box539),(510,box540),(240,box541),(150,box542),(210,box543),(210,box544)] [(90,box37),(30,box0)] 3150
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box545 : List (Fin 30) := [1,3,8,12,20,21,28]
private noncomputable def pos81 := box545 :: pos79
private noncomputable def neg81 := box545 :: neg0
private noncomputable def mask81 := fullMask 1 box545 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box545 ||| a) eq79
private noncomputable def box546 : List (Fin 30) := [6,9,11,14,17,23,25]
private noncomputable def box547 : List (Fin 30) := [5,11,13,14,19,22,24]
private noncomputable def box548 : List (Fin 30) := [2,7,10,18,22,23,27]
private noncomputable def box549 : List (Fin 30) := [2,7,11,16,19,24,27]
private noncomputable def box550 : List (Fin 30) := [5,7,11,14,16,22,27]
private noncomputable def box551 : List (Fin 30) := [5,7,11,16,19,22,25]
private noncomputable def box552 : List (Fin 30) := [5,10,12,15,18,23,24]
private noncomputable def box553 : List (Fin 30) := [5,9,13,14,17,22,25]
private noncomputable def box554 : List (Fin 30) := [5,9,12,14,17,23,25]
private noncomputable def box555 : List (Fin 30) := [5,10,11,15,19,23,24]
private noncomputable def box556 : List (Fin 30) := [5,7,10,13,18,24,26]
private noncomputable def box557 : List (Fin 30) := [2,7,13,17,22,23,26]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(1290,box14),(420,box546),(90,box547),(1650,box545),(120,box548),(540,box549),(480,box321),(180,box13),(90,box128),(60,box550),(60,box551),(30,box552),(360,box553),(450,box554),(300,box555),(30,box556),(150,box557)] [] 1470
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box558 : List (Fin 30) := [1,7,8,11,13,21,28]
private noncomputable def pos83 := box558 :: pos81
private noncomputable def neg83 := box558 :: neg0
private noncomputable def mask83 := fullMask 1 box558 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box558 ||| a) eq81
private noncomputable def box559 : List (Fin 30) := [2,5,15,17,22,23,27]
private noncomputable def box560 : List (Fin 30) := [2,5,17,19,20,23,27]
private noncomputable def box561 : List (Fin 30) := [3,10,13,17,20,23,24]
private noncomputable def box562 : List (Fin 30) := [2,9,12,19,23,24,25]
private noncomputable def box563 : List (Fin 30) := [5,9,12,14,20,22,24]
private noncomputable def box564 : List (Fin 30) := [5,9,10,17,20,23,24]
private noncomputable def box565 : List (Fin 30) := [3,10,12,16,19,22,25]
private noncomputable def box566 : List (Fin 30) := [3,5,11,14,22,24,27]
private noncomputable def box567 : List (Fin 30) := [5,9,13,14,19,22,24]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(420,box14),(540,box558),(120,box559),(90,box560),(120,box561),(90,box562),(120,box13),(30,box563),(60,box564),(210,box565),(90,box566),(30,box567)] [(120,box37)] 420
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box568 : List (Fin 30) := [0,2,5,12,18,26,28]
private noncomputable def pos85 := box568 :: pos83
private noncomputable def neg85 := box568 :: neg0
private noncomputable def mask85 := fullMask 1 box568 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box568 ||| a) eq83
private noncomputable def box569 : List (Fin 30) := [4,9,11,17,19,23,24]
private noncomputable def box570 : List (Fin 30) := [7,10,11,15,17,23,24]
private noncomputable def box571 : List (Fin 30) := [6,8,14,16,17,20,25]
private noncomputable def box572 : List (Fin 30) := [6,9,10,16,17,22,25]
private noncomputable def box573 : List (Fin 30) := [4,8,14,15,21,22,24]
private noncomputable def box574 : List (Fin 30) := [8,10,13,15,19,21,23]
private noncomputable def box575 : List (Fin 30) := [8,9,13,16,19,21,23]
private noncomputable def box576 : List (Fin 30) := [6,8,11,14,21,23,24]
private noncomputable def box577 : List (Fin 30) := [5,8,10,14,19,23,25]
private noncomputable def box578 : List (Fin 30) := [4,10,11,16,18,21,25]
private noncomputable def box579 : List (Fin 30) := [7,10,11,14,16,22,25]
private noncomputable def box580 : List (Fin 30) := [7,9,11,14,17,21,25]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(1680,box568),(360,box569),(30,box570),(90,box571),(300,box572),(390,box573),(120,box574),(120,box575),(60,box576),(60,box577),(90,box578),(240,box579),(60,box580)] [] 840
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box581 : List (Fin 30) := [1,2,10,14,19,23,28]
private noncomputable def pos87 := box581 :: pos85
private noncomputable def neg87 := box581 :: neg0
private noncomputable def mask87 := fullMask 1 box581 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box581 ||| a) eq85
private noncomputable def box582 : List (Fin 30) := [4,7,9,13,17,24,27]
private noncomputable def box583 : List (Fin 30) := [4,7,9,13,21,22,27]
private noncomputable def box584 : List (Fin 30) := [3,9,12,16,19,22,25]
private noncomputable def box585 : List (Fin 30) := [3,8,11,13,17,24,27]
private noncomputable def box586 : List (Fin 30) := [7,8,12,14,17,21,25]
private noncomputable def box587 : List (Fin 30) := [5,8,12,16,20,21,24]
private noncomputable def box588 : List (Fin 30) := [6,9,11,13,20,21,25]
private noncomputable def box589 : List (Fin 30) := [5,8,11,12,17,22,27]
private noncomputable def box590 : List (Fin 30) := [5,7,11,14,20,22,25]
private noncomputable def box591 : List (Fin 30) := [3,7,9,13,20,24,27]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box581),(30,box582),(30,box583),(90,box584),(90,box585),(30,box586),(60,box587),(30,box588),(30,box589),(60,box590),(30,box591)] [] 210
private theorem checked88 : leaf88.checkCount tally 6 475020 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box592 : List (Fin 30) := [2,5,7,11,14,20,27]
private noncomputable def pos89 := box592 :: pos87
private noncomputable def neg89 := box592 :: neg0
private noncomputable def mask89 := fullMask 1 box592 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box592 ||| a) eq87
private noncomputable def box593 : List (Fin 30) := [7,8,10,15,19,23,24]
private noncomputable def box594 : List (Fin 30) := [1,9,10,18,22,23,29]
private noncomputable def box595 : List (Fin 30) := [1,9,13,17,22,23,28]
private noncomputable def box596 : List (Fin 30) := [1,8,13,17,20,24,28]
private noncomputable def box597 : List (Fin 30) := [1,12,13,19,23,24,26]
private noncomputable def box598 : List (Fin 30) := [4,9,12,16,18,22,24]
private noncomputable def box599 : List (Fin 30) := [3,8,12,16,19,23,25]
private noncomputable def box600 : List (Fin 30) := [3,10,12,15,19,22,25]
private noncomputable def box601 : List (Fin 30) := [3,10,12,17,19,21,25]
private noncomputable def box602 : List (Fin 30) := [3,9,10,16,20,24,25]
private noncomputable def leaf90 : SignCertificate.Tree 30 := .leaf [(180,box14),(240,box592),(30,box593),(30,box594),(90,box595),(60,box596),(30,box597),(30,box598),(30,box599),(60,box600),(30,box601),(60,box602),(30,box13)] [] 210
private theorem checked90 : leaf90.checkCount tally 6 475020 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 29 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box603 : List (Fin 30) := [3,7,9,11,13,17,25]
private noncomputable def pos91 := box603 :: pos89
private noncomputable def neg91 := box603 :: neg0
private noncomputable def mask91 := fullMask 1 box603 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box603 ||| a) eq89
private noncomputable def box604 : List (Fin 30) := [1,10,15,17,21,23,27]
private noncomputable def box605 : List (Fin 30) := [1,5,14,20,23,24,28]
private noncomputable def box606 : List (Fin 30) := [2,5,12,14,21,24,28]
private noncomputable def box607 : List (Fin 30) := [2,5,14,18,20,22,28]
private noncomputable def box608 : List (Fin 30) := [2,5,12,16,21,23,28]
private noncomputable def box609 : List (Fin 30) := [1,8,12,16,22,24,28]
private noncomputable def box610 : List (Fin 30) := [5,8,10,16,20,22,24]
private noncomputable def box611 : List (Fin 30) := [2,8,10,16,21,23,27]
private noncomputable def box612 : List (Fin 30) := [1,10,14,19,20,23,27]
private noncomputable def box613 : List (Fin 30) := [2,7,11,18,21,22,27]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box604),(210,box603),(30,box605),(60,box606),(30,box607),(30,box608),(60,box609),(60,box610),(30,box611),(90,box612),(60,box613)] [] 210
private theorem checked92 : leaf92.checkCount tally 6 475020 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box614 : List (Fin 30) := [1,2,9,11,21,25,28]
private noncomputable def pos93 := box614 :: pos91
private noncomputable def neg93 := box614 :: neg0
private noncomputable def mask93 := fullMask 1 box614 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box614 ||| a) eq91
private noncomputable def box615 : List (Fin 30) := [5,8,10,14,17,20,27]
private noncomputable def box616 : List (Fin 30) := [3,7,8,16,19,24,27]
private noncomputable def box617 : List (Fin 30) := [5,8,14,16,20,21,23]
private noncomputable def box618 : List (Fin 30) := [5,8,13,16,19,22,23]
private noncomputable def box619 : List (Fin 30) := [3,7,11,14,17,23,27]
private noncomputable def box620 : List (Fin 30) := [5,9,12,13,20,22,24]
private noncomputable def box621 : List (Fin 30) := [5,9,10,15,19,22,24]
private noncomputable def box622 : List (Fin 30) := [3,9,13,17,19,22,24]
private noncomputable def box623 : List (Fin 30) := [3,10,12,14,19,20,27]
private noncomputable def box624 : List (Fin 30) := [6,8,12,16,19,20,24]
private noncomputable def box625 : List (Fin 30) := [3,10,14,15,20,22,24]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(630,box14),(630,box614),(150,box615),(60,box616),(30,box617),(210,box618),(390,box619),(180,box620),(60,box621),(90,box622),(30,box623),(180,box624),(60,box625)] [] 630
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box626 : List (Fin 30) := [2,9,11,13,16,19,22]
private noncomputable def pos95 := box626 :: pos93
private noncomputable def neg95 := box626 :: neg0
private noncomputable def mask95 : Nat := unionDigits% 30 1 1 mask79 [1,3,8,12,20,21,28] [1,7,8,11,13,21,28] [0,2,5,12,18,26,28] [1,2,10,14,19,23,28] [2,5,7,11,14,20,27] [3,7,9,11,13,17,25] [1,2,9,11,21,25,28] [2,9,11,13,16,19,22]
private theorem cached95 : fullMask 1 box626 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box626 ||| a) eq93).trans cached95
private noncomputable def box627 : List (Fin 30) := [1,6,12,17,23,24,28]
private noncomputable def box628 : List (Fin 30) := [1,6,12,19,23,25,27]
private noncomputable def box629 : List (Fin 30) := [1,5,10,17,24,26,28]
private noncomputable def box630 : List (Fin 30) := [3,7,8,14,21,24,27]
private noncomputable def box631 : List (Fin 30) := [1,5,12,20,21,25,28]
private noncomputable def box632 : List (Fin 30) := [4,5,8,12,21,25,28]
private noncomputable def box633 : List (Fin 30) := [1,8,10,16,22,25,28]
private noncomputable def box634 : List (Fin 30) := [3,8,10,16,20,23,25]
private noncomputable def box635 : List (Fin 30) := [4,7,10,14,20,23,25]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(30,box627),(30,box628),(270,box626),(210,box14),(60,box629),(120,box630),(60,box631),(30,box632),(30,box633),(30,box634),(30,box635)] [] 210
private theorem checked96 : leaf96.checkCount tally 6 475020 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box636 : List (Fin 30) := [1,4,7,11,15,21,29]
private noncomputable def pos97 := box636 :: pos95
private noncomputable def neg97 := box636 :: neg0
private noncomputable def mask97 := fullMask 1 box636 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box636 ||| a) eq95
private noncomputable def box637 : List (Fin 30) := [3,5,9,16,18,23,28]
private noncomputable def box638 : List (Fin 30) := [5,8,10,14,21,22,24]
private noncomputable def box639 : List (Fin 30) := [3,8,9,12,17,24,28]
private noncomputable def box640 : List (Fin 30) := [2,9,12,16,18,23,26]
private noncomputable def box641 : List (Fin 30) := [3,6,9,17,19,24,26]
private noncomputable def box642 : List (Fin 30) := [2,8,11,14,19,22,28]
private noncomputable def box643 : List (Fin 30) := [2,5,10,16,19,24,28]
private noncomputable def box644 : List (Fin 30) := [3,5,12,16,20,23,26]
private noncomputable def box645 : List (Fin 30) := [3,7,11,14,18,23,26]
private noncomputable def box646 : List (Fin 30) := [3,9,10,14,18,23,26]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(30,box637),(210,box636),(210,box13),(60,box638),(30,box639),(60,box640),(30,box641),(60,box642),(90,box643),(30,box644),(30,box645),(60,box646)] [] 210
private theorem checked98 : leaf98.checkCount tally 6 475020 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box647 : List (Fin 30) := [1,8,11,16,19,21,25]
private noncomputable def pos99 := box647 :: pos97
private noncomputable def neg99 := box647 :: neg0
private noncomputable def mask99 := fullMask 1 box647 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box647 ||| a) eq97
private noncomputable def box648 : List (Fin 30) := [3,8,10,13,18,22,27]
private noncomputable def box649 : List (Fin 30) := [2,7,10,14,17,24,28]
private noncomputable def box650 : List (Fin 30) := [2,7,10,14,22,23,27]
private noncomputable def box651 : List (Fin 30) := [3,8,11,13,17,22,27]
private noncomputable def box652 : List (Fin 30) := [5,9,12,13,17,23,24]
private noncomputable def box653 : List (Fin 30) := [3,5,12,14,20,22,27]
private noncomputable def box654 : List (Fin 30) := [2,5,9,19,20,23,28]
private noncomputable def box655 : List (Fin 30) := [2,7,11,13,20,24,27]
private noncomputable def box656 : List (Fin 30) := [3,5,10,12,19,24,28]
private noncomputable def box657 : List (Fin 30) := [3,5,9,13,21,23,28]
private noncomputable def box658 : List (Fin 30) := [3,7,9,13,17,23,28]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box647),(30,box648),(90,box649),(60,box650),(30,box651),(60,box652),(60,box653),(30,box654),(30,box655),(30,box656),(30,box657),(30,box658)] [] 210
private theorem checked100 : leaf100.checkCount tally 6 475020 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box659 : List (Fin 30) := [3,5,8,13,19,21,25]
private noncomputable def pos101 := box659 :: pos99
private noncomputable def neg101 := box659 :: neg0
private noncomputable def mask101 := fullMask 1 box659 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box659 ||| a) eq99
private noncomputable def box660 : List (Fin 30) := [6,9,11,14,17,22,23]
private noncomputable def box661 : List (Fin 30) := [2,7,10,15,17,23,28]
private noncomputable def box662 : List (Fin 30) := [1,10,11,17,21,24,27]
private noncomputable def box663 : List (Fin 30) := [1,9,12,15,22,24,27]
private noncomputable def box664 : List (Fin 30) := [2,9,12,14,16,24,27]
private noncomputable def box665 : List (Fin 30) := [2,7,10,14,20,23,27]
private noncomputable def box666 : List (Fin 30) := [8,9,11,12,17,22,24]
private noncomputable def box667 : List (Fin 30) := [1,10,12,16,20,23,28]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box660),(30,box661),(210,box659),(60,box662),(30,box663),(60,box209),(30,box664),(90,box665),(60,box153),(30,box666),(60,box667)] [] 210
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box668 : List (Fin 30) := [3,8,12,14,16,20,24]
private noncomputable def pos103 := box668 :: pos101
private noncomputable def neg103 := box668 :: neg0
private noncomputable def mask103 := fullMask 1 box668 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box668 ||| a) eq101
private noncomputable def box669 : List (Fin 30) := [7,10,12,13,18,19,23]
private noncomputable def box670 : List (Fin 30) := [7,9,10,14,17,21,23]
private noncomputable def box671 : List (Fin 30) := [1,5,10,12,21,25,29]
private noncomputable def box672 : List (Fin 30) := [1,5,9,17,21,25,28]
private noncomputable def box673 : List (Fin 30) := [3,8,10,13,19,22,26]
private noncomputable def box674 : List (Fin 30) := [2,5,11,17,20,22,27]
private noncomputable def box675 : List (Fin 30) := [2,5,10,15,18,23,28]
private noncomputable def box676 : List (Fin 30) := [2,7,11,13,19,23,27]
private noncomputable def box677 : List (Fin 30) := [2,10,11,13,19,22,27]
private noncomputable def box678 : List (Fin 30) := [2,9,10,11,21,23,28]
private noncomputable def box679 : List (Fin 30) := [3,7,11,18,21,22,24]
private noncomputable def box680 : List (Fin 30) := [4,7,10,13,19,22,25]
private noncomputable def box681 : List (Fin 30) := [6,7,10,13,18,22,24]
private noncomputable def box682 : List (Fin 30) := [1,8,11,20,21,22,28]
private noncomputable def box683 : List (Fin 30) := [1,9,10,20,22,23,27]
private noncomputable def box684 : List (Fin 30) := [3,9,10,17,18,22,25]
private noncomputable def box685 : List (Fin 30) := [1,7,10,16,20,22,29]
private noncomputable def box686 : List (Fin 30) := [2,7,10,15,19,22,27]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(300,box669),(600,box670),(210,box671),(5790,box672),(360,box13),(6780,box14),(6630,box668),(360,box673),(720,box674),(30,box675),(4200,box676),(780,box677),(1170,box678),(120,box679),(750,box680),(390,box681),(150,box682),(840,box683),(30,box684),(150,box685),(240,box686)] [] 7140
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box687 : List (Fin 30) := [1,9,12,13,22,23,27]
private noncomputable def box688 : List (Fin 30) := [1,9,11,14,20,22,28]
private noncomputable def box689 : List (Fin 30) := [2,8,12,16,19,22,25]
private noncomputable def box690 : List (Fin 30) := [3,4,7,15,17,22,29]
private noncomputable def box691 : List (Fin 30) := [4,5,7,17,20,22,26]
private noncomputable def box692 : List (Fin 30) := [0,6,13,20,22,25,27]
private noncomputable def box693 : List (Fin 30) := [2,5,9,14,21,24,26]
private noncomputable def box694 : List (Fin 30) := [2,3,11,15,21,23,28]
private noncomputable def box695 : List (Fin 30) := [2,3,8,15,23,24,28]
private noncomputable def box696 : List (Fin 30) := [1,7,10,13,19,24,28]
private noncomputable def box697 : List (Fin 30) := [5,7,11,12,18,21,24]
private noncomputable def box698 : List (Fin 30) := [1,5,8,13,20,24,29]
private noncomputable def box699 : List (Fin 30) := [7,8,11,13,17,19,23]
private noncomputable def box700 : List (Fin 30) := [4,8,12,13,18,21,24]
private noncomputable def box701 : List (Fin 30) := [5,9,10,12,17,19,25]
private noncomputable def box702 : List (Fin 30) := [5,6,9,10,16,22,27]
private noncomputable def box703 : List (Fin 30) := [3,7,8,14,20,21,27]
private noncomputable def box704 : List (Fin 30) := [1,3,15,17,20,25,27]
private noncomputable def box705 : List (Fin 30) := [1,3,14,18,20,25,27]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(14970,box687),(19980,box688),(11520,box689),(11100,box690),(270,box691),(13290,box13),(1440,box692),(21810,box693),(16710,box694),(13380,box695),(13350,box696),(5460,box697),(3630,box698),(48690,box14),(18360,box699),(5790,box700),(25680,box701),(4140,box702),(10740,box703),(8010,box704),(3480,box705)] [] 63420
private theorem checked105 : leaf105.checkCount tally 6 475020 mask103 pos103 neg0 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq103 checked105
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg0 := SignCertificate.splitExcludes box668 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg0 := SignCertificate.splitExcludes box659 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos97 neg0 := SignCertificate.splitExcludes box647 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg0 := SignCertificate.splitExcludes box636 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg0 := SignCertificate.splitExcludes box626 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg0 := SignCertificate.splitExcludes box614 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos89 neg0 := SignCertificate.splitExcludes box603 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg0 := SignCertificate.splitExcludes box592 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg0 := SignCertificate.splitExcludes box581 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg0 := SignCertificate.splitExcludes box568 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg0 := SignCertificate.splitExcludes box558 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg0 := SignCertificate.splitExcludes box545 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg0 := SignCertificate.splitExcludes box528 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos75 neg0 := SignCertificate.splitExcludes box520 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 29 6 pos73 neg0 := SignCertificate.splitExcludes box509 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 29 6 pos7 neg0 := SignCertificate.splitExcludes box497 (by decide) ok75 ok74
private theorem ok7 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box37 (by decide) ok73 ok8
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box31 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box21 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box15 (by decide) ok3 ok2
private noncomputable def box706 : List (Fin 30) := [0,3,9,11,22,26,29]
private noncomputable def pos106 := box706 :: pos0
private noncomputable def neg106 := box706 :: seedNeg
private noncomputable def mask106 := fullMask 1 box706 ||| mask0
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box706 ||| a) eq0
private noncomputable def box707 : List (Fin 30) := [1,2,12,14,18,23,25]
private noncomputable def pos107 := box707 :: pos0
private noncomputable def neg107 := box707 :: neg106
private noncomputable def mask107 := fullMask 1 box707 ||| mask0
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box707 ||| a) eq0
private noncomputable def box708 : List (Fin 30) := [5,6,10,15,17,24,27]
private noncomputable def box709 : List (Fin 30) := [5,8,10,16,19,20,27]
private noncomputable def box710 : List (Fin 30) := [5,7,12,15,18,20,27]
private noncomputable def box711 : List (Fin 30) := [5,7,10,15,18,21,27]
private noncomputable def box712 : List (Fin 30) := [6,8,15,16,20,21,24]
private noncomputable def box713 : List (Fin 30) := [5,8,10,15,17,20,28]
private noncomputable def box714 : List (Fin 30) := [4,7,10,16,17,21,28]
private noncomputable def box715 : List (Fin 30) := [5,6,8,13,20,24,28]
private noncomputable def box716 : List (Fin 30) := [4,7,9,13,19,24,27]
private noncomputable def box717 : List (Fin 30) := [5,7,11,13,19,21,27]
private noncomputable def box718 : List (Fin 30) := [4,6,11,17,19,21,27]
private noncomputable def box719 : List (Fin 30) := [5,8,13,16,19,23,24]
private noncomputable def box720 : List (Fin 30) := [4,6,8,15,19,22,29]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(510,box706),(690,box707),(120,box13),(60,box708),(30,box709),(60,box710),(60,box711),(120,box712),(150,box713),(330,box714),(150,box715),(120,box716),(60,box717),(60,box718),(60,box719),(120,box720)] [] 630
private theorem checked108 : leaf108.checkCount tally 6 475020 mask0 pos0 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos0 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq0 checked108
private noncomputable def box721 : List (Fin 30) := [4,7,8,13,15,18,21]
private noncomputable def pos109 := box721 :: pos107
private noncomputable def neg109 := box721 :: neg106
private noncomputable def mask109 := fullMask 1 box721 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box721 ||| a) eq107
private noncomputable def box722 : List (Fin 30) := [2,5,10,19,20,25,28]
private noncomputable def box723 : List (Fin 30) := [2,6,12,18,19,25,27]
private noncomputable def box724 : List (Fin 30) := [2,6,10,16,20,24,28]
private noncomputable def box725 : List (Fin 30) := [2,5,13,19,22,24,27]
private noncomputable def box726 : List (Fin 30) := [2,5,12,17,20,24,28]
private noncomputable def box727 : List (Fin 30) := [2,5,14,18,19,24,28]
private noncomputable def box728 : List (Fin 30) := [1,9,12,17,22,24,28]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(420,box706),(540,box721),(30,box722),(90,box723),(300,box13),(30,box724),(30,box725),(210,box726),(30,box727),(120,box728)] [] 420
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box729 : List (Fin 30) := [2,6,8,13,16,20,24]
private noncomputable def pos111 := box729 :: pos109
private noncomputable def neg111 := box729 :: neg106
private noncomputable def mask111 := fullMask 1 box729 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box729 ||| a) eq109
private noncomputable def box730 : List (Fin 30) := [1,5,15,18,23,25,28]
private noncomputable def box731 : List (Fin 30) := [1,5,12,18,23,27,28]
private noncomputable def box732 : List (Fin 30) := [1,10,11,17,19,27,28]
private noncomputable def box733 : List (Fin 30) := [1,9,13,15,19,27,28]
private noncomputable def box734 : List (Fin 30) := [4,5,13,17,19,22,27]
private noncomputable def box735 : List (Fin 30) := [1,11,15,18,19,23,28]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(210,box706),(30,box711),(390,box729),(30,box730),(60,box731),(30,box732),(30,box733),(60,box734),(60,box735)] [] 210
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box736 : List (Fin 30) := [1,6,12,15,17,18,25]
private noncomputable def pos113 := box736 :: pos111
private noncomputable def neg113 := box736 :: neg106
private noncomputable def mask113 := fullMask 1 box736 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box736 ||| a) eq111
private noncomputable def box737 : List (Fin 30) := [4,7,8,14,19,23,28]
private noncomputable def box738 : List (Fin 30) := [4,5,9,14,21,23,28]
private noncomputable def box739 : List (Fin 30) := [4,5,10,14,21,24,27]
private noncomputable def box740 : List (Fin 30) := [3,5,9,14,21,24,28]
private noncomputable def box741 : List (Fin 30) := [5,7,8,13,20,23,28]
private noncomputable def box742 : List (Fin 30) := [4,8,12,19,20,23,24]
private noncomputable def box743 : List (Fin 30) := [5,8,13,15,20,23,24]
private noncomputable def box744 : List (Fin 30) := [4,5,8,15,21,24,28]
private noncomputable def box745 : List (Fin 30) := [2,7,10,15,21,24,27]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(210,box706),(330,box736),(30,box737),(30,box738),(60,box739),(30,box740),(30,box741),(30,box742),(30,box743),(30,box744),(60,box97),(30,box745)] [] 210
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box746 : List (Fin 30) := [0,6,10,17,19,21,29]
private noncomputable def pos115 := box746 :: pos113
private noncomputable def neg115 := box746 :: neg106
private noncomputable def mask115 := fullMask 1 box746 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box746 ||| a) eq113
private noncomputable def box747 : List (Fin 30) := [1,4,8,11,14,24,28]
private noncomputable def pos116 := box747 :: pos113
private noncomputable def neg116 := box747 :: neg115
private noncomputable def mask116 := fullMask 1 box747 ||| mask113
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box747 ||| a) eq113
private noncomputable def box748 : List (Fin 30) := [2,7,15,17,18,23,27]
private noncomputable def box749 : List (Fin 30) := [4,5,10,17,19,23,27]
private noncomputable def box750 : List (Fin 30) := [3,7,12,15,20,22,26]
private noncomputable def box751 : List (Fin 30) := [3,5,13,16,19,23,27]
private noncomputable def box752 : List (Fin 30) := [3,9,12,16,20,22,25]
private noncomputable def box753 : List (Fin 30) := [3,9,13,16,19,22,25]
private noncomputable def box754 : List (Fin 30) := [5,8,10,16,18,21,26]
private noncomputable def box755 : List (Fin 30) := [5,6,10,15,18,22,27]
private noncomputable def box756 : List (Fin 30) := [2,7,13,18,20,23,26]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(60,box748),(30,box706),(30,box749),(270,box747),(60,box13),(120,box746),(60,box750),(30,box751),(60,box752),(30,box753),(30,box754),(30,box755),(90,box756)] [] 210
private theorem checked117 : leaf117.checkCount tally 6 475020 mask113 pos113 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos113 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq113 checked117
private noncomputable def box757 : List (Fin 30) := [1,4,6,12,20,22,27]
private noncomputable def pos118 := box757 :: pos116
private noncomputable def neg118 := box757 :: neg115
private noncomputable def mask118 := fullMask 1 box757 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box757 ||| a) eq116
private noncomputable def box758 : List (Fin 30) := [2,8,9,15,18,25,28]
private noncomputable def box759 : List (Fin 30) := [2,7,10,15,18,24,28]
private noncomputable def box760 : List (Fin 30) := [2,9,14,16,18,24,26]
private noncomputable def box761 : List (Fin 30) := [2,8,13,15,19,25,26]
private noncomputable def box762 : List (Fin 30) := [3,7,15,16,19,23,25]
private noncomputable def box763 : List (Fin 30) := [3,9,13,15,18,24,25]
private noncomputable def box764 : List (Fin 30) := [3,8,11,14,16,23,28]
private noncomputable def box765 : List (Fin 30) := [5,8,11,14,16,24,26]
private noncomputable def box766 : List (Fin 30) := [5,10,13,14,16,19,28]
private noncomputable def box767 : List (Fin 30) := [5,9,12,15,16,19,28]
private noncomputable def box768 : List (Fin 30) := [3,5,12,14,17,25,28]
private noncomputable def box769 : List (Fin 30) := [5,8,11,15,17,21,26]
private noncomputable def box770 : List (Fin 30) := [2,5,13,16,18,25,28]
private noncomputable def box771 : List (Fin 30) := [5,10,13,15,16,23,25]
private noncomputable def box772 : List (Fin 30) := [2,5,14,15,19,24,28]
private noncomputable def box773 : List (Fin 30) := [2,7,11,15,17,25,28]
private noncomputable def box774 : List (Fin 30) := [5,8,11,14,18,23,25]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(180,box758),(1980,box706),(930,box759),(7290,box757),(3900,box746),(1770,box760),(330,box761),(750,box762),(1920,box763),(750,box764),(1230,box765),(840,box766),(30,box767),(480,box768),(570,box769),(300,box770),(210,box771),(30,box772),(930,box773),(780,box774)] [] 5880
private theorem checked119 : leaf119.checkCount tally 6 475020 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box775 : List (Fin 30) := [1,5,8,14,18,21,26]
private noncomputable def pos120 := box775 :: pos118
private noncomputable def neg120 := box775 :: neg115
private noncomputable def mask120 : Nat := unionDigits% 30 1 1 seedMask [0,4,6,15,18,26,29] [1,2,12,14,18,23,25] [4,7,8,13,15,18,21] [2,6,8,13,16,20,24] [1,6,12,15,17,18,25] [1,4,8,11,14,24,28] [1,4,6,12,20,22,27] [1,5,8,14,18,21,26]
private theorem cached120 : fullMask 1 box775 ||| mask118 = mask120 := by decide +kernel
private theorem eq120 : fullUnion 1 pos120 = mask120 := (congrArg (fun a => fullMask 1 box775 ||| a) eq118).trans cached120
private noncomputable def box776 : List (Fin 30) := [3,7,14,16,20,22,25]
private noncomputable def box777 : List (Fin 30) := [3,7,12,17,19,24,25]
private noncomputable def box778 : List (Fin 30) := [4,12,13,16,18,20,25]
private noncomputable def box779 : List (Fin 30) := [4,7,10,13,16,23,28]
private noncomputable def box780 : List (Fin 30) := [2,4,12,17,20,23,29]
private noncomputable def box781 : List (Fin 30) := [3,6,11,15,16,24,28]
private noncomputable def box782 : List (Fin 30) := [4,8,12,16,17,23,25]
private noncomputable def box783 : List (Fin 30) := [4,8,12,15,17,24,25]
private noncomputable def box784 : List (Fin 30) := [2,7,11,13,19,24,28]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(120,box706),(300,box775),(30,box776),(30,box777),(30,box778),(60,box779),(30,box780),(60,box746),(30,box781),(30,box782),(60,box783),(90,box784),(30,box13)] [] 210
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box785 : List (Fin 30) := [2,4,8,12,16,22,26]
private noncomputable def pos122 := box785 :: pos120
private noncomputable def neg122 := box785 :: neg115
private noncomputable def mask122 := fullMask 1 box785 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box785 ||| a) eq120
private noncomputable def box786 : List (Fin 30) := [1,8,13,15,20,25,28]
private noncomputable def box787 : List (Fin 30) := [1,7,11,15,21,24,29]
private noncomputable def box788 : List (Fin 30) := [1,10,11,18,20,24,28]
private noncomputable def box789 : List (Fin 30) := [5,7,11,14,18,24,25]
private noncomputable def box790 : List (Fin 30) := [1,10,13,15,20,24,28]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(420,box785),(60,box786),(120,box746),(90,box13),(90,box787),(30,box788),(60,box789),(30,box790)] [] 210
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box791 : List (Fin 30) := [1,7,12,15,18,20,23]
private noncomputable def pos124 := box791 :: pos122
private noncomputable def neg124 := box791 :: neg115
private noncomputable def mask124 := fullMask 1 box791 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box791 ||| a) eq122
private noncomputable def box792 : List (Fin 30) := [4,6,9,14,16,25,28]
private noncomputable def box793 : List (Fin 30) := [4,6,10,13,17,23,28]
private noncomputable def box794 : List (Fin 30) := [5,6,8,14,17,25,28]
private noncomputable def box795 : List (Fin 30) := [4,5,9,14,21,25,27]
private noncomputable def box796 : List (Fin 30) := [2,5,14,17,19,25,27]
private noncomputable def box797 : List (Fin 30) := [4,5,8,16,21,26,27]
private noncomputable def box798 : List (Fin 30) := [2,6,10,14,18,27,28]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(210,box706),(330,box791),(30,box792),(90,box793),(60,box794),(60,box795),(60,box796),(30,box797),(30,box798)] [] 210
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box799 : List (Fin 30) := [3,5,10,12,15,18,24]
private noncomputable def pos126 := box799 :: pos124
private noncomputable def neg126 := box799 :: neg115
private noncomputable def mask126 := fullMask 1 box799 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box799 ||| a) eq124
private noncomputable def box800 : List (Fin 30) := [2,7,12,17,21,23,26]
private noncomputable def box801 : List (Fin 30) := [1,7,12,17,19,26,28]
private noncomputable def box802 : List (Fin 30) := [2,6,8,17,20,25,28]
private noncomputable def box803 : List (Fin 30) := [2,7,8,17,19,23,29]
private noncomputable def box804 : List (Fin 30) := [1,9,12,16,22,23,28]
private noncomputable def box805 : List (Fin 30) := [2,7,9,16,20,23,28]
private noncomputable def box806 : List (Fin 30) := [1,8,13,18,20,23,28]
private noncomputable def box807 : List (Fin 30) := [2,8,14,17,18,22,27]
private noncomputable def box808 : List (Fin 30) := [1,7,13,14,21,26,28]
private noncomputable def box809 : List (Fin 30) := [4,7,8,14,21,23,27]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(270,box800),(30,box801),(1050,box706),(1710,box799),(360,box802),(150,box803),(270,box746),(60,box804),(360,box805),(870,box13),(450,box806),(330,box807),(210,box808),(180,box809)] [] 1470
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box810 : List (Fin 30) := [1,2,5,9,20,27,28]
private noncomputable def pos128 := box810 :: pos126
private noncomputable def neg128 := box810 :: neg115
private noncomputable def mask128 := fullMask 1 box810 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box810 ||| a) eq126
private noncomputable def box811 : List (Fin 30) := [6,7,12,14,21,23,24]
private noncomputable def box812 : List (Fin 30) := [6,8,11,13,18,22,25]
private noncomputable def box813 : List (Fin 30) := [3,8,12,15,18,22,26]
private noncomputable def box814 : List (Fin 30) := [3,11,13,16,19,22,24]
private noncomputable def box815 : List (Fin 30) := [4,8,12,15,17,23,25]
private noncomputable def box816 : List (Fin 30) := [4,7,13,14,18,24,25]
private noncomputable def box817 : List (Fin 30) := [4,7,12,16,18,22,25]
private noncomputable def box818 : List (Fin 30) := [7,12,14,15,16,21,24]
private noncomputable def box819 : List (Fin 30) := [4,7,10,14,19,22,26]
private noncomputable def box820 : List (Fin 30) := [5,8,11,14,16,22,26]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(150,box706),(420,box810),(30,box811),(30,box812),(270,box746),(150,box813),(120,box814),(150,box815),(150,box816),(90,box817),(120,box818),(30,box819),(90,box820)] [] 420
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box821 : List (Fin 30) := [2,8,10,15,16,18,21]
private noncomputable def pos130 := box821 :: pos128
private noncomputable def neg130 := box821 :: neg115
private noncomputable def mask130 := fullMask 1 box821 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box821 ||| a) eq128
private noncomputable def box822 : List (Fin 30) := [1,6,11,17,23,24,28]
private noncomputable def box823 : List (Fin 30) := [4,7,12,14,18,20,27]
private noncomputable def box824 : List (Fin 30) := [4,6,7,12,22,25,28]
private noncomputable def box825 : List (Fin 30) := [5,6,13,14,19,23,25]
private noncomputable def box826 : List (Fin 30) := [4,7,11,12,19,24,26]
private noncomputable def box827 : List (Fin 30) := [3,5,12,14,19,24,27]
private noncomputable def box828 : List (Fin 30) := [1,5,14,17,23,24,28]
private noncomputable def box829 : List (Fin 30) := [1,5,13,18,22,24,28]
private noncomputable def box830 : List (Fin 30) := [4,5,9,14,19,23,28]
private noncomputable def box831 : List (Fin 30) := [4,5,7,13,20,24,29]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(30,box822),(180,box706),(210,box821),(60,box823),(120,box13),(60,box824),(30,box825),(30,box826),(30,box827),(60,box828),(30,box829),(30,box830),(30,box831)] [] 210
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box832 : List (Fin 30) := [1,4,9,15,16,23,27]
private noncomputable def pos132 := box832 :: pos130
private noncomputable def neg132 := box832 :: neg115
private noncomputable def mask132 := fullMask 1 box832 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box832 ||| a) eq130
private noncomputable def box833 : List (Fin 30) := [3,8,12,17,20,21,25]
private noncomputable def box834 : List (Fin 30) := [2,8,13,14,20,24,26]
private noncomputable def box835 : List (Fin 30) := [3,5,8,14,21,24,28]
private noncomputable def box836 : List (Fin 30) := [3,5,7,16,20,25,28]
private noncomputable def box837 : List (Fin 30) := [5,7,12,14,17,21,26]
private noncomputable def box838 : List (Fin 30) := [5,7,11,14,19,22,25]
private noncomputable def box839 : List (Fin 30) := [5,7,12,18,19,20,25]
private noncomputable def box840 : List (Fin 30) := [2,7,13,18,20,22,26]
private noncomputable def box841 : List (Fin 30) := [3,5,11,13,18,24,28]
private noncomputable def box842 : List (Fin 30) := [2,7,11,12,20,24,28]
private noncomputable def box843 : List (Fin 30) := [3,7,11,13,18,21,28]
private noncomputable def box844 : List (Fin 30) := [3,6,8,13,19,25,28]
private noncomputable def box845 : List (Fin 30) := [2,6,8,14,21,25,28]
private noncomputable def box846 : List (Fin 30) := [3,6,8,14,20,23,28]
private noncomputable def box847 : List (Fin 30) := [5,8,12,13,18,22,25]
private noncomputable def box848 : List (Fin 30) := [3,7,11,14,18,24,26]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(3630,box706),(10440,box832),(5400,box746),(210,box833),(2550,box834),(390,box835),(120,box836),(210,box837),(1590,box838),(1890,box839),(1290,box840),(1170,box841),(1770,box842),(810,box843),(420,box844),(2010,box845),(930,box846),(2520,box847),(1350,box848),(270,box13)] [(270,box0)] 9030
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box849 : List (Fin 30) := [1,2,8,14,21,24,28]
private noncomputable def pos134 := box849 :: pos132
private noncomputable def neg134 := box849 :: neg115
private noncomputable def mask134 := fullMask 1 box849 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box849 ||| a) eq132
private noncomputable def box850 : List (Fin 30) := [6,7,11,15,18,19,27]
private noncomputable def box851 : List (Fin 30) := [5,9,13,16,18,19,25]
private noncomputable def box852 : List (Fin 30) := [4,9,12,16,18,20,25]
private noncomputable def box853 : List (Fin 30) := [4,7,11,15,18,23,25]
private noncomputable def box854 : List (Fin 30) := [5,6,10,13,18,22,27]
private noncomputable def box855 : List (Fin 30) := [4,7,10,14,16,23,27]
private noncomputable def box856 : List (Fin 30) := [5,7,10,16,19,20,26]
private noncomputable def box857 : List (Fin 30) := [5,6,10,13,16,20,29]
private noncomputable def box858 : List (Fin 30) := [3,6,11,13,19,23,27]
private noncomputable def box859 : List (Fin 30) := [3,6,12,13,17,25,27]
private noncomputable def box860 : List (Fin 30) := [3,5,14,15,18,23,27]
private noncomputable def box861 : List (Fin 30) := [4,6,10,15,19,22,26]
private noncomputable def box862 : List (Fin 30) := [5,7,12,13,17,20,27]
private noncomputable def box863 : List (Fin 30) := [5,10,12,14,17,20,25]
private noncomputable def box864 : List (Fin 30) := [5,7,12,16,17,20,26]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(6390,box706),(10920,box849),(60,box850),(2220,box851),(3960,box746),(3510,box852),(3270,box853),(390,box854),(1830,box855),(150,box856),(570,box857),(2220,box858),(840,box859),(1470,box860),(570,box13),(2310,box861),(3540,box862),(510,box863),(2070,box864)] [] 10920
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box865 : List (Fin 30) := [2,5,7,12,15,21,28]
private noncomputable def pos136 := box865 :: pos134
private noncomputable def neg136 := box865 :: neg115
private noncomputable def mask136 : Nat := unionDigits% 30 1 1 mask120 [2,4,8,12,16,22,26] [1,7,12,15,18,20,23] [3,5,10,12,15,18,24] [1,2,5,9,20,27,28] [2,8,10,15,16,18,21] [1,4,9,15,16,23,27] [1,2,8,14,21,24,28] [2,5,7,12,15,21,28]
private theorem cached136 : fullMask 1 box865 ||| mask134 = mask136 := by decide +kernel
private theorem eq136 : fullUnion 1 pos136 = mask136 := (congrArg (fun a => fullMask 1 box865 ||| a) eq134).trans cached136
private noncomputable def box866 : List (Fin 30) := [1,8,13,17,19,25,27]
private noncomputable def box867 : List (Fin 30) := [4,7,10,18,20,23,24]
private noncomputable def box868 : List (Fin 30) := [4,9,12,14,18,23,24]
private noncomputable def box869 : List (Fin 30) := [4,9,14,17,18,20,24]
private noncomputable def box870 : List (Fin 30) := [3,6,10,16,19,23,26]
private noncomputable def box871 : List (Fin 30) := [3,8,10,14,19,22,26]
private noncomputable def box872 : List (Fin 30) := [4,8,11,16,18,23,24]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(150,box706),(210,box865),(120,box13),(90,box866),(30,box867),(60,box868),(60,box869),(30,box870),(30,box871),(60,box872),(60,box746)] [] 210
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box873 : List (Fin 30) := [1,4,7,10,18,22,29]
private noncomputable def pos138 := box873 :: pos136
private noncomputable def neg138 := box873 :: neg115
private noncomputable def mask138 := fullMask 1 box873 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box873 ||| a) eq136
private noncomputable def box874 : List (Fin 30) := [2,8,12,17,18,23,26]
private noncomputable def box875 : List (Fin 30) := [2,8,9,15,17,25,28]
private noncomputable def box876 : List (Fin 30) := [2,8,12,15,17,22,28]
private noncomputable def box877 : List (Fin 30) := [3,5,12,15,19,24,26]
private noncomputable def box878 : List (Fin 30) := [3,5,11,14,17,24,28]
private noncomputable def box879 : List (Fin 30) := [2,5,12,14,19,24,28]
private noncomputable def box880 : List (Fin 30) := [2,8,10,14,17,24,28]
private noncomputable def box881 : List (Fin 30) := [5,9,11,14,17,21,24]
private noncomputable def box882 : List (Fin 30) := [2,4,12,17,21,23,28]
private noncomputable def box883 : List (Fin 30) := [3,5,8,15,21,23,28]
private noncomputable def box884 : List (Fin 30) := [3,9,11,13,19,21,26]
private noncomputable def box885 : List (Fin 30) := [3,7,11,15,19,21,26]
private noncomputable def box886 : List (Fin 30) := [2,9,10,15,21,23,26]
private noncomputable def box887 : List (Fin 30) := [3,7,9,15,19,23,26]
private noncomputable def box888 : List (Fin 30) := [2,6,12,15,21,24,26]
private noncomputable def box889 : List (Fin 30) := [4,8,9,12,19,23,26]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(120,box706),(1260,box873),(1260,box13),(120,box874),(60,box875),(390,box876),(120,box877),(180,box878),(390,box879),(30,box880),(420,box881),(60,box882),(150,box883),(240,box884),(180,box885),(90,box886),(270,box887),(120,box888),(60,box889)] [(120,box14)] 1260
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box890 : List (Fin 30) := [4,5,8,13,14,20,27]
private noncomputable def pos140 := box890 :: pos138
private noncomputable def neg140 := box890 :: neg115
private noncomputable def mask140 := fullMask 1 box890 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box890 ||| a) eq138
private noncomputable def box891 : List (Fin 30) := [1,7,12,16,19,24,28]
private noncomputable def box892 : List (Fin 30) := [1,6,12,17,21,23,28]
private noncomputable def box893 : List (Fin 30) := [1,7,10,16,19,25,28]
private noncomputable def box894 : List (Fin 30) := [2,7,15,17,19,22,25]
private noncomputable def box895 : List (Fin 30) := [2,7,10,18,21,24,25]
private noncomputable def box896 : List (Fin 30) := [3,6,10,15,21,23,25]
private noncomputable def box897 : List (Fin 30) := [2,6,9,16,18,24,28]
private noncomputable def box898 : List (Fin 30) := [2,10,12,16,18,23,25]
private noncomputable def box899 : List (Fin 30) := [1,7,11,15,21,24,28]
private noncomputable def box900 : List (Fin 30) := [1,7,15,16,18,24,28]
private noncomputable def box901 : List (Fin 30) := [1,9,15,17,21,22,26]
private noncomputable def box902 : List (Fin 30) := [1,10,14,17,21,24,25]
private noncomputable def box903 : List (Fin 30) := [1,9,11,17,18,24,28]
private noncomputable def box904 : List (Fin 30) := [2,6,12,17,19,23,26]
private noncomputable def box905 : List (Fin 30) := [1,6,14,18,19,23,28]
private noncomputable def box906 : List (Fin 30) := [3,6,12,16,18,23,25]
private noncomputable def box907 : List (Fin 30) := [3,9,12,15,18,22,24]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(600,box706),(840,box890),(180,box891),(90,box892),(30,box893),(240,box746),(180,box894),(90,box895),(150,box896),(90,box897),(300,box898),(180,box899),(180,box900),(60,box901),(30,box902),(60,box903),(180,box904),(30,box905),(60,box906),(30,box907)] [] 840
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box908 : List (Fin 30) := [4,6,8,14,18,21,24]
private noncomputable def pos142 := box908 :: pos140
private noncomputable def neg142 := box908 :: neg115
private noncomputable def mask142 := fullMask 1 box908 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box908 ||| a) eq140
private noncomputable def box909 : List (Fin 30) := [1,7,13,16,20,22,28]
private noncomputable def box910 : List (Fin 30) := [5,7,11,13,16,20,27]
private noncomputable def box911 : List (Fin 30) := [2,7,13,16,17,23,26]
private noncomputable def box912 : List (Fin 30) := [2,5,11,16,19,23,27]
private noncomputable def box913 : List (Fin 30) := [2,8,12,13,16,23,28]
private noncomputable def box914 : List (Fin 30) := [1,9,11,13,17,24,29]
private noncomputable def box915 : List (Fin 30) := [1,9,10,15,16,25,29]
private noncomputable def box916 : List (Fin 30) := [2,9,11,16,17,20,28]
private noncomputable def box917 : List (Fin 30) := [3,9,11,13,16,20,28]
private noncomputable def box918 : List (Fin 30) := [3,7,12,15,17,19,28]
private noncomputable def box919 : List (Fin 30) := [4,7,10,14,16,20,28]
private noncomputable def box920 : List (Fin 30) := [3,10,12,15,17,20,25]
private noncomputable def box921 : List (Fin 30) := [2,10,13,15,17,23,25]
private noncomputable def box922 : List (Fin 30) := [2,7,12,15,17,21,28]
private noncomputable def box923 : List (Fin 30) := [1,7,13,15,20,24,27]
private noncomputable def box924 : List (Fin 30) := [1,6,10,15,20,25,28]
private noncomputable def box925 : List (Fin 30) := [1,4,13,17,20,25,28]
private noncomputable def box926 : List (Fin 30) := [1,5,12,15,20,25,28]
private noncomputable def box927 : List (Fin 30) := [5,8,9,13,17,19,28]
private noncomputable def box928 : List (Fin 30) := [1,7,11,17,19,23,28]
private noncomputable def box929 : List (Fin 30) := [5,7,10,14,17,19,27]
private noncomputable def box930 : List (Fin 30) := [1,10,13,16,18,23,27]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(13320,box706),(270,box13),(13500,box908),(2010,box909),(510,box910),(2010,box911),(1590,box468),(7080,box912),(720,box913),(180,box914),(90,box915),(540,box916),(90,box917),(1020,box918),(180,box919),(900,box920),(3300,box921),(90,box922),(1650,box923),(3300,box924),(1650,box925),(4230,box926),(1110,box927),(390,box928),(2400,box929),(1830,box930),(1740,box746)] [] 15330
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box931 : List (Fin 30) := [3,4,7,13,21,25,28]
private noncomputable def box932 : List (Fin 30) := [1,5,8,16,22,23,29]
private noncomputable def box933 : List (Fin 30) := [1,5,8,15,19,25,29]
private noncomputable def box934 : List (Fin 30) := [4,7,11,12,17,23,25]
private noncomputable def box935 : List (Fin 30) := [2,6,13,15,18,22,26]
private noncomputable def box936 : List (Fin 30) := [2,5,11,14,18,24,27]
private noncomputable def box937 : List (Fin 30) := [2,5,10,15,18,24,27]
private noncomputable def box938 : List (Fin 30) := [2,4,12,15,18,23,28]
private noncomputable def box939 : List (Fin 30) := [1,8,10,14,19,23,28]
private noncomputable def box940 : List (Fin 30) := [3,7,9,13,17,21,28]
private noncomputable def box941 : List (Fin 30) := [2,7,9,13,17,23,28]
private noncomputable def box942 : List (Fin 30) := [1,7,9,14,17,24,29]
private noncomputable def box943 : List (Fin 30) := [3,7,11,16,20,21,24]
private noncomputable def box944 : List (Fin 30) := [1,8,12,16,21,24,25]
private noncomputable def box945 : List (Fin 30) := [4,8,12,14,18,20,24]
private noncomputable def box946 : List (Fin 30) := [1,4,14,19,21,23,27]
private noncomputable def box947 : List (Fin 30) := [1,6,14,16,20,23,26]
private noncomputable def box948 : List (Fin 30) := [3,6,7,15,21,23,27]
private noncomputable def box949 : List (Fin 30) := [1,6,12,16,20,23,27]
private noncomputable def box950 : List (Fin 30) := [2,5,7,15,19,25,28]
private noncomputable def box951 : List (Fin 30) := [3,5,12,16,19,22,25]
private noncomputable def box952 : List (Fin 30) := [1,5,10,15,19,25,28]
private noncomputable def box953 : List (Fin 30) := [1,4,14,17,21,24,27]
private noncomputable def box954 : List (Fin 30) := [4,8,10,13,16,21,26]
private noncomputable def box955 : List (Fin 30) := [3,8,12,14,17,21,25]
private noncomputable def box956 : List (Fin 30) := [2,7,11,16,17,21,27]
private noncomputable def box957 : List (Fin 30) := [4,7,10,13,16,21,27]
private noncomputable def leaf144 : SignCertificate.Tree 30 := .leaf [(390,box931),(5100,box932),(2220,box933),(9150,box13),(5190,box934),(10590,box935),(8190,box936),(3630,box937),(630,box938),(4260,box939),(3180,box940),(16380,box941),(1830,box942),(12240,box746),(29220,box706),(3030,box943),(870,box944),(27570,box945),(420,box946),(1530,box947),(7770,box948),(9330,box949),(6210,box950),(5700,box951),(19560,box952),(5490,box953),(9270,box954),(1320,box955),(4980,box956),(1650,box957)] [] 50610
private theorem checked144 : leaf144.checkCount tally 6 475020 mask142 pos142 neg115 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf144 thresholdOK eq142 checked144
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 neg115 := SignCertificate.splitExcludes box908 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 neg115 := SignCertificate.splitExcludes box890 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 neg115 := SignCertificate.splitExcludes box873 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 neg115 := SignCertificate.splitExcludes box865 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 neg115 := SignCertificate.splitExcludes box849 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 neg115 := SignCertificate.splitExcludes box832 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 neg115 := SignCertificate.splitExcludes box821 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 neg115 := SignCertificate.splitExcludes box810 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 neg115 := SignCertificate.splitExcludes box799 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 neg115 := SignCertificate.splitExcludes box791 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 neg115 := SignCertificate.splitExcludes box785 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 neg115 := SignCertificate.splitExcludes box775 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos116 neg115 := SignCertificate.splitExcludes box757 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.splitExcludes box747 (by decide) ok118 ok117
private noncomputable def box958 : List (Fin 30) := [1,2,8,16,18,21,28]
private noncomputable def pos145 := box958 :: pos115
private noncomputable def neg145 := box958 :: neg106
private noncomputable def mask145 := fullMask 1 box958 ||| mask115
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box958 ||| a) eq115
private noncomputable def box959 : List (Fin 30) := [4,7,9,12,19,24,27]
private noncomputable def box960 : List (Fin 30) := [3,6,10,13,20,24,27]
private noncomputable def box961 : List (Fin 30) := [4,6,12,13,17,24,27]
private noncomputable def box962 : List (Fin 30) := [3,10,12,14,19,24,25]
private noncomputable def box963 : List (Fin 30) := [3,7,10,13,15,24,29]
private noncomputable def box964 : List (Fin 30) := [4,7,10,14,15,22,29]
private noncomputable def box965 : List (Fin 30) := [4,5,13,15,19,22,27]
private noncomputable def box966 : List (Fin 30) := [4,5,7,14,19,25,29]
private noncomputable def box967 : List (Fin 30) := [4,5,7,13,20,25,29]
private noncomputable def box968 : List (Fin 30) := [5,7,12,15,17,20,27]
private noncomputable def box969 : List (Fin 30) := [5,6,11,15,20,24,25]
private noncomputable def box970 : List (Fin 30) := [5,7,9,14,18,24,26]
private noncomputable def box971 : List (Fin 30) := [5,10,13,14,19,22,24]
private noncomputable def box972 : List (Fin 30) := [5,7,14,16,19,23,24]
private noncomputable def box973 : List (Fin 30) := [6,7,10,14,20,23,25]
private noncomputable def box974 : List (Fin 30) := [4,6,12,15,18,23,26]
private noncomputable def box975 : List (Fin 30) := [4,9,12,15,17,23,25]
private noncomputable def box976 : List (Fin 30) := [4,6,11,14,19,23,26]
private noncomputable def leaf146 : SignCertificate.Tree 30 := .leaf [(1590,box706),(2100,box958),(270,box959),(120,box960),(300,box961),(240,box962),(150,box963),(180,box964),(210,box965),(90,box966),(90,box967),(690,box968),(210,box969),(510,box13),(30,box970),(660,box971),(120,box972),(480,box973),(180,box974),(480,box975),(300,box976)] [] 2100
private theorem checked146 : leaf146.checkCount tally 6 475020 mask115 pos115 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 29 6 pos115 neg145 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf146 thresholdOK eq115 checked146
private noncomputable def box977 : List (Fin 30) := [4,5,10,14,15,19,23]
private noncomputable def pos147 := box977 :: pos145
private noncomputable def neg147 := box977 :: neg106
private noncomputable def mask147 : Nat := unionDigits% 30 1 1 seedMask [0,4,6,15,18,26,29] [1,2,12,14,18,23,25] [4,7,8,13,15,18,21] [2,6,8,13,16,20,24] [1,6,12,15,17,18,25] [0,6,10,17,19,21,29] [1,2,8,16,18,21,28] [4,5,10,14,15,19,23]
private theorem cached147 : fullMask 1 box977 ||| mask145 = mask147 := by decide +kernel
private theorem eq147 : fullUnion 1 pos147 = mask147 := (congrArg (fun a => fullMask 1 box977 ||| a) eq145).trans cached147
private noncomputable def box978 : List (Fin 30) := [1,7,12,17,21,24,28]
private noncomputable def box979 : List (Fin 30) := [2,7,8,18,20,24,28]
private noncomputable def box980 : List (Fin 30) := [2,8,11,15,18,24,27]
private noncomputable def box981 : List (Fin 30) := [2,8,9,13,19,25,28]
private noncomputable def box982 : List (Fin 30) := [2,8,9,17,20,24,27]
private noncomputable def leaf148 : SignCertificate.Tree 30 := .leaf [(210,box706),(270,box977),(90,box978),(90,box979),(60,box980),(180,box13),(30,box981),(30,box982)] [(60,box0)] 210
private theorem checked148 : leaf148.checkCount tally 6 475020 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 29 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box983 : List (Fin 30) := [2,5,7,8,17,19,28]
private noncomputable def pos149 := box983 :: pos147
private noncomputable def neg149 := box983 :: neg106
private noncomputable def mask149 := fullMask 1 box983 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box983 ||| a) eq147
private noncomputable def box984 : List (Fin 30) := [4,10,12,16,18,23,24]
private noncomputable def box985 : List (Fin 30) := [4,10,13,16,18,22,24]
private noncomputable def box986 : List (Fin 30) := [1,10,12,15,21,25,27]
private noncomputable def box987 : List (Fin 30) := [4,11,13,14,18,21,25]
private noncomputable def box988 : List (Fin 30) := [4,9,13,15,18,21,25]
private noncomputable def box989 : List (Fin 30) := [1,6,13,15,20,24,29]
private noncomputable def box990 : List (Fin 30) := [3,10,14,15,21,23,24]
private noncomputable def box991 : List (Fin 30) := [4,9,12,15,19,23,24]
private noncomputable def box992 : List (Fin 30) := [6,10,12,15,18,21,24]
private noncomputable def box993 : List (Fin 30) := [4,6,13,14,18,23,26]
private noncomputable def box994 : List (Fin 30) := [1,11,14,16,21,23,27]
private noncomputable def leaf150 : SignCertificate.Tree 30 := .leaf [(180,box706),(30,box984),(30,box985),(210,box983),(30,box986),(120,box13),(30,box987),(30,box988),(30,box989),(30,box990),(60,box991),(30,box992),(30,box993),(60,box994)] [] 210
private theorem checked150 : leaf150.checkCount tally 6 475020 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 29 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box995 : List (Fin 30) := [1,7,8,12,14,21,27]
private noncomputable def pos151 := box995 :: pos149
private noncomputable def neg151 := box995 :: neg106
private noncomputable def mask151 := fullMask 1 box995 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box995 ||| a) eq149
private noncomputable def box996 : List (Fin 30) := [4,10,12,16,18,22,24]
private noncomputable def box997 : List (Fin 30) := [4,6,10,17,18,23,26]
private noncomputable def box998 : List (Fin 30) := [2,5,10,17,18,25,28]
private noncomputable def box999 : List (Fin 30) := [2,5,12,16,19,23,28]
private noncomputable def box1000 : List (Fin 30) := [3,6,15,16,19,24,25]
private noncomputable def box1001 : List (Fin 30) := [4,6,13,17,19,22,25]
private noncomputable def box1002 : List (Fin 30) := [4,9,10,15,18,23,25]
private noncomputable def box1003 : List (Fin 30) := [2,5,10,15,19,23,29]
private noncomputable def box1004 : List (Fin 30) := [5,11,13,17,18,20,24]
private noncomputable def box1005 : List (Fin 30) := [5,9,15,16,19,20,24]
private noncomputable def box1006 : List (Fin 30) := [2,5,11,16,20,23,28]
private noncomputable def box1007 : List (Fin 30) := [2,4,12,17,20,24,28]
private noncomputable def leaf152 : SignCertificate.Tree 30 := .leaf [(30,box996),(150,box706),(210,box995),(60,box997),(30,box998),(30,box999),(60,box13),(60,box1000),(30,box1001),(30,box1002),(60,box1003),(30,box1004),(30,box1005),(30,box1006),(60,box1007)] [] 210
private theorem checked152 : leaf152.checkCount tally 6 475020 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 29 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box1008 : List (Fin 30) := [4,5,7,14,17,21,23]
private noncomputable def pos153 := box1008 :: pos151
private noncomputable def neg153 := box1008 :: neg106
private noncomputable def mask153 := fullMask 1 box1008 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box1008 ||| a) eq151
private noncomputable def box1009 : List (Fin 30) := [2,9,10,15,18,24,27]
private noncomputable def box1010 : List (Fin 30) := [1,8,12,15,19,25,28]
private noncomputable def box1011 : List (Fin 30) := [2,8,11,12,19,24,28]
private noncomputable def box1012 : List (Fin 30) := [2,8,11,14,19,23,27]
private noncomputable def box1013 : List (Fin 30) := [2,6,9,15,19,24,28]
private noncomputable def box1014 : List (Fin 30) := [2,8,12,16,19,20,29]
private noncomputable def box1015 : List (Fin 30) := [2,8,10,13,18,24,28]
private noncomputable def box1016 : List (Fin 30) := [3,10,13,16,18,20,26]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(180,box706),(240,box1008),(60,box1009),(150,box13),(60,box1010),(30,box1011),(30,box1012),(30,box1013),(30,box1014),(30,box1015),(30,box1016),(60,box356)] [(30,box0)] 210
private theorem checked154 : leaf154.checkCount tally 6 475020 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box1017 : List (Fin 30) := [0,8,10,14,19,24,28]
private noncomputable def pos155 := box1017 :: pos153
private noncomputable def neg155 := box1017 :: neg106
private noncomputable def mask155 := fullMask 1 box1017 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box1017 ||| a) eq153
private noncomputable def box1018 : List (Fin 30) := [1,6,8,15,18,20,26]
private noncomputable def pos156 := box1018 :: pos153
private noncomputable def neg156 := box1018 :: neg155
private noncomputable def mask156 := fullMask 1 box1018 ||| mask153
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1018 ||| a) eq153
private noncomputable def box1019 : List (Fin 30) := [3,4,10,13,18,25,29]
private noncomputable def box1020 : List (Fin 30) := [4,5,13,17,22,23,25]
private noncomputable def box1021 : List (Fin 30) := [3,7,11,13,16,23,28]
private noncomputable def box1022 : List (Fin 30) := [3,7,13,14,17,22,27]
private noncomputable def box1023 : List (Fin 30) := [3,6,10,14,17,23,28]
private noncomputable def box1024 : List (Fin 30) := [5,10,12,13,17,22,25]
private noncomputable def box1025 : List (Fin 30) := [4,10,12,16,17,21,25]
private noncomputable def box1026 : List (Fin 30) := [4,7,11,13,20,24,25]
private noncomputable def box1027 : List (Fin 30) := [2,5,13,14,20,23,28]
private noncomputable def box1028 : List (Fin 30) := [2,4,13,16,21,23,28]
private noncomputable def box1029 : List (Fin 30) := [2,5,12,14,17,24,29]
private noncomputable def box1030 : List (Fin 30) := [3,5,7,16,20,23,29]
private noncomputable def leaf157 : SignCertificate.Tree 30 := .leaf [(2790,box706),(30,box1019),(570,box1020),(1410,box1017),(5580,box1018),(120,box1021),(840,box878),(30,box1022),(240,box1023),(960,box1024),(180,box1025),(900,box1026),(450,box1027),(1140,box1028),(1230,box1029),(150,box1030),(1380,box817)] [] 4200
private theorem checked157 : leaf157.checkCount tally 6 475020 mask153 pos153 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 29 6 pos153 neg156 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf157 thresholdOK eq153 checked157
private noncomputable def box1031 : List (Fin 30) := [2,4,5,12,17,24,26]
private noncomputable def pos158 := box1031 :: pos156
private noncomputable def neg158 := box1031 :: neg155
private noncomputable def mask158 := fullMask 1 box1031 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1031 ||| a) eq156
private noncomputable def box1032 : List (Fin 30) := [1,7,15,18,21,23,27]
private noncomputable def box1033 : List (Fin 30) := [7,10,14,16,18,20,23]
private noncomputable def box1034 : List (Fin 30) := [1,9,15,16,20,23,27]
private noncomputable def box1035 : List (Fin 30) := [7,9,13,16,18,21,23]
private noncomputable def box1036 : List (Fin 30) := [1,6,13,18,21,22,29]
private noncomputable def box1037 : List (Fin 30) := [1,8,14,18,20,22,28]
private noncomputable def box1038 : List (Fin 30) := [5,7,11,15,19,21,25]
private noncomputable def box1039 : List (Fin 30) := [5,10,14,15,20,21,23]
private noncomputable def box1040 : List (Fin 30) := [1,7,11,16,20,23,29]
private noncomputable def box1041 : List (Fin 30) := [1,6,14,15,20,23,29]
private noncomputable def leaf159 : SignCertificate.Tree 30 := .leaf [(390,box706),(450,box1017),(870,box1031),(30,box1032),(30,box1033),(150,box1034),(330,box1035),(60,box1036),(180,box1037),(120,box1038),(90,box1039),(120,box1040),(60,box1041)] [(180,box0)] 630
private theorem checked159 : leaf159.checkCount tally 6 475020 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 29 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1042 : List (Fin 30) := [3,7,10,12,15,19,23]
private noncomputable def pos160 := box1042 :: pos158
private noncomputable def neg160 := box1042 :: neg155
private noncomputable def mask160 := fullMask 1 box1042 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1042 ||| a) eq158
private noncomputable def box1043 : List (Fin 30) := [2,5,11,17,21,22,28]
private noncomputable def box1044 : List (Fin 30) := [5,8,12,14,17,21,25]
private noncomputable def box1045 : List (Fin 30) := [4,5,8,16,20,24,27]
private noncomputable def box1046 : List (Fin 30) := [1,5,8,14,24,26,29]
private noncomputable def box1047 : List (Fin 30) := [2,8,14,17,18,21,27]
private noncomputable def box1048 : List (Fin 30) := [1,6,9,14,21,25,29]
private noncomputable def box1049 : List (Fin 30) := [1,5,9,16,21,25,29]
private noncomputable def box1050 : List (Fin 30) := [2,5,8,14,22,25,28]
private noncomputable def box1051 : List (Fin 30) := [1,5,8,17,22,25,29]
private noncomputable def box1052 : List (Fin 30) := [2,4,14,18,20,24,27]
private noncomputable def box1053 : List (Fin 30) := [1,4,13,18,21,25,28]
private noncomputable def box1054 : List (Fin 30) := [1,6,11,17,21,24,28]
private noncomputable def box1055 : List (Fin 30) := [2,5,9,15,18,24,29]
private noncomputable def box1056 : List (Fin 30) := [1,5,12,18,22,26,27]
private noncomputable def box1057 : List (Fin 30) := [2,5,14,18,21,23,26]
private noncomputable def box1058 : List (Fin 30) := [2,5,9,17,18,26,28]
private noncomputable def box1059 : List (Fin 30) := [1,5,14,17,21,26,27]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(5850,box706),(360,box1043),(750,box1044),(11100,box1042),(570,box1045),(360,box1046),(3330,box1047),(3810,box13),(960,box1048),(90,box1049),(1680,box1050),(1530,box1051),(960,box1052),(840,box1053),(2880,box151),(2010,box1054),(870,box1055),(240,box1056),(570,box1057),(1890,box1058),(750,box1059)] [] 9660
private theorem checked161 : leaf161.checkCount tally 6 475020 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1060 : List (Fin 30) := [0,1,4,13,23,27,29]
private noncomputable def pos162 := box1060 :: pos160
private noncomputable def neg162 := box1060 :: neg155
private noncomputable def mask162 := fullMask 1 box1060 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1060 ||| a) eq160
private noncomputable def box1061 : List (Fin 30) := [5,8,11,15,19,20,25]
private noncomputable def box1062 : List (Fin 30) := [3,7,9,12,17,24,28]
private noncomputable def box1063 : List (Fin 30) := [3,6,12,15,17,21,28]
private noncomputable def box1064 : List (Fin 30) := [3,6,10,16,18,21,28]
private noncomputable def box1065 : List (Fin 30) := [3,8,11,16,18,21,26]
private noncomputable def box1066 : List (Fin 30) := [3,6,10,17,18,24,26]
private noncomputable def box1067 : List (Fin 30) := [5,9,12,15,18,21,24]
private noncomputable def box1068 : List (Fin 30) := [2,7,10,17,18,22,28]
private noncomputable def box1069 : List (Fin 30) := [5,8,11,14,19,22,24]
private noncomputable def box1070 : List (Fin 30) := [2,6,11,17,20,22,27]
private noncomputable def box1071 : List (Fin 30) := [2,6,9,16,19,23,28]
private noncomputable def box1072 : List (Fin 30) := [5,9,11,14,17,21,25]
private noncomputable def box1073 : List (Fin 30) := [2,6,10,12,19,25,28]
private noncomputable def box1074 : List (Fin 30) := [4,7,10,16,19,22,25]
private noncomputable def box1075 : List (Fin 30) := [3,7,10,15,20,22,26]
private noncomputable def box1076 : List (Fin 30) := [4,7,10,14,18,22,26]
private noncomputable def box1077 : List (Fin 30) := [2,6,12,16,20,24,26]
private noncomputable def box1078 : List (Fin 30) := [4,8,12,15,18,21,25]
private noncomputable def box1079 : List (Fin 30) := [5,8,12,15,18,20,25]
private noncomputable def box1080 : List (Fin 30) := [2,7,10,15,21,24,26]
private noncomputable def box1081 : List (Fin 30) := [2,7,9,16,19,24,27]
private noncomputable def leaf163 : SignCertificate.Tree 30 := .leaf [(19920,box1060),(1890,box1061),(2070,box1062),(840,box1063),(1170,box1064),(3990,box1065),(150,box1066),(4710,box1067),(1710,box1068),(2100,box1069),(3720,box1070),(6120,box1071),(6930,box1072),(690,box1073),(2220,box1074),(3630,box1075),(2970,box1076),(3420,box1077),(6720,box1017),(930,box1078),(3690,box1079),(2970,box214),(660,box1080),(690,box392),(2400,box1081),(3810,box641)] [(6720,box0),(600,box746)] 19320
private theorem checked163 : leaf163.checkCount tally 6 475020 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 29 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1082 : List (Fin 30) := [2,5,7,11,17,23,27]
private noncomputable def pos164 := box1082 :: pos162
private noncomputable def neg164 := box1082 :: neg155
private noncomputable def mask164 : Nat := unionDigits% 30 1 1 mask147 [2,5,7,8,17,19,28] [1,7,8,12,14,21,27] [4,5,7,14,17,21,23] [1,6,8,15,18,20,26] [2,4,5,12,17,24,26] [3,7,10,12,15,19,23] [0,1,4,13,23,27,29] [2,5,7,11,17,23,27]
private theorem cached164 : fullMask 1 box1082 ||| mask162 = mask164 := by decide +kernel
private theorem eq164 : fullUnion 1 pos164 = mask164 := (congrArg (fun a => fullMask 1 box1082 ||| a) eq162).trans cached164
private noncomputable def box1083 : List (Fin 30) := [1,6,9,13,20,26,29]
private noncomputable def box1084 : List (Fin 30) := [1,10,13,15,20,21,29]
private noncomputable def box1085 : List (Fin 30) := [1,10,15,19,20,24,25]
private noncomputable def box1086 : List (Fin 30) := [1,4,14,17,21,23,29]
private noncomputable def box1087 : List (Fin 30) := [3,6,10,15,18,20,29]
private noncomputable def box1088 : List (Fin 30) := [4,10,13,15,16,20,26]
private noncomputable def box1089 : List (Fin 30) := [3,8,14,16,18,21,25]
private noncomputable def box1090 : List (Fin 30) := [4,6,14,16,18,22,25]
private noncomputable def box1091 : List (Fin 30) := [4,9,13,15,18,21,24]
private noncomputable def box1092 : List (Fin 30) := [1,8,10,16,19,23,29]
private noncomputable def box1093 : List (Fin 30) := [1,6,12,16,20,24,28]
private noncomputable def box1094 : List (Fin 30) := [4,8,13,15,19,20,25]
private noncomputable def box1095 : List (Fin 30) := [1,9,14,18,20,21,28]
private noncomputable def box1096 : List (Fin 30) := [4,6,13,17,19,21,25]
private noncomputable def box1097 : List (Fin 30) := [1,6,10,15,21,25,28]
private noncomputable def box1098 : List (Fin 30) := [1,4,9,18,21,25,29]
private noncomputable def leaf165 : SignCertificate.Tree 30 := .leaf [(540,box1083),(8430,box706),(11970,box1082),(1440,box1084),(90,box1085),(1110,box1086),(90,box1087),(1230,box13),(1680,box861),(1320,box1088),(3450,box1089),(1860,box1090),(2400,box1091),(120,box1092),(6720,box1017),(3990,box1093),(2520,box1094),(750,box1095),(2070,box1096),(510,box1097),(240,box1098)] [(1230,box0)] 11970
private theorem checked165 : leaf165.checkCount tally 6 475020 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 29 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1099 : List (Fin 30) := [2,4,6,12,15,22,29]
private noncomputable def pos166 := box1099 :: pos164
private noncomputable def neg166 := box1099 :: neg155
private noncomputable def mask166 := fullMask 1 box1099 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1099 ||| a) eq164
private noncomputable def box1100 : List (Fin 30) := [2,5,11,17,20,23,27]
private noncomputable def box1101 : List (Fin 30) := [1,9,12,16,20,23,27]
private noncomputable def box1102 : List (Fin 30) := [1,9,13,16,19,23,27]
private noncomputable def box1103 : List (Fin 30) := [3,7,11,17,18,20,27]
private noncomputable def box1104 : List (Fin 30) := [1,8,13,17,18,25,27]
private noncomputable def box1105 : List (Fin 30) := [3,7,10,15,18,23,26]
private noncomputable def box1106 : List (Fin 30) := [5,7,11,14,17,22,25]
private noncomputable def box1107 : List (Fin 30) := [5,7,9,15,18,21,26]
private noncomputable def box1108 : List (Fin 30) := [5,9,10,14,17,21,25]
private noncomputable def box1109 : List (Fin 30) := [3,6,11,17,19,23,25]
private noncomputable def box1110 : List (Fin 30) := [1,7,11,17,21,24,27]
private noncomputable def box1111 : List (Fin 30) := [3,8,11,13,20,23,25]
private noncomputable def box1112 : List (Fin 30) := [1,5,10,16,21,25,28]
private noncomputable def box1113 : List (Fin 30) := [3,5,11,17,20,21,27]
private noncomputable def box1114 : List (Fin 30) := [1,9,16,17,19,23,26]
private noncomputable def box1115 : List (Fin 30) := [4,8,10,16,18,21,25]
private noncomputable def box1116 : List (Fin 30) := [1,11,13,17,19,23,26]
private noncomputable def box1117 : List (Fin 30) := [1,7,14,18,21,23,26]
private noncomputable def box1118 : List (Fin 30) := [1,7,10,18,20,25,27]
private noncomputable def box1119 : List (Fin 30) := [3,5,9,17,20,24,26]
private noncomputable def box1120 : List (Fin 30) := [3,9,13,17,18,21,24]
private noncomputable def leaf167 : SignCertificate.Tree 30 := .leaf [(360,box1100),(6900,box706),(42690,box1099),(31560,box1017),(360,box1101),(7890,box1102),(8310,box1103),(3540,box1104),(960,box1105),(2040,box1106),(14520,box1107),(2280,box1108),(1680,box1109),(1200,box1110),(7590,box1111),(11490,box1112),(7320,box1113),(11130,box13),(810,box1114),(360,box1115),(7650,box1116),(7170,box1117),(2940,box1118),(5040,box1119),(5250,box1120)] [(6540,box746)] 43050
private theorem checked167 : leaf167.checkCount tally 6 475020 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 29 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1121 : List (Fin 30) := [4,7,9,12,14,16,27]
private noncomputable def pos168 := box1121 :: pos166
private noncomputable def neg168 := box1121 :: neg155
private noncomputable def mask168 := fullMask 1 box1121 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1121 ||| a) eq166
private noncomputable def box1122 : List (Fin 30) := [1,5,13,16,21,23,28]
private noncomputable def box1123 : List (Fin 30) := [1,5,13,18,20,24,27]
private noncomputable def box1124 : List (Fin 30) := [1,5,11,15,19,26,28]
private noncomputable def box1125 : List (Fin 30) := [2,7,13,17,19,22,25]
private noncomputable def box1126 : List (Fin 30) := [2,8,11,18,19,22,25]
private noncomputable def box1127 : List (Fin 30) := [2,6,11,17,21,24,25]
private noncomputable def box1128 : List (Fin 30) := [4,6,12,15,19,21,25]
private noncomputable def box1129 : List (Fin 30) := [4,7,11,16,19,21,24]
private noncomputable def box1130 : List (Fin 30) := [3,5,8,15,19,23,28]
private noncomputable def box1131 : List (Fin 30) := [5,6,8,16,19,22,26]
private noncomputable def box1132 : List (Fin 30) := [2,5,15,18,20,23,25]
private noncomputable def box1133 : List (Fin 30) := [2,6,13,18,19,20,28]
private noncomputable def box1134 : List (Fin 30) := [2,6,12,16,19,23,26]
private noncomputable def box1135 : List (Fin 30) := [2,6,13,15,18,21,28]
private noncomputable def box1136 : List (Fin 30) := [2,6,14,17,20,21,26]
private noncomputable def box1137 : List (Fin 30) := [2,5,8,13,20,24,29]
private noncomputable def box1138 : List (Fin 30) := [1,5,8,18,21,24,29]
private noncomputable def box1139 : List (Fin 30) := [1,8,13,17,20,23,26]
private noncomputable def box1140 : List (Fin 30) := [1,6,12,15,19,24,28]
private noncomputable def box1141 : List (Fin 30) := [1,6,10,17,19,23,29]
private noncomputable def box1142 : List (Fin 30) := [1,6,11,19,20,24,27]
private noncomputable def box1143 : List (Fin 30) := [3,6,10,17,20,22,25]
private noncomputable def box1144 : List (Fin 30) := [1,4,11,16,21,25,28]
private noncomputable def leaf169 : SignCertificate.Tree 30 := .leaf [(11430,box1122),(13290,box1123),(1020,box1124),(66270,box706),(80460,box1121),(12930,box1125),(2880,box1126),(15240,box1127),(6180,box1128),(8040,box1129),(16380,box1130),(570,box1131),(6450,box13),(28710,box1017),(32220,box1132),(60,box1133),(6390,box1134),(28680,box1135),(810,box1136),(2220,box1137),(24300,box1138),(26370,box1139),(8400,box1140),(8640,box1141),(1230,box1142),(18780,box1143),(6750,box1144)] [] 101430
private theorem checked169 : leaf169.checkCount tally 6 475020 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 29 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1145 : List (Fin 30) := [1,6,8,13,21,24,27]
private noncomputable def pos170 := box1145 :: pos168
private noncomputable def neg170 := box1145 :: neg155
private noncomputable def mask170 := fullMask 1 box1145 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1145 ||| a) eq168
private noncomputable def box1146 : List (Fin 30) := [2,4,9,16,19,24,28]
private noncomputable def box1147 : List (Fin 30) := [1,5,11,15,18,26,28]
private noncomputable def box1148 : List (Fin 30) := [2,6,11,14,20,23,26]
private noncomputable def box1149 : List (Fin 30) := [2,7,12,14,19,22,26]
private noncomputable def box1150 : List (Fin 30) := [5,7,10,16,18,21,24]
private noncomputable def box1151 : List (Fin 30) := [4,5,10,15,17,20,29]
private noncomputable def box1152 : List (Fin 30) := [2,5,10,14,17,23,29]
private noncomputable def box1153 : List (Fin 30) := [5,9,12,15,17,20,23]
private noncomputable def box1154 : List (Fin 30) := [2,5,12,16,18,23,27]
private noncomputable def box1155 : List (Fin 30) := [3,7,14,15,19,20,25]
private noncomputable def box1156 : List (Fin 30) := [2,4,14,15,18,23,28]
private noncomputable def box1157 : List (Fin 30) := [4,6,11,13,17,20,28]
private noncomputable def box1158 : List (Fin 30) := [1,7,12,16,19,22,28]
private noncomputable def box1159 : List (Fin 30) := [3,7,10,13,18,20,28]
private noncomputable def box1160 : List (Fin 30) := [2,7,12,15,18,21,27]
private noncomputable def box1161 : List (Fin 30) := [4,7,10,15,18,21,25]
private noncomputable def box1162 : List (Fin 30) := [5,6,11,16,17,20,26]
private noncomputable def box1163 : List (Fin 30) := [4,6,10,15,17,22,26]
private noncomputable def box1164 : List (Fin 30) := [1,5,13,17,19,23,28]
private noncomputable def box1165 : List (Fin 30) := [3,5,10,16,19,22,26]
private noncomputable def box1166 : List (Fin 30) := [5,6,12,16,18,20,25]
private noncomputable def box1167 : List (Fin 30) := [1,6,12,16,18,24,28]
private noncomputable def leaf171 : SignCertificate.Tree 30 := .leaf [(13350,box1146),(1740,box1147),(6600,box13),(15030,box1017),(54390,box706),(40860,box1145),(7380,box1148),(3510,box1149),(150,box1150),(270,box1151),(21360,box1152),(8280,box1153),(26280,box1154),(16500,box1155),(1860,box1156),(5700,box1157),(630,box918),(15930,box1158),(4290,box1159),(2280,box1160),(20130,box245),(32730,box1161),(6810,box1162),(1980,box1163),(10860,box1164),(210,box1165),(60,box1166),(6630,box1167)] [] 76020
private theorem checked171 : leaf171.checkCount tally 6 475020 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 29 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1168 : List (Fin 30) := [1,9,13,14,19,21,27]
private noncomputable def box1169 : List (Fin 30) := [1,9,12,17,21,22,24]
private noncomputable def box1170 : List (Fin 30) := [1,9,12,16,18,22,26]
private noncomputable def box1171 : List (Fin 30) := [1,9,12,15,19,21,27]
private noncomputable def box1172 : List (Fin 30) := [2,8,14,15,16,20,26]
private noncomputable def box1173 : List (Fin 30) := [0,6,15,17,22,25,27]
private noncomputable def box1174 : List (Fin 30) := [0,6,16,18,20,24,28]
private noncomputable def box1175 : List (Fin 30) := [4,5,10,14,16,19,29]
private noncomputable def box1176 : List (Fin 30) := [2,3,5,16,21,27,29]
private noncomputable def box1177 : List (Fin 30) := [1,4,5,19,21,27,29]
private noncomputable def box1178 : List (Fin 30) := [3,6,12,16,19,22,23]
private noncomputable def box1179 : List (Fin 30) := [3,5,7,11,19,25,28]
private noncomputable def box1180 : List (Fin 30) := [3,6,7,12,17,25,28]
private noncomputable def box1181 : List (Fin 30) := [5,7,11,17,18,19,23]
private noncomputable def box1182 : List (Fin 30) := [3,7,12,16,18,19,25]
private noncomputable def box1183 : List (Fin 30) := [5,6,7,17,19,23,25]
private noncomputable def box1184 : List (Fin 30) := [2,4,10,14,20,24,27]
private noncomputable def box1185 : List (Fin 30) := [2,4,9,17,20,23,27]
private noncomputable def box1186 : List (Fin 30) := [4,7,10,13,18,20,25]
private noncomputable def box1187 : List (Fin 30) := [1,5,13,15,18,23,28]
private noncomputable def box1188 : List (Fin 30) := [1,6,7,13,21,25,29]
private noncomputable def box1189 : List (Fin 30) := [2,6,12,13,17,23,27]
private noncomputable def box1190 : List (Fin 30) := [1,6,8,12,17,27,29]
private noncomputable def leaf172 : SignCertificate.Tree 30 := .leaf [(1110,box1168),(4410,box1169),(2730,box1170),(1620,box1171),(8460,box1172),(120,box1173),(1650,box1174),(3000,box1175),(2310,box1176),(180,box1177),(3930,box1178),(3150,box1179),(1530,box1180),(120,box1181),(270,box1182),(6990,box1183),(7830,box1184),(1320,box1185),(10980,box1186),(12120,box706),(9420,box1017),(7560,box1187),(270,box1188),(3390,box1189),(5430,box1190)] [] 23310
private theorem checked172 : leaf172.checkCount tally 6 475020 mask170 pos170 neg155 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 29 6 pos170 neg155 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf172 thresholdOK eq170 checked172
private theorem ok170 : SignCertificate.Excludes 29 6 pos168 neg155 := SignCertificate.splitExcludes box1145 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 29 6 pos166 neg155 := SignCertificate.splitExcludes box1121 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 29 6 pos164 neg155 := SignCertificate.splitExcludes box1099 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 29 6 pos162 neg155 := SignCertificate.splitExcludes box1082 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 29 6 pos160 neg155 := SignCertificate.splitExcludes box1060 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 29 6 pos158 neg155 := SignCertificate.splitExcludes box1042 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 29 6 pos156 neg155 := SignCertificate.splitExcludes box1031 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 29 6 pos153 neg155 := SignCertificate.splitExcludes box1018 (by decide) ok158 ok157
private noncomputable def box1191 : List (Fin 30) := [1,4,12,17,19,23,24]
private noncomputable def pos173 := box1191 :: pos155
private noncomputable def neg173 := box1191 :: neg106
private noncomputable def mask173 := fullMask 1 box1191 ||| mask155
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1191 ||| a) eq155
private noncomputable def box1192 : List (Fin 30) := [5,7,10,14,18,21,26]
private noncomputable def box1193 : List (Fin 30) := [4,7,10,15,19,20,27]
private noncomputable def box1194 : List (Fin 30) := [5,8,10,14,16,21,27]
private noncomputable def box1195 : List (Fin 30) := [2,7,8,13,20,25,28]
private noncomputable def box1196 : List (Fin 30) := [6,8,10,13,15,21,28]
private noncomputable def box1197 : List (Fin 30) := [2,5,10,15,19,24,28]
private noncomputable def box1198 : List (Fin 30) := [5,6,9,13,15,25,28]
private noncomputable def box1199 : List (Fin 30) := [5,6,8,15,18,22,28]
private noncomputable def box1200 : List (Fin 30) := [2,7,9,15,21,23,27]
private noncomputable def box1201 : List (Fin 30) := [4,8,9,15,18,21,27]
private noncomputable def leaf174 : SignCertificate.Tree 30 := .leaf [(30,box897),(210,box706),(60,box1192),(30,box1193),(270,box1191),(60,box1194),(120,box13),(60,box1195),(30,box1196),(30,box1197),(30,box1198),(30,box1199),(30,box1200),(30,box1201)] [(120,box0)] 210
private theorem checked174 : leaf174.checkCount tally 6 475020 mask155 pos155 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 29 6 pos155 neg173 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf174 thresholdOK eq155 checked174
private noncomputable def box1202 : List (Fin 30) := [1,6,10,14,16,20,28]
private noncomputable def pos175 := box1202 :: pos173
private noncomputable def neg175 := box1202 :: neg106
private noncomputable def mask175 := fullMask 1 box1202 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1202 ||| a) eq173
private noncomputable def box1203 : List (Fin 30) := [2,5,11,17,19,24,27]
private noncomputable def box1204 : List (Fin 30) := [2,8,12,18,19,24,25]
private noncomputable def box1205 : List (Fin 30) := [4,5,8,13,22,24,27]
private noncomputable def box1206 : List (Fin 30) := [4,7,13,15,18,21,25]
private noncomputable def box1207 : List (Fin 30) := [2,8,12,15,18,23,26]
private noncomputable def box1208 : List (Fin 30) := [2,8,11,13,19,23,27]
private noncomputable def box1209 : List (Fin 30) := [4,7,12,16,19,23,24]
private noncomputable def box1210 : List (Fin 30) := [4,7,9,17,19,23,25]
private noncomputable def box1211 : List (Fin 30) := [3,5,8,18,21,23,27]
private noncomputable def box1212 : List (Fin 30) := [5,8,12,15,17,22,24]
private noncomputable def box1213 : List (Fin 30) := [2,5,8,14,21,23,29]
private noncomputable def leaf176 : SignCertificate.Tree 30 := .leaf [(180,box706),(210,box1202),(30,box13),(90,box1203),(30,box1204),(30,box1205),(120,box1206),(30,box1207),(30,box1208),(30,box1209),(30,box1210),(30,box1211),(30,box1212),(30,box1213)] [] 210
private theorem checked176 : leaf176.checkCount tally 6 475020 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 29 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1214 : List (Fin 30) := [1,8,14,15,19,20,24]
private noncomputable def pos177 := box1214 :: pos175
private noncomputable def neg177 := box1214 :: neg106
private noncomputable def mask177 := fullMask 1 box1214 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1214 ||| a) eq175
private noncomputable def box1215 : List (Fin 30) := [2,5,10,14,21,23,28]
private noncomputable def box1216 : List (Fin 30) := [2,5,10,13,19,25,28]
private noncomputable def box1217 : List (Fin 30) := [4,6,11,15,18,21,26]
private noncomputable def box1218 : List (Fin 30) := [3,5,10,12,17,25,28]
private noncomputable def box1219 : List (Fin 30) := [4,6,9,12,17,23,28]
private noncomputable def box1220 : List (Fin 30) := [2,4,7,17,19,25,29]
private noncomputable def box1221 : List (Fin 30) := [2,7,10,13,18,23,28]
private noncomputable def box1222 : List (Fin 30) := [4,7,10,12,17,22,27]
private noncomputable def box1223 : List (Fin 30) := [2,7,10,15,18,23,27]
private noncomputable def box1224 : List (Fin 30) := [5,6,10,12,18,21,28]
private noncomputable def box1225 : List (Fin 30) := [5,7,11,14,18,21,25]
private noncomputable def box1226 : List (Fin 30) := [4,6,8,13,17,23,28]
private noncomputable def box1227 : List (Fin 30) := [2,5,12,16,17,24,28]
private noncomputable def box1228 : List (Fin 30) := [4,5,8,16,18,24,27]
private noncomputable def leaf178 : SignCertificate.Tree 30 := .leaf [(30,box1215),(30,box1216),(180,box706),(90,box13),(30,box1217),(210,box1214),(30,box1218),(30,box1219),(30,box1220),(60,box1221),(60,box1222),(30,box1223),(30,box1224),(30,box1225),(30,box1226),(30,box1227),(30,box1228)] [(60,box1017)] 210
private theorem checked178 : leaf178.checkCount tally 6 475020 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 29 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1229 : List (Fin 30) := [1,2,7,13,21,27,28]
private noncomputable def pos179 := box1229 :: pos177
private noncomputable def neg179 := box1229 :: neg106
private noncomputable def mask179 : Nat := unionDigits% 30 1 1 mask147 [2,5,7,8,17,19,28] [1,7,8,12,14,21,27] [4,5,7,14,17,21,23] [0,8,10,14,19,24,28] [1,4,12,17,19,23,24] [1,6,10,14,16,20,28] [1,8,14,15,19,20,24] [1,2,7,13,21,27,28]
private theorem cached179 : fullMask 1 box1229 ||| mask177 = mask179 := by decide +kernel
private theorem eq179 : fullUnion 1 pos179 = mask179 := (congrArg (fun a => fullMask 1 box1229 ||| a) eq177).trans cached179
private noncomputable def box1230 : List (Fin 30) := [4,6,11,15,18,22,25]
private noncomputable def box1231 : List (Fin 30) := [4,7,9,14,18,23,25]
private noncomputable def box1232 : List (Fin 30) := [5,9,11,14,18,20,24]
private noncomputable def box1233 : List (Fin 30) := [5,8,11,16,18,20,24]
private noncomputable def box1234 : List (Fin 30) := [4,6,12,17,19,23,24]
private noncomputable def box1235 : List (Fin 30) := [6,8,12,16,18,19,24]
private noncomputable def box1236 : List (Fin 30) := [1,4,13,18,19,24,29]
private noncomputable def box1237 : List (Fin 30) := [5,10,12,14,16,19,25]
private noncomputable def box1238 : List (Fin 30) := [5,8,12,15,17,19,25]
private noncomputable def box1239 : List (Fin 30) := [4,10,14,16,19,20,23]
private noncomputable def box1240 : List (Fin 30) := [4,8,15,16,18,20,24]
private noncomputable def box1241 : List (Fin 30) := [4,6,14,15,18,21,25]
private noncomputable def box1242 : List (Fin 30) := [5,10,13,16,17,20,23]
private noncomputable def box1243 : List (Fin 30) := [5,6,10,15,17,23,25]
private noncomputable def box1244 : List (Fin 30) := [4,6,10,13,17,23,26]
private noncomputable def box1245 : List (Fin 30) := [4,10,13,16,17,20,24]
private noncomputable def box1246 : List (Fin 30) := [6,8,11,14,18,20,24]
private noncomputable def box1247 : List (Fin 30) := [2,6,8,13,18,23,29]
private noncomputable def box1248 : List (Fin 30) := [3,8,10,14,18,23,25]
private noncomputable def leaf180 : SignCertificate.Tree 30 := .leaf [(60,box13),(780,box706),(810,box1229),(30,box1230),(30,box1231),(120,box1232),(90,box1233),(150,box1234),(120,box1235),(30,box1236),(60,box1237),(270,box1238),(210,box1239),(210,box1240),(60,box1241),(30,box1242),(270,box1243),(60,box1244),(60,box1245),(60,box1246),(30,box1247),(60,box1248)] [] 840
private theorem checked180 : leaf180.checkCount tally 6 475020 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 29 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1249 : List (Fin 30) := [6,8,10,12,18,20,23]
private noncomputable def pos181 := box1249 :: pos179
private noncomputable def neg181 := box1249 :: neg106
private noncomputable def mask181 := fullMask 1 box1249 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1249 ||| a) eq179
private noncomputable def box1250 : List (Fin 30) := [2,7,10,13,17,22,28]
private noncomputable def box1251 : List (Fin 30) := [4,7,9,15,18,21,25]
private noncomputable def box1252 : List (Fin 30) := [1,5,12,15,18,24,29]
private noncomputable def box1253 : List (Fin 30) := [1,5,13,15,19,25,28]
private noncomputable def box1254 : List (Fin 30) := [2,6,8,16,19,23,27]
private noncomputable def box1255 : List (Fin 30) := [1,5,14,16,21,24,27]
private noncomputable def box1256 : List (Fin 30) := [2,5,8,16,20,23,27]
private noncomputable def box1257 : List (Fin 30) := [4,7,12,14,17,20,25]
private noncomputable def box1258 : List (Fin 30) := [4,7,11,14,16,21,25]
private noncomputable def box1259 : List (Fin 30) := [4,7,11,13,17,21,25]
private noncomputable def box1260 : List (Fin 30) := [2,6,8,15,17,24,28]
private noncomputable def box1261 : List (Fin 30) := [3,7,10,14,17,21,26]
private noncomputable def box1262 : List (Fin 30) := [5,8,13,14,17,19,24]
private noncomputable def box1263 : List (Fin 30) := [2,4,10,15,19,23,28]
private noncomputable def box1264 : List (Fin 30) := [4,7,8,14,19,21,26]
private noncomputable def box1265 : List (Fin 30) := [1,4,14,17,19,23,29]
private noncomputable def box1266 : List (Fin 30) := [4,7,10,16,17,19,26]
private noncomputable def box1267 : List (Fin 30) := [2,6,9,14,18,22,28]
private noncomputable def box1268 : List (Fin 30) := [3,5,8,13,18,22,28]
private noncomputable def box1269 : List (Fin 30) := [2,4,9,14,19,24,28]
private noncomputable def box1270 : List (Fin 30) := [1,7,11,17,21,23,27]
private noncomputable def box1271 : List (Fin 30) := [1,7,12,15,20,23,28]
private noncomputable def box1272 : List (Fin 30) := [2,5,12,16,18,21,28]
private noncomputable def box1273 : List (Fin 30) := [3,7,12,15,17,21,25]
private noncomputable def box1274 : List (Fin 30) := [1,7,12,17,21,24,26]
private noncomputable def box1275 : List (Fin 30) := [1,6,14,17,19,24,27]
private noncomputable def leaf182 : SignCertificate.Tree 30 := .leaf [(2460,box13),(7200,box706),(2040,box1250),(1230,box1251),(3390,box1249),(2190,box1252),(2760,box1253),(420,box1254),(1020,box1255),(2850,box1256),(630,box1257),(1980,box1258),(90,box1259),(630,box1260),(1770,box1261),(180,box1262),(2010,box1263),(60,box1264),(270,box1265),(450,box1266),(1950,box700),(240,box1267),(180,box1268),(990,box1269),(390,box1270),(330,box1271),(480,box1272),(510,box1273),(180,box1274),(2520,box1275)] [] 9660
private theorem checked182 : leaf182.checkCount tally 6 475020 mask179 pos179 neg181 := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 29 6 pos179 neg181 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf182 thresholdOK eq179 checked182
private noncomputable def box1276 : List (Fin 30) := [1,6,8,14,22,23,27]
private noncomputable def box1277 : List (Fin 30) := [1,6,8,12,17,27,28]
private noncomputable def box1278 : List (Fin 30) := [2,5,9,11,15,20,29]
private noncomputable def box1279 : List (Fin 30) := [0,9,15,19,20,24,25]
private noncomputable def box1280 : List (Fin 30) := [3,6,8,12,18,22,25]
private noncomputable def box1281 : List (Fin 30) := [0,9,15,17,19,25,26]
private noncomputable def box1282 : List (Fin 30) := [3,6,8,14,17,20,26]
private noncomputable def box1283 : List (Fin 30) := [3,7,8,13,18,21,25]
private noncomputable def box1284 : List (Fin 30) := [2,3,7,11,18,23,29]
private noncomputable def box1285 : List (Fin 30) := [5,11,13,15,16,18,22]
private noncomputable def box1286 : List (Fin 30) := [4,10,12,14,17,19,23]
private noncomputable def box1287 : List (Fin 30) := [2,5,13,17,18,23,24]
private noncomputable def leaf183 : SignCertificate.Tree 30 := .leaf [(240,box1276),(180,box1277),(360,box1278),(390,box1279),(210,box1280),(30,box1281),(60,box1282),(360,box1283),(60,box1284),(30,box1285),(120,box1286),(30,box1287)] [(270,box1249)] 420
private theorem checked183 : leaf183.checkCount tally 6 475020 mask181 pos181 neg106 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 29 6 pos181 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf183 thresholdOK eq181 checked183
private theorem ok181 : SignCertificate.Excludes 29 6 pos179 neg106 := SignCertificate.splitExcludes box1249 (by decide) ok183 ok182
private theorem ok179 : SignCertificate.Excludes 29 6 pos177 neg106 := SignCertificate.splitExcludes box1229 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 29 6 pos175 neg106 := SignCertificate.splitExcludes box1214 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 29 6 pos173 neg106 := SignCertificate.splitExcludes box1202 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 29 6 pos155 neg106 := SignCertificate.splitExcludes box1191 (by decide) ok175 ok174
private theorem ok155 : SignCertificate.Excludes 29 6 pos153 neg106 := SignCertificate.splitExcludes box1017 (by decide) ok173 ok156
private theorem ok153 : SignCertificate.Excludes 29 6 pos151 neg106 := SignCertificate.splitExcludes box1008 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 29 6 pos149 neg106 := SignCertificate.splitExcludes box995 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 29 6 pos147 neg106 := SignCertificate.splitExcludes box983 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 29 6 pos145 neg106 := SignCertificate.splitExcludes box977 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 29 6 pos115 neg106 := SignCertificate.splitExcludes box958 (by decide) ok147 ok146
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg106 := SignCertificate.splitExcludes box746 (by decide) ok145 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg106 := SignCertificate.splitExcludes box736 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg106 := SignCertificate.splitExcludes box729 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg106 := SignCertificate.splitExcludes box721 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos0 neg106 := SignCertificate.splitExcludes box707 (by decide) ok109 ok108
private noncomputable def box1288 : List (Fin 30) := [1,3,8,15,18,22,24]
private noncomputable def pos184 := box1288 :: pos106
private noncomputable def neg184 := box1288 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1288 ||| mask106
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1288 ||| a) eq106
private noncomputable def box1289 : List (Fin 30) := [2,9,11,12,21,23,29]
private noncomputable def box1290 : List (Fin 30) := [5,7,10,13,14,27,29]
private noncomputable def box1291 : List (Fin 30) := [5,7,10,11,17,26,28]
private noncomputable def box1292 : List (Fin 30) := [5,7,11,14,17,20,28]
private noncomputable def box1293 : List (Fin 30) := [5,8,10,12,19,21,28]
private noncomputable def box1294 : List (Fin 30) := [4,5,10,12,17,27,29]
private noncomputable def box1295 : List (Fin 30) := [5,8,11,12,14,26,29]
private noncomputable def box1296 : List (Fin 30) := [4,7,10,12,18,21,29]
private noncomputable def box1297 : List (Fin 30) := [2,7,11,14,20,23,28]
private noncomputable def leaf185 : SignCertificate.Tree 30 := .leaf [(30,box1289),(210,box13),(330,box1288),(30,box1290),(30,box1291),(30,box1292),(30,box1293),(30,box1294),(60,box1295),(60,box1296),(60,box1297)] [] 210
private theorem checked185 : leaf185.checkCount tally 6 475020 mask106 pos106 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 29 6 pos106 neg184 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf185 thresholdOK eq106 checked185
private noncomputable def box1298 : List (Fin 30) := [2,5,8,10,14,21,24]
private noncomputable def pos186 := box1298 :: pos184
private noncomputable def neg186 := box1298 :: seedNeg
private noncomputable def mask186 := fullMask 1 box1298 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1298 ||| a) eq184
private noncomputable def box1299 : List (Fin 30) := [1,4,11,19,23,28,29]
private noncomputable def box1300 : List (Fin 30) := [1,4,12,18,23,27,29]
private noncomputable def box1301 : List (Fin 30) := [4,10,13,14,17,19,28]
private noncomputable def box1302 : List (Fin 30) := [1,13,15,17,19,22,29]
private noncomputable def leaf187 : SignCertificate.Tree 30 := .leaf [(210,box13),(420,box1298),(90,box1299),(60,box1300),(60,box1301),(60,box1302)] [] 210
private theorem checked187 : leaf187.checkCount tally 6 475020 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 29 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1303 : List (Fin 30) := [3,5,8,10,14,18,23]
private noncomputable def pos188 := box1303 :: pos186
private noncomputable def neg188 := box1303 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1303 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1303 ||| a) eq186
private noncomputable def box1304 : List (Fin 30) := [1,7,13,18,21,24,28]
private noncomputable def box1305 : List (Fin 30) := [2,4,12,15,21,25,29]
private noncomputable def box1306 : List (Fin 30) := [2,4,12,16,21,24,29]
private noncomputable def box1307 : List (Fin 30) := [1,7,11,15,20,26,29]
private noncomputable def box1308 : List (Fin 30) := [1,7,9,17,22,26,29]
private noncomputable def box1309 : List (Fin 30) := [1,9,11,18,22,24,28]
private noncomputable def box1310 : List (Fin 30) := [2,8,11,16,19,22,28]
private noncomputable def box1311 : List (Fin 30) := [1,6,12,17,22,26,28]
private noncomputable def leaf189 : SignCertificate.Tree 30 := .leaf [(30,box1304),(210,box13),(270,box1303),(90,box1305),(60,box1306),(30,box1307),(30,box1308),(60,box1309),(60,box1310),(60,box1311)] [] 210
private theorem checked189 : leaf189.checkCount tally 6 475020 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 29 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1312 : List (Fin 30) := [1,3,5,11,19,23,28]
private noncomputable def pos190 := box1312 :: pos188
private noncomputable def neg190 := box1312 :: seedNeg
private noncomputable def mask190 := fullMask 1 box1312 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1312 ||| a) eq188
private noncomputable def box1313 : List (Fin 30) := [8,9,10,13,17,22,26]
private noncomputable def box1314 : List (Fin 30) := [4,7,13,15,18,21,26]
private noncomputable def box1315 : List (Fin 30) := [6,9,13,15,18,22,24]
private noncomputable def box1316 : List (Fin 30) := [2,7,10,14,17,24,29]
private noncomputable def box1317 : List (Fin 30) := [2,8,12,15,18,21,29]
private noncomputable def box1318 : List (Fin 30) := [4,9,10,14,18,22,26]
private noncomputable def box1319 : List (Fin 30) := [4,8,11,15,17,22,26]
private noncomputable def box1320 : List (Fin 30) := [8,9,12,16,18,21,24]
private noncomputable def leaf191 : SignCertificate.Tree 30 := .leaf [(210,box13),(300,box1312),(90,box1313),(30,box1314),(30,box1315),(60,box1316),(60,box1317),(60,box1318),(30,box1319),(30,box1320)] [] 210
private theorem checked191 : leaf191.checkCount tally 6 475020 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 29 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf191 thresholdOK eq188 checked191
private theorem ok190 : SignCertificate.Excludes 29 6 pos188 seedNeg := SignCertificate.splitExcludes box1312 (by decide) region26 ok191
private theorem ok188 : SignCertificate.Excludes 29 6 pos186 seedNeg := SignCertificate.splitExcludes box1303 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 29 6 pos184 seedNeg := SignCertificate.splitExcludes box1298 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 29 6 pos106 seedNeg := SignCertificate.splitExcludes box1288 (by decide) ok186 ok185
private theorem ok106 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box706 (by decide) ok184 ok107
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box14 (by decide) ok106 ok1

theorem region27 : SignCertificate.Excludes 29 6 [[0,4,9,19,23,24,27],[0,2,9,15,19,24,29],[1,4,7,10,14,22,28],[2,5,8,11,15,19,23],[1,5,9,12,17,19,24],[0,8,12,16,18,23,27],[1,4,7,10,14,19,23],[0,5,12,16,19,21,28],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,6,13,16,20,25,27]] := ok0

end MMSConjecture.N30K7
