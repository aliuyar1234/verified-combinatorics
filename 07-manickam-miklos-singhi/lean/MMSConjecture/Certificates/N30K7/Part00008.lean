import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00004
import MMSConjecture.Certificates.N30K7.Part00005
import MMSConjecture.Certificates.N30K7.Part00007

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [1,4,7,14,18,22,26]
private noncomputable def box1 : List (Fin 30) := [2,6,8,11,15,22,25]
private noncomputable def box2 : List (Fin 30) := [0,3,6,13,19,23,29]
private noncomputable def box3 : List (Fin 30) := [1,6,8,11,17,23,25]
private noncomputable def box4 : List (Fin 30) := [2,4,8,11,15,23,25]
private noncomputable def box5 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box6 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box7 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box8 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box9 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9]
private noncomputable def box10 : List (Fin 30) := [0,8,10,16,17,24,27]
private noncomputable def box11 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def seedNeg : List (List (Fin 30)) := [box10,box11]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [2,4,8,11,15,23,25] [1,6,8,11,17,23,25] [0,3,6,13,19,23,29] [2,6,8,11,15,22,25] [1,4,7,14,18,22,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box12 : List (Fin 30) := [0,6,13,14,20,22,27]
private noncomputable def pos0 := box12 :: seedPos
private noncomputable def neg0 := box12 :: seedNeg
private noncomputable def mask0 := fullMask 1 box12 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box12 ||| a) seedEq
private noncomputable def box13 : List (Fin 30) := [3,5,7,11,18,19,21]
private noncomputable def pos1 := box13 :: seedPos
private noncomputable def neg1 := box13 :: neg0
private noncomputable def mask1 := fullMask 1 box13 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box13 ||| a) seedEq
private noncomputable def box14 : List (Fin 30) := [2,6,9,14,21,26,29]
private noncomputable def box15 : List (Fin 30) := [2,4,13,15,22,26,29]
private noncomputable def box16 : List (Fin 30) := [1,8,12,15,23,24,29]
private noncomputable def box17 : List (Fin 30) := [1,8,12,14,22,25,29]
private noncomputable def box18 : List (Fin 30) := [2,7,10,15,21,25,28]
private noncomputable def box19 : List (Fin 30) := [1,9,12,15,22,26,28]
private noncomputable def box20 : List (Fin 30) := [2,4,12,20,24,26,28]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(30,box14),(270,box13),(210,box10),(120,box15),(30,box16),(30,box17),(120,box12),(30,box18),(30,box19),(30,box20)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box21 : List (Fin 30) := [1,5,10,13,17,19,24]
private noncomputable def pos3 := box21 :: pos1
private noncomputable def neg3 := box21 :: neg0
private noncomputable def mask3 := fullMask 1 box21 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box21 ||| a) eq1
private noncomputable def box22 : List (Fin 30) := [3,4,9,16,23,26,29]
private noncomputable def box23 : List (Fin 30) := [3,4,9,15,22,28,29]
private noncomputable def box24 : List (Fin 30) := [3,8,9,12,23,27,28]
private noncomputable def box25 : List (Fin 30) := [3,4,8,19,25,26,29]
private noncomputable def box26 : List (Fin 30) := [4,7,8,12,20,27,29]
private noncomputable def box27 : List (Fin 30) := [4,8,9,12,21,25,28]
private noncomputable def box28 : List (Fin 30) := [2,7,8,15,22,26,29]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(90,box22),(30,box23),(390,box21),(90,box11),(60,box24),(30,box10),(90,box12),(30,box25),(30,box26),(30,box27),(30,box28)] [] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box29 : List (Fin 30) := [0,5,8,13,21,25,28]
private noncomputable def pos5 := box29 :: pos3
private noncomputable def neg5 := box29 :: neg0
private noncomputable def mask5 := fullMask 1 box29 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box29 ||| a) eq3
private noncomputable def box30 : List (Fin 30) := [3,4,7,12,18,21,25]
private noncomputable def pos6 := box30 :: pos3
private noncomputable def neg6 := box30 :: neg5
private noncomputable def mask6 := fullMask 1 box30 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box30 ||| a) eq3
private noncomputable def box31 : List (Fin 30) := [8,11,12,18,19,20,26]
private noncomputable def box32 : List (Fin 30) := [2,10,11,17,18,22,29]
private noncomputable def box33 : List (Fin 30) := [2,6,11,16,21,23,29]
private noncomputable def box34 : List (Fin 30) := [2,8,11,14,20,23,29]
private noncomputable def box35 : List (Fin 30) := [2,9,11,13,19,24,29]
private noncomputable def box36 : List (Fin 30) := [2,6,10,14,19,26,29]
private noncomputable def box37 : List (Fin 30) := [2,10,12,15,17,23,29]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(3390,box30),(1140,box29),(120,box31),(1740,box12),(2280,box10),(270,box32),(150,box33),(870,box34),(450,box35),(810,box36),(180,box37),(300,box11)] [] 2730
private theorem checked7 : leaf7.checkCount tally 6 475020 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq3 checked7
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.splitExcludes box30 (by decide) region4 ok7
private noncomputable def box38 : List (Fin 30) := [2,3,7,9,15,24,29]
private noncomputable def pos9 := box38 :: pos5
private noncomputable def neg9 := box38 :: neg0
private noncomputable def mask9 := fullMask 1 box38 ||| mask5
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box38 ||| a) eq5
private noncomputable def box39 : List (Fin 30) := [6,9,11,13,18,25,26]
private noncomputable def box40 : List (Fin 30) := [4,8,11,17,19,22,26]
private noncomputable def box41 : List (Fin 30) := [4,8,10,16,21,23,26]
private noncomputable def box42 : List (Fin 30) := [4,8,12,14,20,23,26]
private noncomputable def box43 : List (Fin 30) := [4,9,11,17,21,23,25]
private noncomputable def box44 : List (Fin 30) := [4,9,11,16,18,23,26]
private noncomputable def box45 : List (Fin 30) := [4,8,11,16,18,24,26]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(210,box38),(180,box11),(30,box39),(180,box12),(60,box10),(30,box40),(30,box41),(30,box42),(60,box43),(30,box44),(60,box45)] [] 210
private theorem checked10 : leaf10.checkCount tally 6 475020 mask5 pos5 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos5 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq5 checked10
private noncomputable def box46 : List (Fin 30) := [0,7,9,17,22,23,25]
private noncomputable def pos11 := box46 :: pos9
private noncomputable def neg11 := box46 :: neg0
private noncomputable def mask11 := fullMask 1 box46 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box46 ||| a) eq9
private noncomputable def box47 : List (Fin 30) := [0,7,10,13,17,23,28]
private noncomputable def pos12 := box47 :: pos9
private noncomputable def neg12 := box47 :: neg11
private noncomputable def mask12 := fullMask 1 box47 ||| mask9
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box47 ||| a) eq9
private noncomputable def box48 : List (Fin 30) := [3,6,8,12,14,20,26]
private noncomputable def pos13 := box48 :: pos9
private noncomputable def neg13 := box48 :: neg12
private noncomputable def mask13 := fullMask 1 box48 ||| mask9
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box48 ||| a) eq9
private noncomputable def box49 : List (Fin 30) := [2,9,14,15,19,23,27]
private noncomputable def box50 : List (Fin 30) := [4,5,13,15,21,24,27]
private noncomputable def box51 : List (Fin 30) := [2,4,11,18,21,25,29]
private noncomputable def box52 : List (Fin 30) := [2,4,10,19,22,25,29]
private noncomputable def box53 : List (Fin 30) := [2,5,11,15,22,24,29]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(30,box49),(30,box50),(510,box48),(300,box11),(210,box51),(90,box52),(180,box46),(210,box10),(150,box47),(90,box53)] [] 420
private theorem checked14 : leaf14.checkCount tally 6 475020 mask9 pos9 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos9 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq9 checked14
private noncomputable def box54 : List (Fin 30) := [2,3,9,11,20,24,26]
private noncomputable def pos15 := box54 :: pos13
private noncomputable def neg15 := box54 :: neg12
private noncomputable def mask15 := fullMask 1 box54 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box54 ||| a) eq13
private noncomputable def box55 : List (Fin 30) := [4,8,12,13,19,22,27]
private noncomputable def box56 : List (Fin 30) := [4,6,10,16,17,22,29]
private noncomputable def box57 : List (Fin 30) := [5,7,8,14,18,24,29]
private noncomputable def box58 : List (Fin 30) := [5,6,12,14,18,24,27]
private noncomputable def box59 : List (Fin 30) := [4,6,8,15,18,25,29]
private noncomputable def box60 : List (Fin 30) := [4,6,13,15,18,23,27]
private noncomputable def box61 : List (Fin 30) := [4,7,13,15,17,22,27]
private noncomputable def box62 : List (Fin 30) := [6,7,13,15,17,19,29]
private noncomputable def box63 : List (Fin 30) := [5,7,13,16,19,22,25]
private noncomputable def leaf16 : SignCertificate.Tree 30 := .leaf [(1680,box11),(2550,box54),(30,box55),(30,box56),(270,box10),(1650,box47),(150,box57),(330,box46),(690,box12),(150,box58),(840,box59),(330,box60),(600,box61),(270,box62),(330,box63)] [] 2310
private theorem checked16 : leaf16.checkCount tally 6 475020 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 29 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box64 : List (Fin 30) := [2,4,6,15,18,22,27]
private noncomputable def pos17 := box64 :: pos15
private noncomputable def neg17 := box64 :: neg12
private noncomputable def mask17 := fullMask 1 box64 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box64 ||| a) eq15
private noncomputable def box65 : List (Fin 30) := [3,7,11,12,20,23,29]
private noncomputable def box66 : List (Fin 30) := [3,8,11,16,19,24,26]
private noncomputable def box67 : List (Fin 30) := [3,8,11,14,21,25,26]
private noncomputable def box68 : List (Fin 30) := [3,9,11,14,20,25,26]
private noncomputable def box69 : List (Fin 30) := [3,8,9,14,16,26,29]
private noncomputable def box70 : List (Fin 30) := [5,8,12,14,19,23,25]
private noncomputable def box71 : List (Fin 30) := [5,9,11,14,20,21,26]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(150,box11),(210,box64),(30,box65),(210,box47),(60,box46),(30,box66),(30,box67),(90,box68),(30,box69),(30,box70),(30,box71)] [] 210
private theorem checked18 : leaf18.checkCount tally 6 475020 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box72 : List (Fin 30) := [0,4,10,14,21,25,28]
private noncomputable def pos19 := box72 :: pos17
private noncomputable def neg19 := box72 :: neg12
private noncomputable def mask19 : Nat := unionDigits% 30 1 1 seedMask [3,5,7,11,18,19,21] [1,5,10,13,17,19,24] [0,5,8,13,21,25,28] [2,3,7,9,15,24,29] [3,6,8,12,14,20,26] [2,3,9,11,20,24,26] [2,4,6,15,18,22,27] [0,4,10,14,21,25,28]
private theorem cached19 : fullMask 1 box72 ||| mask17 = mask19 := by decide +kernel
private theorem eq19 : fullUnion 1 pos19 = mask19 := (congrArg (fun a => fullMask 1 box72 ||| a) eq17).trans cached19
private noncomputable def box73 : List (Fin 30) := [3,4,6,11,15,21,29]
private noncomputable def pos20 := box73 :: pos17
private noncomputable def neg20 := box73 :: neg19
private noncomputable def mask20 : Nat := unionDigits% 30 1 1 seedMask [3,5,7,11,18,19,21] [1,5,10,13,17,19,24] [0,5,8,13,21,25,28] [2,3,7,9,15,24,29] [3,6,8,12,14,20,26] [2,3,9,11,20,24,26] [2,4,6,15,18,22,27] [3,4,6,11,15,21,29]
private theorem cached20 : fullMask 1 box73 ||| mask17 = mask20 := by decide +kernel
private theorem eq20 : fullUnion 1 pos20 = mask20 := (congrArg (fun a => fullMask 1 box73 ||| a) eq17).trans cached20
private noncomputable def box74 : List (Fin 30) := [5,9,12,17,19,20,25]
private noncomputable def box75 : List (Fin 30) := [2,5,10,14,20,26,29]
private noncomputable def box76 : List (Fin 30) := [2,9,13,14,18,26,27]
private noncomputable def box77 : List (Fin 30) := [3,8,12,14,19,25,26]
private noncomputable def box78 : List (Fin 30) := [3,8,10,17,19,25,26]
private noncomputable def box79 : List (Fin 30) := [2,9,13,16,19,24,26]
private noncomputable def box80 : List (Fin 30) := [2,9,12,17,20,23,26]
private noncomputable def box81 : List (Fin 30) := [2,8,11,14,20,26,27]
private noncomputable def box82 : List (Fin 30) := [5,8,14,15,18,20,26]
private noncomputable def box83 : List (Fin 30) := [5,8,13,16,18,20,26]
private noncomputable def box84 : List (Fin 30) := [2,8,13,17,19,24,26]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(270,box72),(1170,box73),(360,box12),(630,box46),(210,box74),(630,box11),(90,box75),(150,box76),(360,box47),(510,box10),(60,box77),(30,box78),(60,box79),(210,box80),(240,box81),(90,box82),(60,box83),(270,box84)] [] 1260
private theorem checked21 : leaf21.checkCount tally 6 475020 mask17 pos17 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos17 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq17 checked21
private noncomputable def box85 : List (Fin 30) := [2,6,11,13,15,20,26]
private noncomputable def pos22 := box85 :: pos20
private noncomputable def neg22 := box85 :: neg19
private noncomputable def mask22 := fullMask 1 box85 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box85 ||| a) eq20
private noncomputable def box86 : List (Fin 30) := [3,5,9,17,19,24,29]
private noncomputable def box87 : List (Fin 30) := [4,5,8,17,20,24,29]
private noncomputable def box88 : List (Fin 30) := [3,4,8,16,22,27,29]
private noncomputable def box89 : List (Fin 30) := [4,8,9,12,18,23,29]
private noncomputable def box90 : List (Fin 30) := [3,5,11,14,19,24,29]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(90,box72),(270,box85),(60,box86),(30,box87),(120,box46),(90,box11),(90,box10),(30,box47),(60,box88),(30,box89),(30,box90)] [] 210
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box91 : List (Fin 30) := [3,8,10,12,16,17,21]
private noncomputable def pos24 := box91 :: pos22
private noncomputable def neg24 := box91 :: neg19
private noncomputable def mask24 := fullMask 1 box91 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box91 ||| a) eq22
private noncomputable def box92 : List (Fin 30) := [5,6,7,17,20,26,28]
private noncomputable def box93 : List (Fin 30) := [2,5,9,15,19,27,29]
private noncomputable def box94 : List (Fin 30) := [2,6,9,14,19,26,29]
private noncomputable def box95 : List (Fin 30) := [2,4,11,15,20,26,29]
private noncomputable def box96 : List (Fin 30) := [2,5,7,19,22,26,29]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(150,box72),(240,box91),(90,box46),(30,box11),(30,box92),(150,box12),(60,box93),(30,box94),(30,box95),(90,box96)] [] 210
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box97 : List (Fin 30) := [2,4,5,9,20,25,29]
private noncomputable def pos26 := box97 :: pos24
private noncomputable def neg26 := box97 :: neg19
private noncomputable def mask26 := fullMask 1 box97 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box97 ||| a) eq24
private noncomputable def box98 : List (Fin 30) := [3,7,14,15,18,24,26]
private noncomputable def box99 : List (Fin 30) := [3,9,13,15,18,22,26]
private noncomputable def box100 : List (Fin 30) := [3,8,12,15,19,23,26]
private noncomputable def box101 : List (Fin 30) := [3,6,11,15,19,22,28]
private noncomputable def box102 : List (Fin 30) := [3,9,11,15,20,22,26]
private noncomputable def box103 : List (Fin 30) := [5,8,11,14,19,21,26]
private noncomputable def box104 : List (Fin 30) := [6,8,13,14,18,21,25]
private noncomputable def box105 : List (Fin 30) := [5,8,12,14,18,22,25]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(420,box97),(210,box11),(180,box12),(30,box46),(300,box47),(240,box10),(120,box98),(30,box99),(150,box100),(30,box101),(90,box102),(30,box103),(30,box104),(60,box105)] [(120,box29)] 420
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box106 : List (Fin 30) := [2,3,6,11,15,27,29]
private noncomputable def pos28 := box106 :: pos26
private noncomputable def neg28 := box106 :: neg19
private noncomputable def mask28 := fullMask 1 box106 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box106 ||| a) eq26
private noncomputable def box107 : List (Fin 30) := [5,8,13,16,18,21,24]
private noncomputable def box108 : List (Fin 30) := [4,10,13,16,17,20,26]
private noncomputable def box109 : List (Fin 30) := [4,8,12,17,18,20,26]
private noncomputable def box110 : List (Fin 30) := [4,9,12,14,18,21,26]
private noncomputable def box111 : List (Fin 30) := [3,7,13,14,19,24,26]
private noncomputable def box112 : List (Fin 30) := [5,8,13,15,17,20,26]
private noncomputable def box113 : List (Fin 30) := [4,10,12,14,20,23,24]
private noncomputable def box114 : List (Fin 30) := [4,8,10,14,19,23,26]
private noncomputable def box115 : List (Fin 30) := [4,7,11,14,18,24,26]
private noncomputable def box116 : List (Fin 30) := [2,10,13,16,20,23,25]
private noncomputable def box117 : List (Fin 30) := [2,8,14,17,19,22,26]
private noncomputable def box118 : List (Fin 30) := [5,10,13,14,19,20,25]
private noncomputable def box119 : List (Fin 30) := [4,8,13,15,20,22,24]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(1590,box106),(120,box107),(1410,box11),(90,box12),(480,box47),(1500,box46),(90,box108),(300,box109),(270,box110),(90,box111),(30,box112),(90,box113),(630,box114),(240,box115),(60,box116),(30,box117),(240,box118),(60,box119)] [(120,box29)] 1680
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box120 : List (Fin 30) := [2,3,11,13,16,19,29]
private noncomputable def pos30 := box120 :: pos28
private noncomputable def neg30 := box120 :: neg19
private noncomputable def mask30 := fullMask 1 box120 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box120 ||| a) eq28
private noncomputable def box121 : List (Fin 30) := [5,6,12,15,18,23,26]
private noncomputable def box122 : List (Fin 30) := [5,6,8,15,21,24,27]
private noncomputable def box123 : List (Fin 30) := [4,7,9,15,18,23,27]
private noncomputable def box124 : List (Fin 30) := [4,6,8,17,20,24,27]
private noncomputable def box125 : List (Fin 30) := [4,6,8,15,20,23,28]
private noncomputable def box126 : List (Fin 30) := [5,8,9,14,18,24,26]
private noncomputable def box127 : List (Fin 30) := [5,8,10,12,20,24,26]
private noncomputable def box128 : List (Fin 30) := [4,7,12,15,18,21,26]
private noncomputable def box129 : List (Fin 30) := [6,7,12,15,18,20,26]
private noncomputable def box130 : List (Fin 30) := [5,8,9,12,18,25,27]
private noncomputable def box131 : List (Fin 30) := [4,8,10,12,18,24,27]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(450,box72),(630,box46),(90,box47),(60,box10),(270,box12),(180,box11),(840,box120),(180,box121),(150,box122),(30,box123),(90,box124),(120,box125),(30,box126),(150,box127),(60,box128),(30,box129),(150,box130),(90,box131)] [] 840
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box132 : List (Fin 30) := [1,3,9,15,22,24,25]
private noncomputable def pos32 := box132 :: pos30
private noncomputable def neg32 := box132 :: neg19
private noncomputable def mask32 := fullMask 1 box132 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box132 ||| a) eq30
private noncomputable def box133 : List (Fin 30) := [4,6,8,12,18,26,29]
private noncomputable def box134 : List (Fin 30) := [5,7,8,13,19,26,27]
private noncomputable def box135 : List (Fin 30) := [4,6,11,14,18,20,29]
private noncomputable def box136 : List (Fin 30) := [4,8,11,14,18,21,26]
private noncomputable def box137 : List (Fin 30) := [4,7,11,16,18,20,27]
private noncomputable def box138 : List (Fin 30) := [4,8,11,17,18,20,26]
private noncomputable def box139 : List (Fin 30) := [2,6,10,16,20,25,27]
private noncomputable def box140 : List (Fin 30) := [2,6,10,12,19,27,29]
private noncomputable def box141 : List (Fin 30) := [2,5,8,16,20,26,29]
private noncomputable def box142 : List (Fin 30) := [2,5,10,14,19,26,29]
private noncomputable def box143 : List (Fin 30) := [4,6,11,15,19,21,27]
private noncomputable def box144 : List (Fin 30) := [2,6,11,17,20,23,27]
private noncomputable def box145 : List (Fin 30) := [5,8,11,14,17,20,27]
private noncomputable def box146 : List (Fin 30) := [6,7,12,14,19,20,26]
private noncomputable def box147 : List (Fin 30) := [6,8,11,14,18,19,27]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(1050,box132),(240,box12),(630,box11),(750,box47),(270,box133),(60,box134),(120,box135),(360,box136),(210,box137),(30,box138),(90,box139),(120,box140),(120,box141),(90,box142),(60,box143),(60,box144),(150,box145),(30,box146),(60,box147)] [] 1050
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box148 : List (Fin 30) := [2,5,9,16,18,21,24]
private noncomputable def pos34 := box148 :: pos32
private noncomputable def neg34 := box148 :: neg19
private noncomputable def mask34 := fullMask 1 box148 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box148 ||| a) eq32
private noncomputable def box149 : List (Fin 30) := [3,7,11,12,19,26,27]
private noncomputable def box150 : List (Fin 30) := [3,6,8,14,17,26,29]
private noncomputable def box151 : List (Fin 30) := [4,8,10,12,18,20,29]
private noncomputable def box152 : List (Fin 30) := [1,8,12,18,20,25,26]
private noncomputable def box153 : List (Fin 30) := [3,8,12,15,19,22,25]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(210,box148),(120,box12),(150,box72),(120,box47),(90,box149),(90,box150),(60,box151),(30,box152),(30,box153)] [] 210
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box154 : List (Fin 30) := [3,5,8,12,18,24,26]
private noncomputable def pos36 := box154 :: pos34
private noncomputable def neg36 := box154 :: neg19
private noncomputable def mask36 : Nat := unionDigits% 30 1 1 mask20 [2,6,11,13,15,20,26] [3,8,10,12,16,17,21] [2,4,5,9,20,25,29] [2,3,6,11,15,27,29] [2,3,11,13,16,19,29] [1,3,9,15,22,24,25] [2,5,9,16,18,21,24] [3,5,8,12,18,24,26]
private theorem cached36 : fullMask 1 box154 ||| mask34 = mask36 := by decide +kernel
private theorem eq36 : fullUnion 1 pos36 = mask36 := (congrArg (fun a => fullMask 1 box154 ||| a) eq34).trans cached36
private noncomputable def box155 : List (Fin 30) := [4,9,11,15,16,20,27]
private noncomputable def box156 : List (Fin 30) := [2,6,11,15,20,25,27]
private noncomputable def box157 : List (Fin 30) := [2,4,9,15,20,27,29]
private noncomputable def box158 : List (Fin 30) := [2,8,11,14,18,21,29]
private noncomputable def box159 : List (Fin 30) := [2,8,11,15,19,22,27]
private noncomputable def box160 : List (Fin 30) := [2,6,11,16,20,22,28]
private noncomputable def box161 : List (Fin 30) := [2,6,9,14,18,25,29]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(60,box155),(120,box72),(120,box11),(90,box46),(210,box154),(120,box47),(60,box12),(30,box156),(30,box157),(30,box158),(30,box159),(30,box160),(30,box161)] [(60,box29)] 210
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box162 : List (Fin 30) := [1,2,6,18,20,25,29]
private noncomputable def pos38 := box162 :: pos36
private noncomputable def neg38 := box162 :: neg19
private noncomputable def mask38 := fullMask 1 box162 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box162 ||| a) eq36
private noncomputable def box163 : List (Fin 30) := [5,9,12,14,16,21,24]
private noncomputable def box164 : List (Fin 30) := [3,7,11,14,19,23,26]
private noncomputable def box165 : List (Fin 30) := [3,9,11,13,19,23,26]
private noncomputable def box166 : List (Fin 30) := [4,9,11,15,17,22,24]
private noncomputable def box167 : List (Fin 30) := [4,7,11,15,19,23,24]
private noncomputable def box168 : List (Fin 30) := [5,8,9,13,16,22,27]
private noncomputable def box169 : List (Fin 30) := [4,5,10,16,19,23,27]
private noncomputable def box170 : List (Fin 30) := [3,5,11,16,19,24,27]
private noncomputable def box171 : List (Fin 30) := [4,8,12,14,15,21,27]
private noncomputable def box172 : List (Fin 30) := [3,9,10,15,16,23,27]
private noncomputable def box173 : List (Fin 30) := [4,8,10,12,16,24,27]
private noncomputable def box174 : List (Fin 30) := [3,7,12,15,17,23,26]
private noncomputable def box175 : List (Fin 30) := [3,8,10,12,19,24,27]
private noncomputable def box176 : List (Fin 30) := [3,5,12,15,22,25,26]
private noncomputable def box177 : List (Fin 30) := [3,8,12,15,21,22,24]
private noncomputable def box178 : List (Fin 30) := [5,8,10,13,16,23,26]
private noncomputable def box179 : List (Fin 30) := [5,7,11,13,18,21,26]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(2550,box72),(9030,box162),(4050,box47),(540,box163),(3630,box164),(390,box165),(3840,box166),(30,box167),(3870,box168),(210,box169),(960,box170),(2430,box11),(2310,box171),(390,box172),(90,box173),(1140,box174),(1200,box175),(300,box176),(1020,box177),(540,box178),(180,box179)] [] 9030
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box180 : List (Fin 30) := [1,3,5,15,24,26,29]
private noncomputable def pos40 := box180 :: pos38
private noncomputable def neg40 := box180 :: neg19
private noncomputable def mask40 := fullMask 1 box180 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box180 ||| a) eq38
private noncomputable def box181 : List (Fin 30) := [3,6,12,15,19,22,26]
private noncomputable def box182 : List (Fin 30) := [4,8,10,14,18,21,25]
private noncomputable def box183 : List (Fin 30) := [3,6,11,17,18,21,27]
private noncomputable def box184 : List (Fin 30) := [4,6,11,14,19,20,27]
private noncomputable def box185 : List (Fin 30) := [2,6,9,12,20,24,29]
private noncomputable def box186 : List (Fin 30) := [2,8,11,15,19,22,26]
private noncomputable def box187 : List (Fin 30) := [2,8,12,14,18,21,27]
private noncomputable def box188 : List (Fin 30) := [3,9,11,14,18,22,25]
private noncomputable def box189 : List (Fin 30) := [2,7,9,16,20,23,27]
private noncomputable def box190 : List (Fin 30) := [4,6,9,16,18,20,28]
private noncomputable def box191 : List (Fin 30) := [5,8,11,16,18,20,23]
private noncomputable def box192 : List (Fin 30) := [4,9,10,13,16,20,27]
private noncomputable def box193 : List (Fin 30) := [4,8,11,13,16,20,27]
private noncomputable def box194 : List (Fin 30) := [3,8,12,17,18,20,25]
private noncomputable def box195 : List (Fin 30) := [4,6,11,15,19,22,25]
private noncomputable def box196 : List (Fin 30) := [2,9,12,16,19,21,25]
private noncomputable def box197 : List (Fin 30) := [4,7,10,14,18,22,25]
private noncomputable def leaf41 : SignCertificate.Tree 30 := .leaf [(30,box181),(690,box47),(270,box46),(240,box182),(90,box183),(180,box184),(240,box11),(780,box180),(270,box185),(240,box186),(360,box187),(120,box188),(60,box189),(120,box190),(30,box191),(90,box192),(120,box12),(150,box193),(30,box194),(240,box195),(120,box196),(30,box197)] [] 1050
private theorem checked41 : leaf41.checkCount tally 6 475020 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 29 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box198 : List (Fin 30) := [3,9,10,13,15,23,24]
private noncomputable def pos42 := box198 :: pos40
private noncomputable def neg42 := box198 :: neg19
private noncomputable def mask42 := fullMask 1 box198 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box198 ||| a) eq40
private noncomputable def box199 : List (Fin 30) := [3,4,9,16,18,24,29]
private noncomputable def box200 : List (Fin 30) := [2,5,11,16,20,23,27]
private noncomputable def box201 : List (Fin 30) := [2,6,10,16,20,22,27]
private noncomputable def box202 : List (Fin 30) := [1,4,11,15,20,25,29]
private noncomputable def box203 : List (Fin 30) := [2,6,8,15,17,24,29]
private noncomputable def box204 : List (Fin 30) := [3,8,10,13,19,20,27]
private noncomputable def box205 : List (Fin 30) := [3,8,9,13,18,20,28]
private noncomputable def box206 : List (Fin 30) := [4,7,8,14,17,22,27]
private noncomputable def box207 : List (Fin 30) := [2,6,8,13,18,25,29]
private noncomputable def box208 : List (Fin 30) := [4,7,10,13,18,20,26]
private noncomputable def box209 : List (Fin 30) := [2,6,8,12,18,26,29]
private noncomputable def box210 : List (Fin 30) := [4,6,11,13,19,21,26]
private noncomputable def box211 : List (Fin 30) := [1,7,11,15,18,24,27]
private noncomputable def box212 : List (Fin 30) := [3,4,8,15,19,25,29]
private noncomputable def box213 : List (Fin 30) := [3,7,11,15,17,21,26]
private noncomputable def box214 : List (Fin 30) := [3,7,11,14,17,22,26]
private noncomputable def box215 : List (Fin 30) := [3,8,11,15,18,20,25]
private noncomputable def box216 : List (Fin 30) := [2,5,9,16,19,24,28]
private noncomputable def box217 : List (Fin 30) := [3,4,11,17,19,24,27]
private noncomputable def box218 : List (Fin 30) := [3,5,9,11,18,26,29]
private noncomputable def box219 : List (Fin 30) := [1,8,11,17,19,22,26]
private noncomputable def box220 : List (Fin 30) := [1,5,9,14,19,26,29]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(120,box199),(420,box200),(30,box201),(540,box46),(120,box202),(270,box203),(60,box204),(30,box205),(840,box11),(570,box198),(120,box206),(60,box207),(270,box208),(630,box209),(30,box210),(540,box72),(450,box12),(240,box211),(120,box212),(60,box213),(240,box214),(90,box215),(60,box216),(150,box217),(30,box218),(90,box219),(120,box220)] [] 1470
private theorem checked43 : leaf43.checkCount tally 6 475020 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box221 : List (Fin 30) := [1,8,9,16,19,22,27]
private noncomputable def box222 : List (Fin 30) := [1,8,9,15,17,22,28]
private noncomputable def box223 : List (Fin 30) := [2,3,11,16,22,25,27]
private noncomputable def box224 : List (Fin 30) := [4,6,7,11,18,21,29]
private noncomputable def box225 : List (Fin 30) := [4,5,7,14,18,21,29]
private noncomputable def box226 : List (Fin 30) := [3,4,13,14,20,24,26]
private noncomputable def box227 : List (Fin 30) := [3,9,12,13,18,20,25]
private noncomputable def box228 : List (Fin 30) := [3,8,11,13,19,20,26]
private noncomputable def box229 : List (Fin 30) := [2,5,10,16,20,25,26]
private noncomputable def box230 : List (Fin 30) := [2,5,12,14,17,20,29]
private noncomputable def box231 : List (Fin 30) := [2,7,12,14,19,20,26]
private noncomputable def box232 : List (Fin 30) := [1,6,8,15,17,24,29]
private noncomputable def box233 : List (Fin 30) := [1,5,12,15,22,24,26]
private noncomputable def box234 : List (Fin 30) := [1,6,10,14,19,24,27]
private noncomputable def box235 : List (Fin 30) := [3,5,8,15,20,23,27]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(30,box221),(30,box222),(90,box223),(120,box224),(90,box225),(60,box226),(90,box227),(30,box228),(60,box229),(60,box230),(210,box231),(30,box46),(150,box72),(240,box47),(150,box232),(60,box233),(150,box234),(150,box235)] [] 420
private theorem checked44 : leaf44.checkCount tally 6 475020 mask42 pos42 neg19 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq42 checked44
private theorem ok42 : SignCertificate.Excludes 29 6 pos40 neg19 := SignCertificate.splitExcludes box198 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg19 := SignCertificate.splitExcludes box180 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg19 := SignCertificate.splitExcludes box162 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg19 := SignCertificate.splitExcludes box154 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg19 := SignCertificate.splitExcludes box148 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg19 := SignCertificate.splitExcludes box132 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg19 := SignCertificate.splitExcludes box120 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg19 := SignCertificate.splitExcludes box106 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg19 := SignCertificate.splitExcludes box97 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg19 := SignCertificate.splitExcludes box91 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg19 := SignCertificate.splitExcludes box85 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.splitExcludes box73 (by decide) ok22 ok21
private noncomputable def box236 : List (Fin 30) := [2,4,6,8,14,27,29]
private noncomputable def pos45 := box236 :: pos19
private noncomputable def neg45 := box236 :: neg12
private noncomputable def mask45 := fullMask 1 box236 ||| mask19
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box236 ||| a) eq19
private noncomputable def box237 : List (Fin 30) := [3,7,11,15,20,24,26]
private noncomputable def box238 : List (Fin 30) := [3,12,13,15,18,23,25]
private noncomputable def box239 : List (Fin 30) := [5,10,11,15,18,20,26]
private noncomputable def box240 : List (Fin 30) := [3,9,13,15,19,21,26]
private noncomputable def box241 : List (Fin 30) := [4,11,13,17,18,20,25]
private noncomputable def box242 : List (Fin 30) := [3,11,12,14,18,23,26]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(210,box11),(60,box47),(210,box236),(90,box237),(210,box46),(30,box238),(30,box239),(60,box240),(30,box241),(30,box242)] [(30,box29),(30,box72)] 210
private theorem checked46 : leaf46.checkCount tally 6 475020 mask19 pos19 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos19 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq19 checked46
private noncomputable def box243 : List (Fin 30) := [2,6,11,13,14,19,26]
private noncomputable def pos47 := box243 :: pos45
private noncomputable def neg47 := box243 :: neg12
private noncomputable def mask47 := fullMask 1 box243 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box243 ||| a) eq45
private noncomputable def box244 : List (Fin 30) := [3,4,11,15,22,24,29]
private noncomputable def box245 : List (Fin 30) := [3,4,10,19,22,25,28]
private noncomputable def box246 : List (Fin 30) := [3,5,9,15,20,24,29]
private noncomputable def box247 : List (Fin 30) := [3,4,10,16,20,25,29]
private noncomputable def box248 : List (Fin 30) := [4,5,9,15,18,24,29]
private noncomputable def box249 : List (Fin 30) := [3,4,8,17,21,27,29]
private noncomputable def box250 : List (Fin 30) := [4,5,8,12,22,27,29]
private noncomputable def box251 : List (Fin 30) := [4,5,10,12,18,27,29]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(240,box11),(480,box243),(60,box244),(60,box245),(120,box47),(150,box10),(330,box46),(60,box246),(30,box247),(60,box248),(150,box249),(30,box250),(30,box251)] [] 420
private theorem checked48 : leaf48.checkCount tally 6 475020 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box252 : List (Fin 30) := [3,4,10,11,18,24,26]
private noncomputable def pos49 := box252 :: pos47
private noncomputable def neg49 := box252 :: neg12
private noncomputable def mask49 := fullMask 1 box252 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box252 ||| a) eq47
private noncomputable def box253 : List (Fin 30) := [2,7,8,15,20,25,29]
private noncomputable def box254 : List (Fin 30) := [2,8,9,15,17,25,29]
private noncomputable def box255 : List (Fin 30) := [4,8,9,14,15,24,29]
private noncomputable def box256 : List (Fin 30) := [2,5,8,15,21,27,29]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(60,box47),(90,box46),(210,box252),(180,box12),(210,box11),(60,box253),(60,box254),(60,box255),(30,box256)] [(60,box72)] 210
private theorem checked50 : leaf50.checkCount tally 6 475020 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box257 : List (Fin 30) := [4,7,9,10,15,17,25]
private noncomputable def pos51 := box257 :: pos49
private noncomputable def neg51 := box257 :: neg12
private noncomputable def mask51 := fullMask 1 box257 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box257 ||| a) eq49
private noncomputable def box258 : List (Fin 30) := [2,3,8,20,24,28,29]
private noncomputable def box259 : List (Fin 30) := [2,3,11,18,22,26,29]
private noncomputable def box260 : List (Fin 30) := [3,7,8,14,23,24,28]
private noncomputable def box261 : List (Fin 30) := [2,5,8,17,23,24,29]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(240,box257),(180,box11),(60,box46),(210,box12),(30,box258),(150,box259),(30,box260),(30,box261)] [(30,box72)] 210
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box262 : List (Fin 30) := [2,5,8,12,15,18,29]
private noncomputable def pos53 := box262 :: pos51
private noncomputable def neg53 := box262 :: neg12
private noncomputable def mask53 := fullMask 1 box262 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box262 ||| a) eq51
private noncomputable def box263 : List (Fin 30) := [3,4,12,16,19,26,28]
private noncomputable def box264 : List (Fin 30) := [2,4,11,19,21,25,28]
private noncomputable def box265 : List (Fin 30) := [3,4,11,18,21,24,28]
private noncomputable def box266 : List (Fin 30) := [1,4,11,16,22,26,29]
private noncomputable def box267 : List (Fin 30) := [4,10,11,15,19,20,26]
private noncomputable def box268 : List (Fin 30) := [3,8,11,16,20,21,26]
private noncomputable def box269 : List (Fin 30) := [3,9,11,16,19,21,26]
private noncomputable def box270 : List (Fin 30) := [3,6,11,16,20,25,26]
private noncomputable def box271 : List (Fin 30) := [4,9,11,14,16,25,26]
private noncomputable def box272 : List (Fin 30) := [3,4,10,16,23,25,28]
private noncomputable def box273 : List (Fin 30) := [3,4,10,18,20,26,28]
private noncomputable def box274 : List (Fin 30) := [4,7,10,14,19,24,26]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(1560,box262),(960,box46),(60,box263),(120,box264),(510,box265),(1230,box12),(120,box266),(120,box267),(210,box268),(90,box269),(420,box270),(90,box271),(90,box272),(300,box273),(450,box10),(450,box47),(270,box274),(150,box11)] [] 1680
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box275 : List (Fin 30) := [1,4,11,14,21,22,25]
private noncomputable def pos55 := box275 :: pos53
private noncomputable def neg55 := box275 :: neg12
private noncomputable def mask55 := fullMask 1 box275 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box275 ||| a) eq53
private noncomputable def box276 : List (Fin 30) := [2,6,10,17,19,26,27]
private noncomputable def box277 : List (Fin 30) := [3,4,10,15,20,25,29]
private noncomputable def box278 : List (Fin 30) := [3,4,9,15,20,26,29]
private noncomputable def box279 : List (Fin 30) := [6,8,12,15,18,19,26]
private noncomputable def box280 : List (Fin 30) := [6,8,10,13,19,20,27]
private noncomputable def box281 : List (Fin 30) := [2,6,9,14,20,27,28]
private noncomputable def box282 : List (Fin 30) := [5,8,10,14,16,20,28]
private noncomputable def box283 : List (Fin 30) := [3,5,9,15,19,26,28]
private noncomputable def box284 : List (Fin 30) := [3,5,9,14,18,25,29]
private noncomputable def box285 : List (Fin 30) := [3,6,9,16,20,24,27]
private noncomputable def box286 : List (Fin 30) := [2,6,8,15,19,26,29]
private noncomputable def box287 : List (Fin 30) := [4,6,8,15,20,26,27]
private noncomputable def box288 : List (Fin 30) := [2,6,10,12,19,26,29]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(30,box276),(570,box11),(570,box10),(1260,box47),(150,box277),(210,box278),(1710,box275),(60,box279),(30,box280),(150,box281),(60,box282),(240,box283),(390,box284),(270,box285),(330,box286),(210,box287),(180,box288)] [(1020,box72)] 1260
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box289 : List (Fin 30) := [3,4,7,9,17,24,29]
private noncomputable def pos57 := box289 :: pos55
private noncomputable def neg57 := box289 :: neg12
private noncomputable def mask57 := fullMask 1 box289 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box289 ||| a) eq55
private noncomputable def box290 : List (Fin 30) := [2,10,12,15,19,24,25]
private noncomputable def box291 : List (Fin 30) := [2,10,11,14,22,23,26]
private noncomputable def box292 : List (Fin 30) := [2,8,11,15,21,23,26]
private noncomputable def box293 : List (Fin 30) := [3,9,13,15,16,23,26]
private noncomputable def box294 : List (Fin 30) := [2,5,11,15,23,26,27]
private noncomputable def box295 : List (Fin 30) := [2,6,10,19,22,25,26]
private noncomputable def box296 : List (Fin 30) := [2,6,11,15,17,26,28]
private noncomputable def box297 : List (Fin 30) := [4,6,11,16,18,23,26]
private noncomputable def box298 : List (Fin 30) := [1,6,11,15,18,26,29]
private noncomputable def box299 : List (Fin 30) := [1,10,13,15,20,25,26]
private noncomputable def box300 : List (Fin 30) := [2,8,11,17,18,25,26]
private noncomputable def box301 : List (Fin 30) := [5,8,11,15,18,20,25]
private noncomputable def box302 : List (Fin 30) := [2,10,12,14,18,25,26]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(360,box47),(270,box10),(30,box46),(1410,box289),(1050,box11),(270,box290),(1140,box12),(300,box291),(450,box292),(30,box293),(60,box294),(90,box295),(60,box296),(120,box297),(60,box298),(30,box299),(120,box300),(300,box301),(150,box302)] [] 1470
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box303 : List (Fin 30) := [1,4,9,11,16,25,29]
private noncomputable def pos59 := box303 :: pos57
private noncomputable def neg59 := box303 :: neg12
private noncomputable def mask59 : Nat := unionDigits% 30 1 1 mask19 [2,4,6,8,14,27,29] [2,6,11,13,14,19,26] [3,4,10,11,18,24,26] [4,7,9,10,15,17,25] [2,5,8,12,15,18,29] [1,4,11,14,21,22,25] [3,4,7,9,17,24,29] [1,4,9,11,16,25,29]
private theorem cached59 : fullMask 1 box303 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box303 ||| a) eq57).trans cached59
private noncomputable def box304 : List (Fin 30) := [2,5,12,18,20,23,27]
private noncomputable def box305 : List (Fin 30) := [3,8,14,15,18,23,24]
private noncomputable def box306 : List (Fin 30) := [4,5,8,15,21,24,28]
private noncomputable def box307 : List (Fin 30) := [3,6,8,14,22,24,28]
private noncomputable def box308 : List (Fin 30) := [3,7,10,15,19,23,26]
private noncomputable def box309 : List (Fin 30) := [3,7,12,15,18,22,26]
private noncomputable def box310 : List (Fin 30) := [2,8,12,15,18,21,27]
private noncomputable def box311 : List (Fin 30) := [2,7,10,17,20,24,26]
private noncomputable def box312 : List (Fin 30) := [2,8,10,18,21,24,25]
private noncomputable def box313 : List (Fin 30) := [5,6,8,17,21,24,26]
private noncomputable def box314 : List (Fin 30) := [3,8,10,14,18,24,26]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(30,box304),(210,box303),(150,box12),(120,box11),(60,box47),(30,box305),(30,box306),(30,box307),(90,box308),(30,box309),(30,box310),(30,box311),(30,box312),(30,box313),(30,box314)] [(30,box72)] 210
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box315 : List (Fin 30) := [3,4,9,12,19,24,26]
private noncomputable def pos61 := box315 :: pos59
private noncomputable def neg61 := box315 :: neg12
private noncomputable def mask61 := fullMask 1 box315 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box315 ||| a) eq59
private noncomputable def box316 : List (Fin 30) := [2,5,8,16,20,25,29]
private noncomputable def box317 : List (Fin 30) := [2,5,8,13,22,26,29]
private noncomputable def box318 : List (Fin 30) := [2,6,11,16,18,21,29]
private noncomputable def box319 : List (Fin 30) := [2,5,10,15,18,25,29]
private noncomputable def box320 : List (Fin 30) := [5,8,10,14,17,21,25]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(60,box316),(30,box317),(210,box315),(30,box11),(30,box46),(150,box12),(30,box10),(180,box47),(90,box318),(30,box319),(60,box320)] [] 210
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box321 : List (Fin 30) := [4,8,10,12,14,18,24]
private noncomputable def pos63 := box321 :: pos61
private noncomputable def neg63 := box321 :: neg12
private noncomputable def mask63 := fullMask 1 box321 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box321 ||| a) eq61
private noncomputable def box322 : List (Fin 30) := [1,3,11,17,21,27,29]
private noncomputable def box323 : List (Fin 30) := [1,3,9,16,24,27,29]
private noncomputable def box324 : List (Fin 30) := [2,3,9,18,21,26,29]
private noncomputable def box325 : List (Fin 30) := [2,6,11,15,22,25,26]
private noncomputable def box326 : List (Fin 30) := [2,6,9,13,19,25,29]
private noncomputable def box327 : List (Fin 30) := [2,6,10,15,19,26,27]
private noncomputable def box328 : List (Fin 30) := [2,6,11,15,17,24,28]
private noncomputable def box329 : List (Fin 30) := [3,4,7,15,22,26,29]
private noncomputable def box330 : List (Fin 30) := [3,5,11,15,20,23,27]
private noncomputable def box331 : List (Fin 30) := [1,3,9,20,22,26,29]
private noncomputable def box332 : List (Fin 30) := [2,5,7,16,20,26,29]
private noncomputable def box333 : List (Fin 30) := [3,6,11,15,20,21,27]
private noncomputable def box334 : List (Fin 30) := [2,6,8,16,23,25,27]
private noncomputable def box335 : List (Fin 30) := [2,3,7,19,24,26,29]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(390,box321),(60,box322),(30,box323),(30,box324),(270,box11),(90,box12),(210,box46),(30,box325),(30,box326),(90,box327),(90,box328),(60,box47),(30,box329),(60,box330),(120,box331),(90,box332),(60,box333),(30,box334),(30,box335)] [] 420
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box336 : List (Fin 30) := [2,4,6,14,19,25,29]
private noncomputable def pos65 := box336 :: pos63
private noncomputable def neg65 := box336 :: neg12
private noncomputable def mask65 := fullMask 1 box336 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box336 ||| a) eq63
private noncomputable def box337 : List (Fin 30) := [1,5,12,15,22,26,27]
private noncomputable def box338 : List (Fin 30) := [2,9,11,15,18,21,26]
private noncomputable def box339 : List (Fin 30) := [3,8,11,15,19,22,24]
private noncomputable def box340 : List (Fin 30) := [3,8,10,13,20,22,26]
private noncomputable def box341 : List (Fin 30) := [3,7,12,15,18,20,26]
private noncomputable def box342 : List (Fin 30) := [4,8,9,13,18,21,27]
private noncomputable def box343 : List (Fin 30) := [3,8,11,12,20,24,26]
private noncomputable def box344 : List (Fin 30) := [5,7,9,12,18,22,27]
private noncomputable def box345 : List (Fin 30) := [4,5,11,15,18,22,27]
private noncomputable def box346 : List (Fin 30) := [1,8,9,13,20,24,29]
private noncomputable def box347 : List (Fin 30) := [3,6,9,15,18,24,27]
private noncomputable def box348 : List (Fin 30) := [3,7,11,14,18,22,26]
private noncomputable def box349 : List (Fin 30) := [1,7,9,15,18,24,29]
private noncomputable def box350 : List (Fin 30) := [3,8,9,15,18,23,26]
private noncomputable def box351 : List (Fin 30) := [3,9,12,13,16,21,27]
private noncomputable def box352 : List (Fin 30) := [3,5,10,15,19,24,27]
private noncomputable def box353 : List (Fin 30) := [5,9,11,13,18,21,24]
private noncomputable def box354 : List (Fin 30) := [1,8,11,16,21,23,26]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(2370,box47),(540,box337),(810,box338),(3390,box336),(2250,box11),(1230,box10),(1050,box46),(600,box339),(420,box340),(300,box12),(60,box341),(90,box342),(840,box343),(60,box344),(720,box345),(240,box346),(510,box347),(510,box348),(150,box349),(510,box350),(450,box351),(300,box352),(330,box353),(270,box354)] [] 4200
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box355 : List (Fin 30) := [2,5,8,15,21,23,29]
private noncomputable def box356 : List (Fin 30) := [3,8,9,14,19,20,27]
private noncomputable def box357 : List (Fin 30) := [3,7,9,15,20,22,25]
private noncomputable def box358 : List (Fin 30) := [4,8,9,14,17,22,25]
private noncomputable def box359 : List (Fin 30) := [3,6,13,15,19,21,24]
private noncomputable def box360 : List (Fin 30) := [3,6,12,14,18,21,26]
private noncomputable def box361 : List (Fin 30) := [3,6,12,16,19,21,24]
private noncomputable def box362 : List (Fin 30) := [1,4,11,18,20,23,29]
private noncomputable def box363 : List (Fin 30) := [1,5,9,19,22,24,27]
private noncomputable def box364 : List (Fin 30) := [2,5,10,15,20,24,27]
private noncomputable def box365 : List (Fin 30) := [1,3,9,16,22,26,29]
private noncomputable def box366 : List (Fin 30) := [2,8,10,14,19,24,25]
private noncomputable def box367 : List (Fin 30) := [3,8,11,14,16,23,25]
private noncomputable def box368 : List (Fin 30) := [1,3,7,16,24,27,29]
private noncomputable def box369 : List (Fin 30) := [4,6,8,14,19,22,27]
private noncomputable def box370 : List (Fin 30) := [4,6,9,11,20,24,27]
private noncomputable def box371 : List (Fin 30) := [3,6,8,15,19,23,27]
private noncomputable def box372 : List (Fin 30) := [1,4,12,15,20,25,29]
private noncomputable def box373 : List (Fin 30) := [1,6,11,13,18,25,29]
private noncomputable def box374 : List (Fin 30) := [1,7,12,15,18,24,26]
private noncomputable def box375 : List (Fin 30) := [2,5,12,15,18,23,27]
private noncomputable def box376 : List (Fin 30) := [2,8,11,15,18,21,25]
private noncomputable def box377 : List (Fin 30) := [2,7,11,13,18,25,26]
private noncomputable def box378 : List (Fin 30) := [1,5,11,13,19,26,29]
private noncomputable def box379 : List (Fin 30) := [4,7,11,14,17,20,25]
private noncomputable def box380 : List (Fin 30) := [2,5,8,13,20,26,29]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(4290,box355),(62970,box47),(1560,box356),(2340,box357),(20820,box358),(7290,box359),(22020,box360),(36360,box11),(9090,box361),(12690,box362),(2880,box363),(30120,box364),(50250,box365),(14970,box366),(1380,box367),(2250,box368),(23040,box369),(21480,box370),(3150,box371),(5760,box372),(13260,box373),(11250,box374),(14850,box375),(20280,box376),(4980,box377),(990,box378),(15540,box379),(9840,box380)] [] 99330
private theorem checked67 : leaf67.checkCount tally 6 475020 mask65 pos65 neg12 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq65 checked67
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg12 := SignCertificate.splitExcludes box336 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg12 := SignCertificate.splitExcludes box321 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg12 := SignCertificate.splitExcludes box315 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg12 := SignCertificate.splitExcludes box303 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg12 := SignCertificate.splitExcludes box289 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg12 := SignCertificate.splitExcludes box275 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg12 := SignCertificate.splitExcludes box262 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg12 := SignCertificate.splitExcludes box257 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos47 neg12 := SignCertificate.splitExcludes box252 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg12 := SignCertificate.splitExcludes box243 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 29 6 pos19 neg12 := SignCertificate.splitExcludes box236 (by decide) ok47 ok46
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg12 := SignCertificate.splitExcludes box72 (by decide) ok45 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos15 neg12 := SignCertificate.splitExcludes box64 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 29 6 pos13 neg12 := SignCertificate.splitExcludes box54 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 29 6 pos9 neg12 := SignCertificate.splitExcludes box48 (by decide) ok15 ok14
private noncomputable def box381 : List (Fin 30) := [2,4,11,14,15,18,27]
private noncomputable def pos68 := box381 :: pos12
private noncomputable def neg68 := box381 :: neg11
private noncomputable def mask68 := fullMask 1 box381 ||| mask12
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box381 ||| a) eq12
private noncomputable def box382 : List (Fin 30) := [5,7,8,13,19,24,29]
private noncomputable def box383 : List (Fin 30) := [5,6,9,12,20,26,28]
private noncomputable def box384 : List (Fin 30) := [4,6,8,13,21,24,29]
private noncomputable def box385 : List (Fin 30) := [5,8,10,13,20,24,26]
private noncomputable def box386 : List (Fin 30) := [3,5,9,13,20,26,29]
private noncomputable def box387 : List (Fin 30) := [3,6,10,13,20,23,29]
private noncomputable def box388 : List (Fin 30) := [3,6,8,16,20,26,28]
private noncomputable def box389 : List (Fin 30) := [3,7,8,12,21,26,29]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(30,box382),(450,box381),(330,box11),(510,box46),(30,box383),(30,box384),(30,box385),(150,box386),(120,box387),(30,box388),(90,box389)] [] 420
private theorem checked69 : leaf69.checkCount tally 6 475020 mask12 pos12 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos12 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq12 checked69
private noncomputable def box390 : List (Fin 30) := [3,4,8,11,18,23,26]
private noncomputable def pos70 := box390 :: pos68
private noncomputable def neg70 := box390 :: neg11
private noncomputable def mask70 := fullMask 1 box390 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box390 ||| a) eq68
private noncomputable def box391 : List (Fin 30) := [2,9,13,15,18,21,29]
private noncomputable def box392 : List (Fin 30) := [6,9,10,14,15,24,28]
private noncomputable def box393 : List (Fin 30) := [2,7,12,15,17,24,29]
private noncomputable def box394 : List (Fin 30) := [2,9,10,14,18,24,29]
private noncomputable def box395 : List (Fin 30) := [6,7,10,15,16,21,29]
private noncomputable def box396 : List (Fin 30) := [2,5,10,15,20,25,29]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(30,box391),(480,box390),(300,box11),(120,box46),(360,box12),(30,box392),(150,box10),(150,box393),(30,box394),(30,box395),(180,box396)] [(60,box5)] 420
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box397 : List (Fin 30) := [4,6,8,11,14,18,25]
private noncomputable def pos72 := box397 :: pos70
private noncomputable def neg72 := box397 :: neg11
private noncomputable def mask72 : Nat := unionDigits% 30 1 1 seedMask [3,5,7,11,18,19,21] [1,5,10,13,17,19,24] [0,5,8,13,21,25,28] [2,3,7,9,15,24,29] [0,7,10,13,17,23,28] [2,4,11,14,15,18,27] [3,4,8,11,18,23,26] [4,6,8,11,14,18,25]
private theorem cached72 : fullMask 1 box397 ||| mask70 = mask72 := by decide +kernel
private theorem eq72 : fullUnion 1 pos72 = mask72 := (congrArg (fun a => fullMask 1 box397 ||| a) eq70).trans cached72
private noncomputable def box398 : List (Fin 30) := [2,9,10,15,17,24,29]
private noncomputable def box399 : List (Fin 30) := [2,3,13,15,23,28,29]
private noncomputable def box400 : List (Fin 30) := [2,3,10,19,23,27,29]
private noncomputable def box401 : List (Fin 30) := [2,3,12,17,23,26,29]
private noncomputable def box402 : List (Fin 30) := [2,9,12,15,21,24,26]
private noncomputable def box403 : List (Fin 30) := [3,5,10,16,20,24,28]
private noncomputable def box404 : List (Fin 30) := [1,3,14,19,24,26,29]
private noncomputable def box405 : List (Fin 30) := [3,5,10,14,20,24,29]
private noncomputable def box406 : List (Fin 30) := [2,8,10,13,19,24,29]
private noncomputable def box407 : List (Fin 30) := [3,9,10,13,19,23,28]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(60,box398),(1350,box11),(1680,box397),(150,box399),(300,box10),(570,box400),(450,box401),(330,box402),(870,box46),(810,box12),(30,box403),(30,box404),(300,box405),(120,box406),(150,box407)] [] 1680
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box408 : List (Fin 30) := [3,5,7,10,13,16,29]
private noncomputable def pos74 := box408 :: pos72
private noncomputable def neg74 := box408 :: neg11
private noncomputable def mask74 := fullMask 1 box408 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box408 ||| a) eq72
private noncomputable def box409 : List (Fin 30) := [2,4,15,18,21,24,28]
private noncomputable def box410 : List (Fin 30) := [2,4,12,18,20,26,28]
private noncomputable def box411 : List (Fin 30) := [4,10,11,15,18,24,25]
private noncomputable def box412 : List (Fin 30) := [2,9,10,18,21,25,26]
private noncomputable def box413 : List (Fin 30) := [2,10,11,15,22,24,26]
private noncomputable def box414 : List (Fin 30) := [4,9,12,14,19,21,26]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(150,box12),(150,box46),(210,box408),(30,box409),(120,box410),(60,box10),(60,box11),(30,box411),(30,box412),(30,box413),(30,box414)] [] 210
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box415 : List (Fin 30) := [1,3,5,13,19,25,28]
private noncomputable def pos76 := box415 :: pos74
private noncomputable def neg76 := box415 :: neg11
private noncomputable def mask76 := fullMask 1 box415 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box415 ||| a) eq74
private noncomputable def box416 : List (Fin 30) := [2,8,10,12,21,24,29]
private noncomputable def box417 : List (Fin 30) := [6,10,11,15,18,23,24]
private noncomputable def box418 : List (Fin 30) := [4,9,10,15,18,21,27]
private noncomputable def box419 : List (Fin 30) := [4,8,12,15,18,21,26]
private noncomputable def box420 : List (Fin 30) := [6,9,11,12,16,23,28]
private noncomputable def box421 : List (Fin 30) := [7,10,11,14,16,22,26]
private noncomputable def box422 : List (Fin 30) := [4,8,11,15,16,20,29]
private noncomputable def box423 : List (Fin 30) := [5,7,11,14,16,21,29]
private noncomputable def box424 : List (Fin 30) := [2,7,9,15,20,23,29]
private noncomputable def box425 : List (Fin 30) := [2,7,11,15,18,22,29]
private noncomputable def box426 : List (Fin 30) := [2,9,11,15,18,21,29]
private noncomputable def box427 : List (Fin 30) := [6,8,11,14,18,21,26]
private noncomputable def box428 : List (Fin 30) := [5,8,11,12,15,24,29]
private noncomputable def leaf77 : SignCertificate.Tree 30 := .leaf [(5100,box416),(18990,box415),(1560,box417),(6420,box10),(1710,box11),(5160,box12),(8040,box46),(2070,box418),(4830,box419),(1440,box420),(120,box421),(1410,box422),(2550,box423),(1830,box424),(1110,box425),(270,box426),(3000,box427),(570,box428)] [(7680,box29)] 13650
private theorem checked77 : leaf77.checkCount tally 6 475020 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box429 : List (Fin 30) := [1,4,6,14,18,22,28]
private noncomputable def pos78 := box429 :: pos76
private noncomputable def neg78 := box429 :: neg11
private noncomputable def mask78 := fullMask 1 box429 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box429 ||| a) eq76
private noncomputable def box430 : List (Fin 30) := [5,10,11,13,19,21,26]
private noncomputable def box431 : List (Fin 30) := [3,9,11,13,21,24,26]
private noncomputable def box432 : List (Fin 30) := [3,10,11,16,19,21,26]
private noncomputable def box433 : List (Fin 30) := [3,8,11,15,19,21,27]
private noncomputable def box434 : List (Fin 30) := [6,11,12,13,19,21,25]
private noncomputable def box435 : List (Fin 30) := [2,7,11,15,19,25,27]
private noncomputable def box436 : List (Fin 30) := [2,9,10,12,20,24,29]
private noncomputable def box437 : List (Fin 30) := [2,8,12,16,20,23,26]
private noncomputable def box438 : List (Fin 30) := [3,9,12,13,20,24,26]
private noncomputable def box439 : List (Fin 30) := [5,9,12,15,17,21,25]
private noncomputable def box440 : List (Fin 30) := [3,8,12,13,17,21,29]
private noncomputable def leaf79 : SignCertificate.Tree 30 := .leaf [(690,box429),(300,box10),(60,box430),(120,box431),(30,box432),(60,box433),(30,box434),(60,box435),(60,box436),(30,box437),(60,box11),(60,box46),(180,box438),(30,box439),(30,box440)] [] 420
private theorem checked79 : leaf79.checkCount tally 6 475020 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 29 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box441 : List (Fin 30) := [2,4,8,15,18,20,26]
private noncomputable def pos80 := box441 :: pos78
private noncomputable def neg80 := box441 :: neg11
private noncomputable def mask80 := fullMask 1 box441 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box441 ||| a) eq78
private noncomputable def box442 : List (Fin 30) := [1,7,11,14,22,24,29]
private noncomputable def box443 : List (Fin 30) := [5,6,10,13,16,24,29]
private noncomputable def box444 : List (Fin 30) := [3,7,10,12,19,23,29]
private noncomputable def box445 : List (Fin 30) := [3,5,10,14,19,24,29]
private noncomputable def box446 : List (Fin 30) := [5,9,10,13,14,25,29]
private noncomputable def box447 : List (Fin 30) := [3,6,10,11,22,25,29]
private noncomputable def box448 : List (Fin 30) := [5,7,11,12,16,25,28]
private noncomputable def box449 : List (Fin 30) := [3,6,11,13,19,25,28]
private noncomputable def box450 : List (Fin 30) := [3,8,11,13,17,24,28]
private noncomputable def box451 : List (Fin 30) := [5,7,10,13,14,27,29]
private noncomputable def box452 : List (Fin 30) := [3,5,11,12,19,26,29]
private noncomputable def box453 : List (Fin 30) := [3,6,11,12,17,26,29]
private noncomputable def leaf81 : SignCertificate.Tree 30 := .leaf [(720,box46),(300,box442),(1680,box441),(480,box10),(30,box443),(900,box11),(960,box12),(330,box444),(240,box445),(120,box446),(420,box447),(270,box448),(150,box449),(360,box450),(60,box451),(60,box452),(120,box453)] [] 1680
private theorem checked81 : leaf81.checkCount tally 6 475020 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 29 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box454 : List (Fin 30) := [1,4,9,12,20,23,26]
private noncomputable def pos82 := box454 :: pos80
private noncomputable def neg82 := box454 :: neg11
private noncomputable def mask82 := fullMask 1 box454 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box454 ||| a) eq80
private noncomputable def box455 : List (Fin 30) := [2,7,12,14,16,25,29]
private noncomputable def box456 : List (Fin 30) := [6,7,11,14,15,21,29]
private noncomputable def box457 : List (Fin 30) := [2,8,11,14,18,22,29]
private noncomputable def box458 : List (Fin 30) := [3,6,11,16,18,22,28]
private noncomputable def box459 : List (Fin 30) := [3,7,11,13,17,22,29]
private noncomputable def box460 : List (Fin 30) := [4,6,8,14,18,25,29]
private noncomputable def box461 : List (Fin 30) := [2,5,13,15,18,24,29]
private noncomputable def box462 : List (Fin 30) := [3,6,11,15,18,25,27]
private noncomputable def box463 : List (Fin 30) := [2,6,8,15,21,25,29]
private noncomputable def box464 : List (Fin 30) := [2,7,11,14,19,22,29]
private noncomputable def box465 : List (Fin 30) := [3,7,8,14,19,24,29]
private noncomputable def box466 : List (Fin 30) := [6,8,11,15,17,22,25]
private noncomputable def box467 : List (Fin 30) := [6,7,13,15,18,21,25]
private noncomputable def box468 : List (Fin 30) := [5,7,8,15,18,22,29]
private noncomputable def leaf83 : SignCertificate.Tree 30 := .leaf [(180,box455),(9000,box454),(4170,box11),(1380,box46),(3240,box10),(360,box456),(30,box457),(1200,box458),(1170,box459),(150,box460),(480,box461),(2940,box462),(930,box463),(1140,box464),(570,box465),(90,box466),(210,box467),(870,box468)] [(2910,box5)] 5880
private theorem checked83 : leaf83.checkCount tally 6 475020 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 29 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box469 : List (Fin 30) := [3,4,8,11,15,20,29]
private noncomputable def pos84 := box469 :: pos82
private noncomputable def neg84 := box469 :: neg11
private noncomputable def mask84 := fullMask 1 box469 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box469 ||| a) eq82
private noncomputable def box470 : List (Fin 30) := [2,6,10,13,22,26,28]
private noncomputable def box471 : List (Fin 30) := [5,6,10,14,18,24,27]
private noncomputable def box472 : List (Fin 30) := [2,9,12,16,18,24,26]
private noncomputable def box473 : List (Fin 30) := [2,5,14,17,19,26,27]
private noncomputable def box474 : List (Fin 30) := [2,6,12,14,19,25,28]
private noncomputable def box475 : List (Fin 30) := [2,7,14,17,19,23,26]
private noncomputable def box476 : List (Fin 30) := [5,7,12,13,17,25,26]
private noncomputable def leaf85 : SignCertificate.Tree 30 := .leaf [(150,box46),(210,box469),(120,box11),(60,box470),(30,box471),(90,box12),(60,box472),(60,box10),(30,box473),(30,box474),(30,box475),(30,box476)] [] 210
private theorem checked85 : leaf85.checkCount tally 6 475020 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 29 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box477 : List (Fin 30) := [2,4,8,10,15,26,29]
private noncomputable def pos86 := box477 :: pos84
private noncomputable def neg86 := box477 :: neg11
private noncomputable def mask86 := fullMask 1 box477 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box477 ||| a) eq84
private noncomputable def box478 : List (Fin 30) := [4,8,13,17,18,21,24]
private noncomputable def box479 : List (Fin 30) := [3,10,11,14,20,23,25]
private noncomputable def box480 : List (Fin 30) := [6,9,11,14,19,21,24]
private noncomputable def box481 : List (Fin 30) := [6,10,11,16,18,20,24]
private noncomputable def box482 : List (Fin 30) := [3,7,12,14,18,22,27]
private noncomputable def box483 : List (Fin 30) := [3,7,12,13,18,24,27]
private noncomputable def box484 : List (Fin 30) := [3,7,11,13,17,24,28]
private noncomputable def box485 : List (Fin 30) := [3,9,13,14,18,24,25]
private noncomputable def box486 : List (Fin 30) := [3,6,12,14,17,24,28]
private noncomputable def box487 : List (Fin 30) := [3,6,11,17,18,23,27]
private noncomputable def box488 : List (Fin 30) := [3,5,11,18,19,24,27]
private noncomputable def box489 : List (Fin 30) := [4,9,13,17,19,20,24]
private noncomputable def box490 : List (Fin 30) := [3,7,11,16,20,24,25]
private noncomputable def leaf87 : SignCertificate.Tree 30 := .leaf [(1260,box478),(11910,box11),(8160,box12),(7770,box46),(1140,box10),(14490,box477),(990,box479),(1320,box480),(570,box481),(930,box482),(570,box483),(1500,box484),(2010,box485),(1080,box486),(3360,box487),(330,box488),(990,box489),(3720,box490)] [] 14490
private theorem checked87 : leaf87.checkCount tally 6 475020 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 29 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box491 : List (Fin 30) := [1,4,6,10,14,28,29]
private noncomputable def pos88 := box491 :: pos86
private noncomputable def neg88 := box491 :: neg11
private noncomputable def mask88 : Nat := unionDigits% 30 1 1 mask72 [3,5,7,10,13,16,29] [1,3,5,13,19,25,28] [1,4,6,14,18,22,28] [2,4,8,15,18,20,26] [1,4,9,12,20,23,26] [3,4,8,11,15,20,29] [2,4,8,10,15,26,29] [1,4,6,10,14,28,29]
private theorem cached88 : fullMask 1 box491 ||| mask86 = mask88 := by decide +kernel
private theorem eq88 : fullUnion 1 pos88 = mask88 := (congrArg (fun a => fullMask 1 box491 ||| a) eq86).trans cached88
private noncomputable def box492 : List (Fin 30) := [3,8,12,15,19,21,25]
private noncomputable def box493 : List (Fin 30) := [5,8,12,16,18,20,24]
private noncomputable def box494 : List (Fin 30) := [3,9,13,17,18,21,24]
private noncomputable def box495 : List (Fin 30) := [2,5,13,16,20,24,27]
private noncomputable def box496 : List (Fin 30) := [2,8,11,17,20,22,26]
private noncomputable def box497 : List (Fin 30) := [4,8,11,15,18,20,26]
private noncomputable def box498 : List (Fin 30) := [3,7,11,15,18,23,26]
private noncomputable def box499 : List (Fin 30) := [2,9,11,15,19,23,26]
private noncomputable def box500 : List (Fin 30) := [3,9,11,13,18,24,26]
private noncomputable def box501 : List (Fin 30) := [4,7,11,13,19,22,26]
private noncomputable def box502 : List (Fin 30) := [2,9,12,15,18,21,27]
private noncomputable def box503 : List (Fin 30) := [3,8,11,17,19,21,25]
private noncomputable def box504 : List (Fin 30) := [2,8,11,16,19,23,26]
private noncomputable def box505 : List (Fin 30) := [5,8,10,13,19,21,26]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(120,box12),(270,box11),(120,box10),(480,box46),(720,box491),(330,box492),(90,box493),(30,box494),(450,box495),(150,box496),(30,box497),(300,box498),(30,box499),(150,box500),(90,box501),(150,box502),(30,box503),(60,box504),(30,box505)] [(30,box47)] 840
private theorem checked89 : leaf89.checkCount tally 6 475020 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box506 : List (Fin 30) := [2,7,10,11,13,18,28]
private noncomputable def pos90 := box506 :: pos88
private noncomputable def neg90 := box506 :: neg11
private noncomputable def mask90 := fullMask 1 box506 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box506 ||| a) eq88
private noncomputable def box507 : List (Fin 30) := [3,4,8,15,21,27,29]
private noncomputable def box508 : List (Fin 30) := [3,5,8,16,21,23,29]
private noncomputable def box509 : List (Fin 30) := [3,4,15,17,20,24,27]
private noncomputable def box510 : List (Fin 30) := [4,6,12,15,17,24,26]
private noncomputable def box511 : List (Fin 30) := [1,4,13,15,21,26,29]
private noncomputable def box512 : List (Fin 30) := [3,4,10,14,20,26,29]
private noncomputable def box513 : List (Fin 30) := [3,5,8,14,19,26,29]
private noncomputable def box514 : List (Fin 30) := [3,5,6,17,23,26,29]
private noncomputable def box515 : List (Fin 30) := [3,4,10,16,20,24,29]
private noncomputable def box516 : List (Fin 30) := [3,5,10,18,22,24,26]
private noncomputable def leaf91 : SignCertificate.Tree 30 := .leaf [(30,box507),(30,box508),(240,box11),(420,box46),(480,box506),(270,box12),(30,box509),(120,box510),(120,box511),(30,box512),(90,box513),(30,box514),(90,box10),(90,box515),(30,box516)] [(300,box47)] 420
private theorem checked91 : leaf91.checkCount tally 6 475020 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 29 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box517 : List (Fin 30) := [1,7,10,15,17,19,23]
private noncomputable def pos92 := box517 :: pos90
private noncomputable def neg92 := box517 :: neg11
private noncomputable def mask92 := fullMask 1 box517 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box517 ||| a) eq90
private noncomputable def box518 : List (Fin 30) := [3,6,11,12,20,24,28]
private noncomputable def box519 : List (Fin 30) := [3,4,9,14,24,27,28]
private noncomputable def box520 : List (Fin 30) := [2,4,11,13,22,26,29]
private noncomputable def box521 : List (Fin 30) := [3,4,9,12,24,27,29]
private noncomputable def box522 : List (Fin 30) := [3,6,8,13,18,26,29]
private noncomputable def box523 : List (Fin 30) := [2,5,9,13,22,25,29]
private noncomputable def box524 : List (Fin 30) := [3,6,11,16,18,24,26]
private noncomputable def box525 : List (Fin 30) := [2,4,12,14,23,26,28]
private noncomputable def box526 : List (Fin 30) := [4,6,9,14,18,25,27]
private noncomputable def box527 : List (Fin 30) := [4,5,8,11,24,26,29]
private noncomputable def box528 : List (Fin 30) := [3,5,8,11,25,27,29]
private noncomputable def box529 : List (Fin 30) := [3,6,9,13,22,25,27]
private noncomputable def box530 : List (Fin 30) := [3,5,9,12,20,26,29]
private noncomputable def box531 : List (Fin 30) := [3,7,9,14,21,25,26]
private noncomputable def leaf93 : SignCertificate.Tree 30 := .leaf [(90,box518),(780,box11),(180,box46),(1650,box517),(120,box519),(420,box520),(90,box521),(300,box12),(270,box522),(180,box523),(90,box524),(270,box525),(330,box526),(30,box527),(240,box528),(180,box529),(30,box530),(150,box531)] [] 1260
private theorem checked93 : leaf93.checkCount tally 6 475020 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 29 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box532 : List (Fin 30) := [1,3,8,15,18,23,29]
private noncomputable def pos94 := box532 :: pos92
private noncomputable def neg94 := box532 :: neg11
private noncomputable def mask94 := fullMask 1 box532 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box532 ||| a) eq92
private noncomputable def box533 : List (Fin 30) := [4,6,10,13,21,24,26]
private noncomputable def box534 : List (Fin 30) := [4,9,11,14,17,20,26]
private noncomputable def box535 : List (Fin 30) := [2,7,11,16,19,24,26]
private noncomputable def box536 : List (Fin 30) := [2,7,10,14,19,26,27]
private noncomputable def box537 : List (Fin 30) := [2,6,11,13,19,26,28]
private noncomputable def box538 : List (Fin 30) := [2,6,11,14,20,25,27]
private noncomputable def box539 : List (Fin 30) := [4,6,10,12,17,25,28]
private noncomputable def box540 : List (Fin 30) := [4,9,10,13,20,22,25]
private noncomputable def box541 : List (Fin 30) := [2,9,10,13,21,24,27]
private noncomputable def box542 : List (Fin 30) := [4,7,11,13,17,22,27]
private noncomputable def box543 : List (Fin 30) := [5,9,10,13,16,22,26]
private noncomputable def box544 : List (Fin 30) := [2,7,9,14,20,24,28]
private noncomputable def box545 : List (Fin 30) := [4,7,12,13,19,21,26]
private noncomputable def box546 : List (Fin 30) := [2,5,10,17,21,24,27]
private noncomputable def box547 : List (Fin 30) := [4,9,10,12,19,23,26]
private noncomputable def box548 : List (Fin 30) := [4,6,11,14,19,22,26]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(390,box12),(750,box46),(2730,box532),(420,box533),(390,box534),(1590,box11),(420,box535),(90,box536),(30,box537),(1260,box538),(570,box539),(150,box540),(30,box541),(600,box542),(780,box543),(540,box544),(330,box545),(360,box546),(210,box547),(60,box548)] [] 2730
private theorem checked95 : leaf95.checkCount tally 6 475020 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box549 : List (Fin 30) := [5,8,9,11,12,16,24]
private noncomputable def pos96 := box549 :: pos94
private noncomputable def neg96 := box549 :: neg11
private noncomputable def mask96 := fullMask 1 box549 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box549 ||| a) eq94
private noncomputable def box550 : List (Fin 30) := [1,4,14,19,21,26,27]
private noncomputable def box551 : List (Fin 30) := [2,4,7,19,21,26,29]
private noncomputable def box552 : List (Fin 30) := [2,4,7,15,23,27,29]
private noncomputable def box553 : List (Fin 30) := [2,4,11,17,19,26,28]
private noncomputable def box554 : List (Fin 30) := [2,4,10,17,19,25,29]
private noncomputable def box555 : List (Fin 30) := [3,6,10,15,18,23,27]
private noncomputable def box556 : List (Fin 30) := [3,7,13,15,17,21,26]
private noncomputable def box557 : List (Fin 30) := [2,3,10,18,21,25,29]
private noncomputable def box558 : List (Fin 30) := [2,7,10,14,19,23,28]
private noncomputable def box559 : List (Fin 30) := [3,7,8,15,18,24,28]
private noncomputable def box560 : List (Fin 30) := [1,3,10,18,23,26,29]
private noncomputable def box561 : List (Fin 30) := [1,3,13,17,23,26,28]
private noncomputable def box562 : List (Fin 30) := [1,4,14,17,20,26,28]
private noncomputable def box563 : List (Fin 30) := [1,3,13,19,23,25,28]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(780,box549),(30,box550),(240,box11),(600,box12),(270,box46),(150,box551),(150,box552),(60,box553),(210,box554),(60,box555),(180,box556),(240,box557),(30,box558),(60,box559),(90,box560),(90,box561),(240,box562),(120,box563)] [] 840
private theorem checked97 : leaf97.checkCount tally 6 475020 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box564 : List (Fin 30) := [1,3,11,17,20,22,25]
private noncomputable def pos98 := box564 :: pos96
private noncomputable def neg98 := box564 :: neg11
private noncomputable def mask98 := fullMask 1 box564 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box564 ||| a) eq96
private noncomputable def box565 : List (Fin 30) := [2,5,8,14,23,26,28]
private noncomputable def box566 : List (Fin 30) := [6,7,10,13,15,23,27]
private noncomputable def box567 : List (Fin 30) := [4,7,8,14,18,21,29]
private noncomputable def box568 : List (Fin 30) := [2,8,10,14,18,21,29]
private noncomputable def box569 : List (Fin 30) := [1,5,9,15,21,26,29]
private noncomputable def box570 : List (Fin 30) := [4,8,9,12,19,25,26]
private noncomputable def box571 : List (Fin 30) := [4,7,9,12,15,25,29]
private noncomputable def box572 : List (Fin 30) := [4,6,9,14,19,22,27]
private noncomputable def box573 : List (Fin 30) := [3,6,9,13,19,26,27]
private noncomputable def box574 : List (Fin 30) := [4,6,9,13,18,24,27]
private noncomputable def box575 : List (Fin 30) := [2,6,11,14,19,24,27]
private noncomputable def box576 : List (Fin 30) := [4,6,9,15,18,24,26]
private noncomputable def box577 : List (Fin 30) := [2,7,9,14,19,24,28]
private noncomputable def box578 : List (Fin 30) := [4,6,10,13,18,25,26]
private noncomputable def box579 : List (Fin 30) := [2,6,8,13,20,26,29]
private noncomputable def box580 : List (Fin 30) := [2,7,10,13,19,24,28]
private noncomputable def box581 : List (Fin 30) := [5,8,10,13,15,24,26]
private noncomputable def box582 : List (Fin 30) := [4,7,10,15,16,23,26]
private noncomputable def box583 : List (Fin 30) := [2,7,12,15,18,24,26]
private noncomputable def box584 : List (Fin 30) := [4,7,9,13,15,23,29]
private noncomputable def box585 : List (Fin 30) := [2,6,10,14,18,23,29]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(750,box565),(2580,box564),(870,box10),(450,box566),(210,box567),(450,box568),(1650,box11),(150,box569),(60,box570),(540,box571),(210,box12),(90,box572),(150,box573),(510,box574),(450,box575),(210,box576),(210,box577),(90,box578),(210,box579),(120,box580),(180,box581),(210,box582),(180,box583),(810,box584),(360,box585)] [] 2730
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box586 : List (Fin 30) := [1,2,6,15,23,27,29]
private noncomputable def pos100 := box586 :: pos98
private noncomputable def neg100 := box586 :: neg11
private noncomputable def mask100 := fullMask 1 box586 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box586 ||| a) eq98
private noncomputable def box587 : List (Fin 30) := [4,7,8,16,20,22,26]
private noncomputable def box588 : List (Fin 30) := [3,7,9,13,18,24,27]
private noncomputable def box589 : List (Fin 30) := [3,7,11,13,18,20,28]
private noncomputable def box590 : List (Fin 30) := [3,9,11,13,17,20,27]
private noncomputable def box591 : List (Fin 30) := [3,8,11,15,18,22,24]
private noncomputable def box592 : List (Fin 30) := [4,7,12,13,18,20,26]
private noncomputable def box593 : List (Fin 30) := [3,6,10,13,20,24,26]
private noncomputable def box594 : List (Fin 30) := [4,6,10,14,18,22,26]
private noncomputable def box595 : List (Fin 30) := [5,8,10,13,17,20,26]
private noncomputable def box596 : List (Fin 30) := [4,8,9,14,16,24,26]
private noncomputable def box597 : List (Fin 30) := [3,10,11,14,19,20,25]
private noncomputable def box598 : List (Fin 30) := [3,7,9,11,18,24,29]
private noncomputable def box599 : List (Fin 30) := [4,7,11,12,20,24,25]
private noncomputable def box600 : List (Fin 30) := [3,9,11,14,17,22,25]
private noncomputable def box601 : List (Fin 30) := [3,8,11,13,17,22,26]
private noncomputable def box602 : List (Fin 30) := [4,8,12,14,18,20,24]
private noncomputable def box603 : List (Fin 30) := [2,5,10,15,19,24,28]
private noncomputable def box604 : List (Fin 30) := [4,9,11,13,18,21,24]
private noncomputable def box605 : List (Fin 30) := [4,9,10,13,20,22,24]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(60,box587),(1500,box11),(90,box10),(720,box46),(90,box588),(390,box589),(30,box590),(30,box591),(1890,box586),(390,box592),(510,box182),(90,box593),(270,box594),(390,box595),(420,box596),(390,box597),(210,box598),(90,box599),(390,box600),(480,box601),(120,box602),(210,box603),(90,box604),(150,box605)] [] 2100
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box606 : List (Fin 30) := [1,6,11,14,19,24,28]
private noncomputable def box607 : List (Fin 30) := [2,5,9,15,18,23,29]
private noncomputable def box608 : List (Fin 30) := [2,5,9,14,20,22,29]
private noncomputable def box609 : List (Fin 30) := [2,5,10,13,20,26,27]
private noncomputable def box610 : List (Fin 30) := [4,6,8,13,15,24,29]
private noncomputable def box611 : List (Fin 30) := [1,4,11,16,19,26,29]
private noncomputable def box612 : List (Fin 30) := [1,4,12,14,21,25,29]
private noncomputable def box613 : List (Fin 30) := [4,7,11,12,16,20,27]
private noncomputable def box614 : List (Fin 30) := [3,5,11,13,18,21,28]
private noncomputable def box615 : List (Fin 30) := [2,4,9,15,20,24,29]
private noncomputable def box616 : List (Fin 30) := [2,4,8,16,20,25,29]
private noncomputable def box617 : List (Fin 30) := [2,4,10,15,20,25,28]
private noncomputable def box618 : List (Fin 30) := [1,7,10,13,17,26,29]
private noncomputable def box619 : List (Fin 30) := [3,8,11,13,17,20,26]
private noncomputable def box620 : List (Fin 30) := [3,5,10,15,18,24,26]
private noncomputable def box621 : List (Fin 30) := [3,6,10,13,17,24,26]
private noncomputable def box622 : List (Fin 30) := [3,6,8,15,18,23,27]
private noncomputable def box623 : List (Fin 30) := [1,8,11,15,18,23,27]
private noncomputable def box624 : List (Fin 30) := [2,7,11,13,18,22,27]
private noncomputable def box625 : List (Fin 30) := [2,8,10,13,19,21,27]
private noncomputable def box626 : List (Fin 30) := [3,7,9,14,18,22,26]
private noncomputable def box627 : List (Fin 30) := [3,7,10,14,16,22,26]
private noncomputable def box628 : List (Fin 30) := [4,7,9,14,18,21,25]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(3900,box606),(990,box607),(3240,box608),(780,box609),(6330,box46),(1500,box610),(750,box611),(3600,box612),(2520,box613),(30,box614),(360,box12),(9000,box11),(1560,box615),(2700,box616),(2190,box617),(780,box618),(930,box619),(1080,box620),(7080,box621),(2280,box622),(5520,box623),(1470,box624),(2190,box625),(3570,box626),(150,box627),(300,box628)] [] 15120
private theorem checked102 : leaf102.checkCount tally 6 475020 mask100 pos100 neg11 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq100 checked102
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 neg11 := SignCertificate.splitExcludes box586 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 neg11 := SignCertificate.splitExcludes box564 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos94 neg11 := SignCertificate.splitExcludes box549 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 29 6 pos92 neg11 := SignCertificate.splitExcludes box532 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 29 6 pos90 neg11 := SignCertificate.splitExcludes box517 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 29 6 pos88 neg11 := SignCertificate.splitExcludes box506 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 29 6 pos86 neg11 := SignCertificate.splitExcludes box491 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 29 6 pos84 neg11 := SignCertificate.splitExcludes box477 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 29 6 pos82 neg11 := SignCertificate.splitExcludes box469 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 29 6 pos80 neg11 := SignCertificate.splitExcludes box454 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 29 6 pos78 neg11 := SignCertificate.splitExcludes box441 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 29 6 pos76 neg11 := SignCertificate.splitExcludes box429 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg11 := SignCertificate.splitExcludes box415 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg11 := SignCertificate.splitExcludes box408 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg11 := SignCertificate.splitExcludes box397 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg11 := SignCertificate.splitExcludes box390 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos12 neg11 := SignCertificate.splitExcludes box381 (by decide) ok70 ok69
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.splitExcludes box47 (by decide) ok68 ok13
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg0 := SignCertificate.splitExcludes box46 (by decide) region5 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box38 (by decide) ok11 ok10
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box29 (by decide) ok9 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box21 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box13 (by decide) ok3 ok2
private noncomputable def box629 : List (Fin 30) := [1,3,7,11,17,24,27]
private noncomputable def pos104 := box629 :: pos0
private noncomputable def neg104 := box629 :: seedNeg
private noncomputable def mask104 := fullMask 1 box629 ||| mask0
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box629 ||| a) eq0
private noncomputable def box630 : List (Fin 30) := [6,9,10,15,19,23,26]
private noncomputable def box631 : List (Fin 30) := [4,7,12,15,21,23,26]
private noncomputable def box632 : List (Fin 30) := [4,8,14,19,20,22,25]
private noncomputable def box633 : List (Fin 30) := [6,9,13,14,18,22,26]
private noncomputable def box634 : List (Fin 30) := [2,9,10,15,19,23,29]
private noncomputable def box635 : List (Fin 30) := [5,9,14,15,20,22,25]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(210,box11),(360,box629),(90,box630),(30,box631),(30,box632),(90,box633),(60,box634),(30,box635)] [] 210
private theorem checked105 : leaf105.checkCount tally 6 475020 mask0 pos0 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos0 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq0 checked105
private noncomputable def box636 : List (Fin 30) := [3,6,8,11,14,18,23]
private noncomputable def pos106 := box636 :: pos104
private noncomputable def neg106 := box636 :: seedNeg
private noncomputable def mask106 := fullMask 1 box636 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box636 ||| a) eq104
private noncomputable def box637 : List (Fin 30) := [2,4,13,14,24,26,29]
private noncomputable def box638 : List (Fin 30) := [2,4,9,17,24,26,29]
private noncomputable def box639 : List (Fin 30) := [1,7,15,20,24,26,27]
private noncomputable def box640 : List (Fin 30) := [1,7,11,15,22,25,29]
private noncomputable def box641 : List (Fin 30) := [2,7,13,15,22,25,27]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(240,box11),(270,box636),(30,box637),(120,box638),(120,box10),(30,box639),(30,box640),(60,box641)] [] 210
private theorem checked107 : leaf107.checkCount tally 6 475020 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box642 : List (Fin 30) := [1,4,10,13,18,22,25]
private noncomputable def pos108 := box642 :: pos106
private noncomputable def neg108 := box642 :: seedNeg
private noncomputable def mask108 := fullMask 1 box642 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box642 ||| a) eq106
private noncomputable def box643 : List (Fin 30) := [3,6,9,14,17,27,29]
private noncomputable def box644 : List (Fin 30) := [3,7,8,16,19,24,29]
private noncomputable def box645 : List (Fin 30) := [4,7,8,15,21,24,28]
private noncomputable def box646 : List (Fin 30) := [3,8,9,12,21,27,28]
private noncomputable def box647 : List (Fin 30) := [3,7,9,15,20,22,29]
private noncomputable def box648 : List (Fin 30) := [3,7,9,13,19,24,29]
private noncomputable def box649 : List (Fin 30) := [2,6,9,14,20,26,29]
private noncomputable def leaf109 : SignCertificate.Tree 30 := .leaf [(90,box10),(90,box643),(390,box642),(120,box11),(30,box644),(60,box645),(30,box646),(30,box647),(30,box648),(30,box649)] [] 210
private theorem checked109 : leaf109.checkCount tally 6 475020 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 29 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box650 : List (Fin 30) := [1,4,6,10,18,22,28]
private noncomputable def pos110 := box650 :: pos108
private noncomputable def neg110 := box650 :: seedNeg
private noncomputable def mask110 := fullMask 1 box650 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box650 ||| a) eq108
private noncomputable def box651 : List (Fin 30) := [3,8,13,14,21,25,26]
private noncomputable def box652 : List (Fin 30) := [3,9,13,14,20,25,26]
private noncomputable def box653 : List (Fin 30) := [3,9,13,15,20,23,26]
private noncomputable def box654 : List (Fin 30) := [3,8,13,15,19,25,26]
private noncomputable def box655 : List (Fin 30) := [7,12,13,15,18,21,25]
private noncomputable def box656 : List (Fin 30) := [2,8,13,15,21,24,27]
private noncomputable def leaf111 : SignCertificate.Tree 30 := .leaf [(360,box650),(60,box11),(180,box10),(60,box651),(30,box652),(60,box653),(60,box654),(60,box655),(30,box656)] [] 210
private theorem checked111 : leaf111.checkCount tally 6 475020 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 29 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box657 : List (Fin 30) := [0,2,13,15,19,25,28]
private noncomputable def pos112 := box657 :: pos110
private noncomputable def neg112 := box657 :: seedNeg
private noncomputable def mask112 := fullMask 1 box657 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box657 ||| a) eq110
private noncomputable def box658 : List (Fin 30) := [4,7,9,12,14,18,20]
private noncomputable def pos113 := box658 :: pos110
private noncomputable def neg113 := box658 :: neg112
private noncomputable def mask113 := fullMask 1 box658 ||| mask110
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box658 ||| a) eq110
private noncomputable def box659 : List (Fin 30) := [5,7,8,15,22,26,27]
private noncomputable def box660 : List (Fin 30) := [2,3,11,22,25,26,29]
private noncomputable def box661 : List (Fin 30) := [3,6,10,11,22,26,29]
private noncomputable def box662 : List (Fin 30) := [1,9,11,13,22,26,29]
private noncomputable def box663 : List (Fin 30) := [2,6,8,14,23,26,29]
private noncomputable def box664 : List (Fin 30) := [3,5,8,16,23,24,29]
private noncomputable def box665 : List (Fin 30) := [3,5,8,18,21,24,29]
private noncomputable def box666 : List (Fin 30) := [3,5,10,18,23,25,27]
private noncomputable def box667 : List (Fin 30) := [1,5,11,18,21,26,29]
private noncomputable def box668 : List (Fin 30) := [3,5,11,19,23,24,27]
private noncomputable def box669 : List (Fin 30) := [3,6,11,18,23,25,26]
private noncomputable def box670 : List (Fin 30) := [4,6,11,21,22,23,26]
private noncomputable def box671 : List (Fin 30) := [3,6,11,16,21,24,27]
private noncomputable def box672 : List (Fin 30) := [1,6,10,16,22,26,29]
private noncomputable def box673 : List (Fin 30) := [5,6,8,17,22,26,27]
private noncomputable def box674 : List (Fin 30) := [3,6,11,17,22,23,27]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(30,box659),(6270,box657),(6270,box658),(90,box660),(900,box661),(30,box662),(3570,box10),(30,box663),(1890,box664),(660,box665),(420,box666),(1290,box667),(150,box668),(90,box669),(1740,box670),(30,box671),(1410,box672),(120,box673),(1980,box674),(30,box11)] [] 6300
private theorem checked114 : leaf114.checkCount tally 6 475020 mask110 pos110 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos110 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq110 checked114
private noncomputable def box675 : List (Fin 30) := [3,5,8,13,17,21,23]
private noncomputable def pos115 := box675 :: pos113
private noncomputable def neg115 := box675 :: neg112
private noncomputable def mask115 := fullMask 1 box675 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box675 ||| a) eq113
private noncomputable def box676 : List (Fin 30) := [2,7,11,12,19,26,29]
private noncomputable def box677 : List (Fin 30) := [1,5,10,18,22,26,29]
private noncomputable def box678 : List (Fin 30) := [4,6,10,11,19,26,29]
private noncomputable def box679 : List (Fin 30) := [1,7,11,15,19,27,29]
private noncomputable def box680 : List (Fin 30) := [4,7,11,12,23,25,27]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(150,box657),(90,box11),(300,box675),(120,box10),(60,box676),(30,box677),(60,box678),(30,box679),(60,box680)] [] 210
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box681 : List (Fin 30) := [3,5,7,9,20,22,25]
private noncomputable def pos117 := box681 :: pos115
private noncomputable def neg117 := box681 :: neg112
private noncomputable def mask117 : Nat := unionDigits% 30 1 1 seedMask [0,6,13,14,20,22,27] [1,3,7,11,17,24,27] [3,6,8,11,14,18,23] [1,4,10,13,18,22,25] [1,4,6,10,18,22,28] [4,7,9,12,14,18,20] [3,5,8,13,17,21,23] [3,5,7,9,20,22,25]
private theorem cached117 : fullMask 1 box681 ||| mask115 = mask117 := by decide +kernel
private theorem eq117 : fullUnion 1 pos117 = mask117 := (congrArg (fun a => fullMask 1 box681 ||| a) eq115).trans cached117
private noncomputable def box682 : List (Fin 30) := [9,12,13,15,18,23,24]
private noncomputable def box683 : List (Fin 30) := [4,6,11,13,18,23,29]
private noncomputable def box684 : List (Fin 30) := [2,8,11,14,18,23,29]
private noncomputable def box685 : List (Fin 30) := [4,10,12,13,18,21,28]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(180,box657),(270,box681),(30,box682),(180,box10),(90,box683),(60,box11),(30,box684),(60,box685)] [] 210
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box686 : List (Fin 30) := [4,6,8,10,14,18,26]
private noncomputable def pos119 := box686 :: pos117
private noncomputable def neg119 := box686 :: neg112
private noncomputable def mask119 := fullMask 1 box686 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box686 ||| a) eq117
private noncomputable def box687 : List (Fin 30) := [3,7,13,19,23,24,25]
private noncomputable def box688 : List (Fin 30) := [3,5,9,19,21,24,28]
private noncomputable def box689 : List (Fin 30) := [2,7,11,19,22,23,27]
private noncomputable def box690 : List (Fin 30) := [3,7,11,17,21,22,27]
private noncomputable def box691 : List (Fin 30) := [3,7,10,15,21,24,27]
private noncomputable def box692 : List (Fin 30) := [3,8,12,17,23,24,25]
private noncomputable def box693 : List (Fin 30) := [3,7,9,13,20,23,29]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(150,box657),(180,box11),(90,box10),(210,box686),(30,box687),(30,box688),(60,box689),(30,box690),(30,box691),(30,box692),(60,box693)] [] 210
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box694 : List (Fin 30) := [0,4,6,15,23,26,27]
private noncomputable def pos121 := box694 :: pos119
private noncomputable def neg121 := box694 :: neg112
private noncomputable def mask121 := fullMask 1 box694 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box694 ||| a) eq119
private noncomputable def box695 : List (Fin 30) := [7,9,10,11,14,17,22]
private noncomputable def pos122 := box695 :: pos119
private noncomputable def neg122 := box695 :: neg121
private noncomputable def mask122 := fullMask 1 box695 ||| mask119
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box695 ||| a) eq119
private noncomputable def box696 : List (Fin 30) := [2,5,8,20,22,24,29]
private noncomputable def box697 : List (Fin 30) := [3,6,8,16,19,24,29]
private noncomputable def box698 : List (Fin 30) := [3,6,8,14,21,24,29]
private noncomputable def box699 : List (Fin 30) := [3,8,13,17,21,23,25]
private noncomputable def box700 : List (Fin 30) := [3,8,12,13,20,24,27]
private noncomputable def box701 : List (Fin 30) := [5,8,13,18,20,23,24]
private noncomputable def box702 : List (Fin 30) := [3,8,14,18,20,23,25]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(660,box657),(870,box695),(840,box694),(180,box696),(630,box11),(150,box697),(60,box698),(150,box699),(120,box700),(30,box701),(30,box702)] [(120,box12)] 840
private theorem checked123 : leaf123.checkCount tally 6 475020 mask119 pos119 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos119 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq119 checked123
private noncomputable def box703 : List (Fin 30) := [3,5,7,9,14,21,29]
private noncomputable def pos124 := box703 :: pos122
private noncomputable def neg124 := box703 :: neg121
private noncomputable def mask124 := fullMask 1 box703 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box703 ||| a) eq122
private noncomputable def box704 : List (Fin 30) := [5,8,12,13,19,24,26]
private noncomputable def box705 : List (Fin 30) := [4,8,12,17,20,22,25]
private noncomputable def box706 : List (Fin 30) := [8,11,12,13,18,22,26]
private noncomputable def box707 : List (Fin 30) := [2,11,12,17,20,23,26]
private noncomputable def box708 : List (Fin 30) := [4,11,13,18,20,22,24]
private noncomputable def box709 : List (Fin 30) := [6,10,13,17,18,22,24]
private noncomputable def box710 : List (Fin 30) := [4,10,11,18,20,22,25]
private noncomputable def box711 : List (Fin 30) := [4,8,11,17,20,23,25]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(240,box657),(420,box703),(30,box704),(30,box705),(270,box10),(180,box694),(150,box11),(30,box706),(180,box707),(60,box708),(60,box709),(90,box710),(60,box711)] [] 420
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box712 : List (Fin 30) := [4,7,10,13,17,18,22]
private noncomputable def pos126 := box712 :: pos124
private noncomputable def neg126 := box712 :: neg121
private noncomputable def mask126 := fullMask 1 box712 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box712 ||| a) eq124
private noncomputable def box713 : List (Fin 30) := [1,9,11,12,21,26,29]
private noncomputable def box714 : List (Fin 30) := [1,3,10,19,24,27,29]
private noncomputable def box715 : List (Fin 30) := [2,6,10,12,21,25,29]
private noncomputable def box716 : List (Fin 30) := [3,6,10,12,18,25,29]
private noncomputable def box717 : List (Fin 30) := [3,8,9,11,20,25,29]
private noncomputable def box718 : List (Fin 30) := [3,7,9,12,19,24,29]
private noncomputable def box719 : List (Fin 30) := [2,8,11,18,20,24,26]
private noncomputable def box720 : List (Fin 30) := [2,9,11,17,20,22,27]
private noncomputable def box721 : List (Fin 30) := [3,8,10,11,21,24,29]
private noncomputable def box722 : List (Fin 30) := [2,3,12,16,21,26,29]
private noncomputable def box723 : List (Fin 30) := [3,9,11,14,21,23,26]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(1440,box694),(2160,box712),(60,box713),(30,box714),(390,box11),(1500,box657),(60,box715),(180,box716),(150,box717),(1110,box718),(180,box719),(60,box720),(360,box10),(210,box721),(90,box722),(120,box723)] [] 1890
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box724 : List (Fin 30) := [1,5,8,12,17,21,28]
private noncomputable def pos128 := box724 :: pos126
private noncomputable def neg128 := box724 :: neg121
private noncomputable def mask128 := fullMask 1 box724 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box724 ||| a) eq126
private noncomputable def box725 : List (Fin 30) := [2,7,10,14,18,24,29]
private noncomputable def box726 : List (Fin 30) := [4,9,11,15,20,23,25]
private noncomputable def box727 : List (Fin 30) := [3,7,11,16,19,24,26]
private noncomputable def box728 : List (Fin 30) := [3,9,11,13,20,23,27]
private noncomputable def box729 : List (Fin 30) := [3,9,14,16,19,22,25]
private noncomputable def box730 : List (Fin 30) := [4,10,11,14,19,22,26]
private noncomputable def box731 : List (Fin 30) := [4,7,11,14,17,24,27]
private noncomputable def box732 : List (Fin 30) := [4,7,12,16,20,23,25]
private noncomputable def box733 : List (Fin 30) := [3,7,13,17,20,24,25]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(30,box725),(180,box694),(690,box724),(60,box726),(120,box657),(60,box237),(120,box727),(90,box728),(120,box10),(90,box729),(60,box730),(30,box731),(90,box732),(60,box733)] [] 420
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box734 : List (Fin 30) := [1,3,7,9,14,26,29]
private noncomputable def pos130 := box734 :: pos128
private noncomputable def neg130 := box734 :: neg121
private noncomputable def mask130 := fullMask 1 box734 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box734 ||| a) eq128
private noncomputable def box735 : List (Fin 30) := [5,10,13,17,18,21,24]
private noncomputable def box736 : List (Fin 30) := [6,8,11,18,20,22,24]
private noncomputable def box737 : List (Fin 30) := [4,10,11,13,17,23,27]
private noncomputable def box738 : List (Fin 30) := [4,8,11,13,19,22,27]
private noncomputable def box739 : List (Fin 30) := [4,9,11,15,20,22,25]
private noncomputable def box740 : List (Fin 30) := [4,8,13,15,18,23,25]
private noncomputable def box741 : List (Fin 30) := [6,8,11,16,18,22,25]
private noncomputable def box742 : List (Fin 30) := [2,5,11,17,23,24,27]
private noncomputable def box743 : List (Fin 30) := [4,6,12,18,21,23,25]
private noncomputable def box744 : List (Fin 30) := [2,6,13,17,20,23,27]
private noncomputable def box745 : List (Fin 30) := [5,8,11,17,20,23,24]
private noncomputable def box746 : List (Fin 30) := [4,8,12,17,20,23,24]
private noncomputable def box747 : List (Fin 30) := [2,6,10,16,21,23,28]
private noncomputable def box748 : List (Fin 30) := [2,6,11,15,21,23,28]
private noncomputable def box749 : List (Fin 30) := [4,10,12,15,18,22,25]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(240,box694),(1140,box11),(1890,box734),(390,box735),(570,box736),(30,box737),(240,box738),(450,box739),(390,box10),(510,box657),(180,box740),(180,box741),(210,box742),(120,box743),(540,box744),(150,box745),(180,box746),(180,box747),(60,box748),(450,box749)] [] 1890
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box750 : List (Fin 30) := [1,6,9,13,18,20,27]
private noncomputable def pos132 := box750 :: pos130
private noncomputable def neg132 := box750 :: neg121
private noncomputable def mask132 := fullMask 1 box750 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box750 ||| a) eq130
private noncomputable def box751 : List (Fin 30) := [2,7,8,15,22,23,29]
private noncomputable def box752 : List (Fin 30) := [4,8,14,17,19,22,24]
private noncomputable def box753 : List (Fin 30) := [4,7,11,14,16,21,29]
private noncomputable def box754 : List (Fin 30) := [3,8,11,16,21,23,25]
private noncomputable def box755 : List (Fin 30) := [3,8,12,14,21,22,26]
private noncomputable def box756 : List (Fin 30) := [4,7,11,17,21,22,25]
private noncomputable def box757 : List (Fin 30) := [5,8,11,14,21,22,25]
private noncomputable def box758 : List (Fin 30) := [4,8,11,14,17,24,26]
private noncomputable def box759 : List (Fin 30) := [3,5,11,14,17,24,29]
private noncomputable def box760 : List (Fin 30) := [4,8,11,14,21,23,25]
private noncomputable def box761 : List (Fin 30) := [2,7,10,14,17,24,29]
private noncomputable def box762 : List (Fin 30) := [3,7,10,13,17,23,29]
private noncomputable def box763 : List (Fin 30) := [3,7,10,15,21,24,26]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(30,box751),(660,box657),(780,box694),(90,box752),(60,box753),(2400,box750),(1380,box11),(360,box754),(90,box10),(510,box755),(240,box756),(90,box757),(180,box758),(420,box759),(540,box760),(690,box761),(180,box762),(420,box763)] [(1020,box12)] 1890
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box764 : List (Fin 30) := [3,6,11,14,17,20,23]
private noncomputable def pos134 := box764 :: pos132
private noncomputable def neg134 := box764 :: neg121
private noncomputable def mask134 : Nat := unionDigits% 30 1 1 mask117 [4,6,8,10,14,18,26] [7,9,10,11,14,17,22] [3,5,7,9,14,21,29] [4,7,10,13,17,18,22] [1,5,8,12,17,21,28] [1,3,7,9,14,26,29] [1,6,9,13,18,20,27] [3,6,11,14,17,20,23]
private theorem cached134 : fullMask 1 box764 ||| mask132 = mask134 := by decide +kernel
private theorem eq134 : fullUnion 1 pos134 = mask134 := (congrArg (fun a => fullMask 1 box764 ||| a) eq132).trans cached134
private noncomputable def box765 : List (Fin 30) := [2,5,9,18,22,25,27]
private noncomputable def box766 : List (Fin 30) := [2,7,8,13,20,25,29]
private noncomputable def box767 : List (Fin 30) := [4,5,7,13,22,25,29]
private noncomputable def box768 : List (Fin 30) := [4,9,10,16,18,22,26]
private noncomputable def box769 : List (Fin 30) := [2,9,10,13,20,22,29]
private noncomputable def box770 : List (Fin 30) := [5,7,9,12,19,22,29]
private noncomputable def box771 : List (Fin 30) := [5,8,10,12,18,22,28]
private noncomputable def box772 : List (Fin 30) := [1,8,9,13,21,26,29]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(150,box657),(510,box764),(60,box765),(180,box10),(270,box694),(210,box11),(60,box766),(30,box767),(30,box768),(150,box769),(60,box770),(60,box771),(120,box772)] [(90,box12)] 420
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box773 : List (Fin 30) := [3,4,8,11,20,22,26]
private noncomputable def pos136 := box773 :: pos134
private noncomputable def neg136 := box773 :: neg121
private noncomputable def mask136 := fullMask 1 box773 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box773 ||| a) eq134
private noncomputable def box774 : List (Fin 30) := [5,7,9,14,17,21,29]
private noncomputable def box775 : List (Fin 30) := [1,7,12,15,18,24,29]
private noncomputable def box776 : List (Fin 30) := [6,8,11,14,18,23,25]
private noncomputable def box777 : List (Fin 30) := [1,7,9,13,22,25,29]
private noncomputable def box778 : List (Fin 30) := [1,7,13,14,20,23,29]
private noncomputable def box779 : List (Fin 30) := [4,7,13,16,18,23,25]
private noncomputable def box780 : List (Fin 30) := [2,6,9,14,21,23,29]
private noncomputable def box781 : List (Fin 30) := [3,6,10,13,18,23,29]
private noncomputable def box782 : List (Fin 30) := [2,7,11,13,18,23,29]
private noncomputable def box783 : List (Fin 30) := [2,6,10,14,18,24,29]
private noncomputable def box784 : List (Fin 30) := [2,7,10,14,18,23,29]
private noncomputable def box785 : List (Fin 30) := [6,9,12,14,17,22,25]
private noncomputable def box786 : List (Fin 30) := [6,7,13,15,20,21,25]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(1290,box657),(2430,box773),(1320,box10),(450,box774),(510,box775),(1230,box11),(450,box694),(390,box471),(180,box776),(60,box777),(180,box778),(330,box779),(210,box780),(90,box781),(300,box782),(300,box783),(420,box784),(390,box785),(270,box786)] [] 2520
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box787 : List (Fin 30) := [5,8,10,14,17,20,22]
private noncomputable def pos138 := box787 :: pos136
private noncomputable def neg138 := box787 :: neg121
private noncomputable def mask138 := fullMask 1 box787 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box787 ||| a) eq136
private noncomputable def box788 : List (Fin 30) := [3,6,9,11,21,24,29]
private noncomputable def box789 : List (Fin 30) := [1,9,11,12,21,24,29]
private noncomputable def box790 : List (Fin 30) := [3,7,9,12,17,24,29]
private noncomputable def box791 : List (Fin 30) := [1,7,11,17,21,24,27]
private noncomputable def box792 : List (Fin 30) := [4,7,12,15,20,21,26]
private noncomputable def box793 : List (Fin 30) := [3,7,11,13,18,21,29]
private noncomputable def box794 : List (Fin 30) := [3,9,11,12,21,23,27]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(240,box787),(210,box657),(180,box694),(30,box788),(30,box789),(120,box790),(30,box791),(30,box792),(30,box793),(30,box794)] [(30,box12)] 210
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box795 : List (Fin 30) := [1,5,9,17,20,22,25]
private noncomputable def pos140 := box795 :: pos138
private noncomputable def neg140 := box795 :: neg121
private noncomputable def mask140 := fullMask 1 box795 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box795 ||| a) eq138
private noncomputable def box796 : List (Fin 30) := [4,8,11,14,18,22,26]
private noncomputable def box797 : List (Fin 30) := [3,7,11,12,16,23,29]
private noncomputable def box798 : List (Fin 30) := [4,7,10,13,18,20,29]
private noncomputable def box799 : List (Fin 30) := [2,6,8,14,19,24,29]
private noncomputable def box800 : List (Fin 30) := [3,6,10,12,19,24,28]
private noncomputable def box801 : List (Fin 30) := [2,7,10,13,20,23,28]
private noncomputable def box802 : List (Fin 30) := [2,10,12,14,19,23,26]
private noncomputable def box803 : List (Fin 30) := [3,8,9,13,15,24,29]
private noncomputable def box804 : List (Fin 30) := [4,8,11,13,15,23,28]
private noncomputable def box805 : List (Fin 30) := [4,8,12,13,18,21,27]
private noncomputable def box806 : List (Fin 30) := [3,7,10,14,16,24,28]
private noncomputable def box807 : List (Fin 30) := [2,7,11,14,18,21,29]
private noncomputable def box808 : List (Fin 30) := [2,6,11,14,16,24,29]
private noncomputable def box809 : List (Fin 30) := [4,8,10,13,19,24,26]
private noncomputable def box810 : List (Fin 30) := [3,8,10,13,18,24,27]
private noncomputable def box811 : List (Fin 30) := [3,7,10,14,19,23,27]
private noncomputable def box812 : List (Fin 30) := [3,8,10,15,19,23,26]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(390,box657),(90,box796),(1380,box795),(150,box10),(360,box797),(660,box694),(30,box798),(30,box799),(240,box800),(60,box801),(60,box802),(120,box803),(90,box804),(360,box11),(450,box805),(330,box806),(660,box807),(270,box808),(150,box809),(180,box810),(30,box811),(210,box812)] [] 1470
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box813 : List (Fin 30) := [2,3,9,13,18,22,29]
private noncomputable def pos142 := box813 :: pos140
private noncomputable def neg142 := box813 :: neg121
private noncomputable def mask142 := fullMask 1 box813 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box813 ||| a) eq140
private noncomputable def box814 : List (Fin 30) := [3,8,10,14,19,23,26]
private noncomputable def box815 : List (Fin 30) := [5,9,11,14,19,21,25]
private noncomputable def box816 : List (Fin 30) := [4,7,12,13,17,24,26]
private noncomputable def box817 : List (Fin 30) := [2,7,11,14,21,24,26]
private noncomputable def box818 : List (Fin 30) := [5,8,11,12,17,24,26]
private noncomputable def box819 : List (Fin 30) := [1,7,11,15,19,24,28]
private noncomputable def box820 : List (Fin 30) := [4,6,8,14,20,24,27]
private noncomputable def box821 : List (Fin 30) := [1,7,10,14,21,24,28]
private noncomputable def box822 : List (Fin 30) := [1,7,8,14,20,25,29]
private noncomputable def box823 : List (Fin 30) := [6,7,10,14,20,23,25]
private noncomputable def box824 : List (Fin 30) := [4,7,10,15,19,24,25]
private noncomputable def box825 : List (Fin 30) := [4,8,11,14,16,20,28]
private noncomputable def box826 : List (Fin 30) := [4,7,11,15,20,22,25]
private noncomputable def box827 : List (Fin 30) := [6,10,11,14,17,21,25]
private noncomputable def box828 : List (Fin 30) := [4,7,12,14,19,20,27]
private noncomputable def box829 : List (Fin 30) := [7,8,11,14,18,20,26]
private noncomputable def box830 : List (Fin 30) := [3,6,12,14,20,24,26]
private noncomputable def box831 : List (Fin 30) := [4,6,10,14,20,24,26]
private noncomputable def box832 : List (Fin 30) := [4,6,11,14,20,23,26]
private noncomputable def box833 : List (Fin 30) := [3,7,9,11,20,24,28]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(1620,box657),(7380,box10),(11100,box11),(8250,box694),(300,box814),(14490,box813),(1410,box815),(60,box816),(60,box817),(3660,box818),(600,box819),(300,box820),(1710,box821),(1680,box822),(3870,box823),(600,box824),(870,box825),(5100,box826),(1890,box827),(240,box828),(1980,box829),(1110,box830),(420,box831),(330,box832),(270,box833)] [] 16170
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box834 : List (Fin 30) := [1,3,5,14,22,26,28]
private noncomputable def pos144 := box834 :: pos142
private noncomputable def neg144 := box834 :: neg121
private noncomputable def mask144 := fullMask 1 box834 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box834 ||| a) eq142
private noncomputable def box835 : List (Fin 30) := [3,6,9,11,17,24,29]
private noncomputable def box836 : List (Fin 30) := [2,8,11,17,18,24,25]
private noncomputable def box837 : List (Fin 30) := [1,7,8,13,21,24,29]
private noncomputable def box838 : List (Fin 30) := [6,9,12,14,18,20,24]
private noncomputable def box839 : List (Fin 30) := [2,9,11,12,18,21,29]
private noncomputable def box840 : List (Fin 30) := [4,7,11,16,18,21,25]
private noncomputable def box841 : List (Fin 30) := [4,8,11,13,18,21,26]
private noncomputable def box842 : List (Fin 30) := [2,9,11,15,19,23,25]
private noncomputable def box843 : List (Fin 30) := [2,7,10,13,19,21,29]
private noncomputable def box844 : List (Fin 30) := [1,6,10,15,19,23,29]
private noncomputable def box845 : List (Fin 30) := [2,7,10,15,18,23,27]
private noncomputable def box846 : List (Fin 30) := [2,7,9,13,17,23,29]
private noncomputable def box847 : List (Fin 30) := [2,6,11,14,20,23,27]
private noncomputable def box848 : List (Fin 30) := [3,8,11,12,19,22,27]
private noncomputable def box849 : List (Fin 30) := [6,7,12,13,19,21,25]
private noncomputable def box850 : List (Fin 30) := [3,7,11,15,20,22,25]
private noncomputable def box851 : List (Fin 30) := [2,4,8,13,20,25,29]
private noncomputable def box852 : List (Fin 30) := [4,8,12,13,20,21,25]
private noncomputable def box853 : List (Fin 30) := [2,9,11,17,18,20,27]
private noncomputable def box854 : List (Fin 30) := [4,7,11,12,18,22,27]
private noncomputable def box855 : List (Fin 30) := [4,9,12,16,18,20,24]
private noncomputable def leaf145 : SignCertificate.Tree 30 := .leaf [(5610,box574),(16170,box694),(6000,box657),(30990,box11),(69810,box834),(11970,box835),(1950,box836),(150,box837),(47640,box10),(28260,box838),(960,box839),(19950,box840),(10260,box841),(4560,box186),(12540,box842),(10590,box843),(30840,box844),(11730,box845),(26790,box846),(2730,box847),(60,box848),(5220,box849),(18960,box850),(13500,box851),(22680,box852),(9450,box853),(7410,box854),(5220,box855)] [] 100800
private theorem checked145 : leaf145.checkCount tally 6 475020 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 29 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box856 : List (Fin 30) := [1,9,11,12,18,22,29]
private noncomputable def box857 : List (Fin 30) := [1,9,10,14,19,23,27]
private noncomputable def box858 : List (Fin 30) := [2,4,6,16,21,24,29]
private noncomputable def box859 : List (Fin 30) := [4,8,11,14,15,23,25]
private noncomputable def box860 : List (Fin 30) := [6,8,11,13,15,20,26]
private noncomputable def box861 : List (Fin 30) := [0,6,12,16,18,24,29]
private noncomputable def box862 : List (Fin 30) := [1,5,8,17,20,23,29]
private noncomputable def box863 : List (Fin 30) := [3,7,9,11,18,24,27]
private noncomputable def box864 : List (Fin 30) := [3,7,8,10,18,25,28]
private noncomputable def box865 : List (Fin 30) := [1,7,13,16,20,23,25]
private noncomputable def box866 : List (Fin 30) := [2,7,12,15,18,22,25]
private noncomputable def box867 : List (Fin 30) := [4,5,7,14,19,22,29]
private noncomputable def box868 : List (Fin 30) := [4,5,11,13,18,24,26]
private noncomputable def box869 : List (Fin 30) := [4,5,6,11,20,25,29]
private noncomputable def box870 : List (Fin 30) := [4,5,9,11,14,26,29]
private noncomputable def box871 : List (Fin 30) := [4,8,10,14,17,20,26]
private noncomputable def box872 : List (Fin 30) := [3,8,10,14,16,22,26]
private noncomputable def box873 : List (Fin 30) := [3,8,10,13,17,22,26]
private noncomputable def leaf146 : SignCertificate.Tree 30 := .leaf [(150,box856),(28890,box857),(20640,box858),(2580,box859),(5910,box860),(7800,box861),(7230,box862),(28290,box11),(15870,box863),(4590,box864),(5280,box865),(20220,box866),(10950,box657),(2970,box867),(300,box868),(5310,box869),(4830,box870),(3030,box871),(6630,box872),(18960,box873),(9270,box694)] [] 48930
private theorem checked146 : leaf146.checkCount tally 6 475020 mask144 pos144 neg121 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 29 6 pos144 neg121 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf146 thresholdOK eq144 checked146
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 neg121 := SignCertificate.splitExcludes box834 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 neg121 := SignCertificate.splitExcludes box813 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 neg121 := SignCertificate.splitExcludes box795 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 neg121 := SignCertificate.splitExcludes box787 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 neg121 := SignCertificate.splitExcludes box773 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 neg121 := SignCertificate.splitExcludes box764 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 neg121 := SignCertificate.splitExcludes box750 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 neg121 := SignCertificate.splitExcludes box734 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 neg121 := SignCertificate.splitExcludes box724 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 neg121 := SignCertificate.splitExcludes box712 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 neg121 := SignCertificate.splitExcludes box703 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos119 neg121 := SignCertificate.splitExcludes box695 (by decide) ok124 ok123
private noncomputable def box874 : List (Fin 30) := [4,6,8,11,17,22,24]
private noncomputable def pos147 := box874 :: pos121
private noncomputable def neg147 := box874 :: neg112
private noncomputable def mask147 := fullMask 1 box874 ||| mask121
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box874 ||| a) eq121
private noncomputable def box875 : List (Fin 30) := [3,9,10,13,19,21,29]
private noncomputable def box876 : List (Fin 30) := [3,7,10,18,21,22,27]
private noncomputable def box877 : List (Fin 30) := [3,9,13,14,20,23,26]
private noncomputable def box878 : List (Fin 30) := [3,7,10,14,19,21,29]
private noncomputable def leaf148 : SignCertificate.Tree 30 := .leaf [(30,box875),(300,box657),(360,box874),(60,box10),(60,box11),(30,box876),(30,box877),(30,box878)] [] 210
private theorem checked148 : leaf148.checkCount tally 6 475020 mask121 pos121 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 29 6 pos121 neg147 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf148 thresholdOK eq121 checked148
private noncomputable def box879 : List (Fin 30) := [1,7,10,12,17,20,24]
private noncomputable def pos149 := box879 :: pos147
private noncomputable def neg149 := box879 :: neg112
private noncomputable def mask149 := fullMask 1 box879 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box879 ||| a) eq147
private noncomputable def box880 : List (Fin 30) := [3,5,7,14,21,27,29]
private noncomputable def box881 : List (Fin 30) := [4,5,9,11,22,26,29]
private noncomputable def box882 : List (Fin 30) := [3,6,9,15,16,26,29]
private noncomputable def box883 : List (Fin 30) := [4,5,8,16,21,23,29]
private noncomputable def box884 : List (Fin 30) := [3,5,15,16,22,23,27]
private noncomputable def box885 : List (Fin 30) := [4,6,9,18,22,23,27]
private noncomputable def box886 : List (Fin 30) := [4,6,9,14,22,23,28]
private noncomputable def box887 : List (Fin 30) := [4,6,11,15,22,25,26]
private noncomputable def box888 : List (Fin 30) := [4,6,11,14,19,25,27]
private noncomputable def box889 : List (Fin 30) := [3,6,11,14,23,24,27]
private noncomputable def leaf150 : SignCertificate.Tree 30 := .leaf [(360,box880),(900,box657),(60,box10),(1920,box879),(270,box881),(360,box882),(180,box883),(150,box884),(300,box11),(540,box885),(150,box886),(60,box887),(60,box888),(90,box889)] [] 1260
private theorem checked150 : leaf150.checkCount tally 6 475020 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 29 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box890 : List (Fin 30) := [3,5,10,12,18,21,23]
private noncomputable def pos151 := box890 :: pos149
private noncomputable def neg151 := box890 :: neg112
private noncomputable def mask151 := fullMask 1 box890 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box890 ||| a) eq149
private noncomputable def box891 : List (Fin 30) := [2,7,9,14,20,26,28]
private noncomputable def box892 : List (Fin 30) := [4,7,9,14,19,21,29]
private noncomputable def box893 : List (Fin 30) := [1,7,8,17,21,26,29]
private noncomputable def box894 : List (Fin 30) := [3,6,7,14,20,26,29]
private noncomputable def box895 : List (Fin 30) := [1,6,9,15,21,26,29]
private noncomputable def box896 : List (Fin 30) := [4,6,9,16,20,25,27]
private noncomputable def leaf152 : SignCertificate.Tree 30 := .leaf [(150,box657),(270,box890),(180,box10),(60,box891),(60,box892),(30,box893),(60,box894),(60,box895),(30,box896)] [] 210
private theorem checked152 : leaf152.checkCount tally 6 475020 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 29 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box897 : List (Fin 30) := [1,5,8,12,14,20,28]
private noncomputable def pos153 := box897 :: pos151
private noncomputable def neg153 := box897 :: neg112
private noncomputable def mask153 := fullMask 1 box897 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box897 ||| a) eq151
private noncomputable def box898 : List (Fin 30) := [3,4,9,16,21,24,29]
private noncomputable def box899 : List (Fin 30) := [4,6,10,18,21,24,26]
private noncomputable def box900 : List (Fin 30) := [4,6,11,17,21,23,26]
private noncomputable def box901 : List (Fin 30) := [3,7,10,17,19,23,27]
private noncomputable def box902 : List (Fin 30) := [3,7,11,17,19,24,26]
private noncomputable def box903 : List (Fin 30) := [3,4,14,17,22,25,27]
private noncomputable def box904 : List (Fin 30) := [4,7,14,18,20,22,25]
private noncomputable def box905 : List (Fin 30) := [3,7,11,16,20,22,27]
private noncomputable def box906 : List (Fin 30) := [4,7,11,16,21,22,26]
private noncomputable def box907 : List (Fin 30) := [3,7,11,15,20,25,26]
private noncomputable def box908 : List (Fin 30) := [4,7,12,16,22,23,25]
private noncomputable def box909 : List (Fin 30) := [4,7,14,16,20,23,25]
private noncomputable def box910 : List (Fin 30) := [3,9,11,17,22,23,25]
private noncomputable def leaf154 : SignCertificate.Tree 30 := .leaf [(600,box657),(1440,box897),(510,box10),(60,box898),(180,box899),(480,box900),(360,box901),(300,box902),(90,box903),(90,box904),(90,box905),(30,box906),(60,box907),(60,box908),(60,box909),(90,box910)] [] 1050
private theorem checked154 : leaf154.checkCount tally 6 475020 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 29 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box911 : List (Fin 30) := [3,5,7,9,14,20,29]
private noncomputable def pos155 := box911 :: pos153
private noncomputable def neg155 := box911 :: neg112
private noncomputable def mask155 := fullMask 1 box911 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box911 ||| a) eq153
private noncomputable def box912 : List (Fin 30) := [4,10,12,18,20,22,24]
private noncomputable def box913 : List (Fin 30) := [2,10,12,17,21,22,26]
private noncomputable def box914 : List (Fin 30) := [1,10,12,20,21,23,27]
private noncomputable def box915 : List (Fin 30) := [4,8,11,15,22,23,25]
private noncomputable def box916 : List (Fin 30) := [6,9,12,13,18,22,26]
private noncomputable def leaf156 : SignCertificate.Tree 30 := .leaf [(180,box657),(210,box911),(180,box10),(150,box900),(30,box912),(30,box913),(30,box11),(30,box914),(30,box915),(30,box916)] [] 210
private theorem checked156 : leaf156.checkCount tally 6 475020 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 29 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box917 : List (Fin 30) := [2,3,6,7,15,25,29]
private noncomputable def pos157 := box917 :: pos155
private noncomputable def neg157 := box917 :: neg112
private noncomputable def mask157 : Nat := unionDigits% 30 1 1 mask117 [4,6,8,10,14,18,26] [0,4,6,15,23,26,27] [4,6,8,11,17,22,24] [1,7,10,12,17,20,24] [3,5,10,12,18,21,23] [1,5,8,12,14,20,28] [3,5,7,9,14,20,29] [2,3,6,7,15,25,29]
private theorem cached157 : fullMask 1 box917 ||| mask155 = mask157 := by decide +kernel
private theorem eq157 : fullUnion 1 pos157 = mask157 := (congrArg (fun a => fullMask 1 box917 ||| a) eq155).trans cached157
private noncomputable def box918 : List (Fin 30) := [4,8,12,14,19,22,26]
private noncomputable def box919 : List (Fin 30) := [8,10,11,13,18,21,26]
private noncomputable def box920 : List (Fin 30) := [4,8,11,19,22,23,24]
private noncomputable def box921 : List (Fin 30) := [4,10,11,14,20,23,25]
private noncomputable def box922 : List (Fin 30) := [1,8,13,18,21,23,27]
private noncomputable def box923 : List (Fin 30) := [8,9,13,14,18,23,24]
private noncomputable def leaf158 : SignCertificate.Tree 30 := .leaf [(210,box917),(90,box918),(210,box11),(30,box919),(150,box10),(30,box920),(90,box921),(60,box922),(30,box923)] [] 210
private theorem checked158 : leaf158.checkCount tally 6 475020 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 29 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box924 : List (Fin 30) := [0,9,12,16,17,22,25]
private noncomputable def pos159 := box924 :: pos157
private noncomputable def neg159 := box924 :: neg112
private noncomputable def mask159 := fullMask 1 box924 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box924 ||| a) eq157
private noncomputable def box925 : List (Fin 30) := [3,5,6,13,18,21,27]
private noncomputable def pos160 := box925 :: pos157
private noncomputable def neg160 := box925 :: neg159
private noncomputable def mask160 := fullMask 1 box925 ||| mask157
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box925 ||| a) eq157
private noncomputable def box926 : List (Fin 30) := [2,7,9,12,21,24,29]
private noncomputable def box927 : List (Fin 30) := [2,7,10,11,20,26,29]
private noncomputable def box928 : List (Fin 30) := [1,6,10,19,22,24,28]
private noncomputable def box929 : List (Fin 30) := [1,4,8,20,23,26,29]
private noncomputable def box930 : List (Fin 30) := [1,7,11,15,20,23,29]
private noncomputable def box931 : List (Fin 30) := [1,8,10,14,20,24,29]
private noncomputable def box932 : List (Fin 30) := [1,10,11,15,21,23,28]
private noncomputable def box933 : List (Fin 30) := [1,8,11,15,20,24,28]
private noncomputable def box934 : List (Fin 30) := [4,8,10,14,20,23,26]
private noncomputable def box935 : List (Fin 30) := [4,7,11,14,19,24,26]
private noncomputable def box936 : List (Fin 30) := [2,4,11,16,22,23,29]
private noncomputable def box937 : List (Fin 30) := [2,4,10,16,21,24,29]
private noncomputable def leaf161 : SignCertificate.Tree 30 := .leaf [(480,box926),(960,box927),(6780,box925),(150,box928),(2430,box657),(60,box929),(4350,box924),(420,box930),(1950,box931),(420,box932),(1560,box933),(1260,box934),(600,box935),(870,box936),(90,box937)] [(1680,box12)] 4830
private theorem checked161 : leaf161.checkCount tally 6 475020 mask157 pos157 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 29 6 pos157 neg160 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf161 thresholdOK eq157 checked161
private noncomputable def box938 : List (Fin 30) := [1,4,5,7,21,26,29]
private noncomputable def pos162 := box938 :: pos160
private noncomputable def neg162 := box938 :: neg159
private noncomputable def mask162 := fullMask 1 box938 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box938 ||| a) eq160
private noncomputable def box939 : List (Fin 30) := [2,6,12,16,19,24,27]
private noncomputable def box940 : List (Fin 30) := [3,9,10,16,18,22,27]
private noncomputable def box941 : List (Fin 30) := [3,9,11,14,18,22,27]
private noncomputable def box942 : List (Fin 30) := [3,8,11,14,18,23,27]
private noncomputable def box943 : List (Fin 30) := [6,10,13,15,19,20,24]
private noncomputable def box944 : List (Fin 30) := [6,9,12,15,17,23,24]
private noncomputable def box945 : List (Fin 30) := [6,9,12,16,17,22,24]
private noncomputable def box946 : List (Fin 30) := [6,9,13,16,18,20,24]
private noncomputable def box947 : List (Fin 30) := [2,8,10,13,21,23,28]
private noncomputable def box948 : List (Fin 30) := [3,9,10,12,18,24,28]
private noncomputable def box949 : List (Fin 30) := [2,6,9,17,19,24,28]
private noncomputable def box950 : List (Fin 30) := [6,8,11,15,20,22,24]
private noncomputable def box951 : List (Fin 30) := [2,6,12,14,20,23,28]
private noncomputable def box952 : List (Fin 30) := [3,10,11,14,19,20,28]
private noncomputable def box953 : List (Fin 30) := [6,11,12,15,19,20,24]
private noncomputable def leaf163 : SignCertificate.Tree 30 := .leaf [(30,box939),(360,box657),(840,box938),(90,box940),(60,box941),(510,box942),(240,box943),(480,box924),(60,box944),(30,box945),(150,box946),(90,box947),(30,box948),(30,box949),(150,box10),(90,box950),(180,box951),(150,box952),(30,box953)] [] 840
private theorem checked163 : leaf163.checkCount tally 6 475020 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 29 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box954 : List (Fin 30) := [1,3,6,12,20,24,29]
private noncomputable def pos164 := box954 :: pos162
private noncomputable def neg164 := box954 :: neg159
private noncomputable def mask164 := fullMask 1 box954 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box954 ||| a) eq162
private noncomputable def box955 : List (Fin 30) := [4,8,10,14,16,22,28]
private noncomputable def box956 : List (Fin 30) := [5,7,10,14,18,22,27]
private noncomputable def box957 : List (Fin 30) := [5,7,10,11,21,23,28]
private noncomputable def box958 : List (Fin 30) := [2,7,9,15,20,23,28]
private noncomputable def box959 : List (Fin 30) := [5,7,9,16,19,23,26]
private noncomputable def box960 : List (Fin 30) := [2,8,11,17,21,22,26]
private noncomputable def box961 : List (Fin 30) := [4,8,9,15,18,23,27]
private noncomputable def box962 : List (Fin 30) := [4,9,10,16,19,21,26]
private noncomputable def box963 : List (Fin 30) := [4,8,11,15,18,21,26]
private noncomputable def box964 : List (Fin 30) := [4,8,10,15,18,23,26]
private noncomputable def box965 : List (Fin 30) := [4,7,11,14,17,23,27]
private noncomputable def box966 : List (Fin 30) := [5,8,10,13,17,23,27]
private noncomputable def box967 : List (Fin 30) := [5,9,11,14,17,21,26]
private noncomputable def leaf165 : SignCertificate.Tree 30 := .leaf [(300,box657),(420,box954),(30,box955),(180,box956),(60,box957),(30,box958),(60,box959),(90,box960),(90,box961),(60,box962),(120,box963),(30,box964),(90,box965),(60,box966),(60,box967),(120,box924)] [] 420
private theorem checked165 : leaf165.checkCount tally 6 475020 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 29 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box968 : List (Fin 30) := [3,5,9,11,20,21,26]
private noncomputable def pos166 := box968 :: pos164
private noncomputable def neg166 := box968 :: neg159
private noncomputable def mask166 := fullMask 1 box968 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box968 ||| a) eq164
private noncomputable def box969 : List (Fin 30) := [4,6,8,15,18,23,29]
private noncomputable def box970 : List (Fin 30) := [4,7,8,14,17,23,29]
private noncomputable def box971 : List (Fin 30) := [1,6,13,17,18,23,29]
private noncomputable def box972 : List (Fin 30) := [2,7,12,15,18,23,27]
private noncomputable def box973 : List (Fin 30) := [5,6,14,16,18,23,25]
private noncomputable def box974 : List (Fin 30) := [6,7,13,14,21,23,24]
private noncomputable def box975 : List (Fin 30) := [1,7,12,14,18,24,29]
private noncomputable def box976 : List (Fin 30) := [4,7,14,16,20,22,24]
private noncomputable def box977 : List (Fin 30) := [6,7,12,15,19,23,24]
private noncomputable def box978 : List (Fin 30) := [6,7,13,15,19,22,24]
private noncomputable def box979 : List (Fin 30) := [4,6,9,14,18,23,28]
private noncomputable def box980 : List (Fin 30) := [4,7,10,13,19,23,27]
private noncomputable def leaf167 : SignCertificate.Tree 30 := .leaf [(1080,box657),(1680,box968),(210,box969),(630,box10),(420,box970),(180,box971),(180,box972),(90,box973),(30,box974),(450,box975),(90,box976),(90,box924),(90,box11),(30,box977),(30,box978),(90,box979),(30,box980)] [] 1260
private theorem checked167 : leaf167.checkCount tally 6 475020 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 29 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box981 : List (Fin 30) := [1,6,8,13,15,24,27]
private noncomputable def pos168 := box981 :: pos166
private noncomputable def neg168 := box981 :: neg159
private noncomputable def mask168 := fullMask 1 box981 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box981 ||| a) eq166
private noncomputable def box982 : List (Fin 30) := [4,5,10,11,19,26,29]
private noncomputable def box983 : List (Fin 30) := [3,4,7,17,20,26,29]
private noncomputable def box984 : List (Fin 30) := [4,7,9,18,20,22,26]
private noncomputable def box985 : List (Fin 30) := [2,4,9,18,21,23,29]
private noncomputable def box986 : List (Fin 30) := [3,7,10,14,18,22,28]
private noncomputable def box987 : List (Fin 30) := [3,7,9,14,18,23,28]
private noncomputable def box988 : List (Fin 30) := [5,7,11,14,20,22,25]
private noncomputable def box989 : List (Fin 30) := [2,7,11,15,20,21,28]
private noncomputable def box990 : List (Fin 30) := [3,7,11,17,19,23,25]
private noncomputable def box991 : List (Fin 30) := [2,5,10,12,20,26,29]
private noncomputable def box992 : List (Fin 30) := [3,5,9,14,20,23,29]
private noncomputable def box993 : List (Fin 30) := [3,10,11,14,18,22,26]
private noncomputable def box994 : List (Fin 30) := [4,7,10,15,20,22,26]
private noncomputable def box995 : List (Fin 30) := [2,4,10,14,19,26,29]
private noncomputable def leaf169 : SignCertificate.Tree 30 := .leaf [(120,box657),(120,box982),(210,box924),(630,box981),(30,box983),(30,box984),(270,box985),(60,box986),(90,box987),(60,box988),(30,box989),(330,box11),(240,box990),(90,box991),(30,box992),(180,box993),(90,box994),(90,box995)] [] 630
private theorem checked169 : leaf169.checkCount tally 6 475020 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 29 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box996 : List (Fin 30) := [1,5,8,11,18,23,29]
private noncomputable def pos170 := box996 :: pos168
private noncomputable def neg170 := box996 :: neg159
private noncomputable def mask170 := fullMask 1 box996 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box996 ||| a) eq168
private noncomputable def box997 : List (Fin 30) := [4,9,10,14,16,22,27]
private noncomputable def box998 : List (Fin 30) := [3,8,10,16,19,22,26]
private noncomputable def box999 : List (Fin 30) := [2,9,10,17,21,22,26]
private noncomputable def box1000 : List (Fin 30) := [4,7,10,13,20,24,26]
private noncomputable def box1001 : List (Fin 30) := [5,7,12,14,17,21,26]
private noncomputable def box1002 : List (Fin 30) := [3,7,12,14,20,21,27]
private noncomputable def box1003 : List (Fin 30) := [4,6,10,15,20,22,27]
private noncomputable def box1004 : List (Fin 30) := [4,6,9,17,20,22,27]
private noncomputable def box1005 : List (Fin 30) := [4,6,10,13,17,24,28]
private noncomputable def box1006 : List (Fin 30) := [3,7,10,14,21,24,26]
private noncomputable def box1007 : List (Fin 30) := [3,6,10,14,18,23,28]
private noncomputable def box1008 : List (Fin 30) := [2,6,9,14,21,24,28]
private noncomputable def box1009 : List (Fin 30) := [3,6,10,16,19,23,27]
private noncomputable def box1010 : List (Fin 30) := [4,6,11,14,19,24,26]
private noncomputable def box1011 : List (Fin 30) := [4,6,12,16,17,24,26]
private noncomputable def box1012 : List (Fin 30) := [4,6,13,16,19,20,27]
private noncomputable def box1013 : List (Fin 30) := [3,6,9,15,20,24,27]
private noncomputable def box1014 : List (Fin 30) := [2,4,9,16,20,24,29]
private noncomputable def box1015 : List (Fin 30) := [3,6,9,16,19,22,28]
private noncomputable def box1016 : List (Fin 30) := [4,7,10,14,17,21,28]
private noncomputable def box1017 : List (Fin 30) := [3,7,13,15,19,21,26]
private noncomputable def leaf171 : SignCertificate.Tree 30 := .leaf [(4950,box657),(6900,box996),(570,box997),(30,box998),(390,box999),(990,box1000),(30,box1001),(2400,box1002),(1170,box1003),(1170,box1004),(2970,box924),(30,box1005),(2580,box1006),(30,box1007),(600,box1008),(450,box1009),(30,box1010),(1650,box1011),(600,box1012),(570,box1013),(30,box1014),(630,box1015),(690,box1016),(240,box1017)] [] 6930
private theorem checked171 : leaf171.checkCount tally 6 475020 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 29 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1018 : List (Fin 30) := [1,5,8,16,21,22,26]
private noncomputable def pos172 := box1018 :: pos170
private noncomputable def neg172 := box1018 :: neg159
private noncomputable def mask172 := fullMask 1 box1018 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1018 ||| a) eq170
private noncomputable def box1019 : List (Fin 30) := [3,4,11,13,20,24,29]
private noncomputable def box1020 : List (Fin 30) := [6,7,9,13,17,23,27]
private noncomputable def box1021 : List (Fin 30) := [3,6,12,14,18,20,29]
private noncomputable def box1022 : List (Fin 30) := [3,7,11,14,18,20,28]
private noncomputable def box1023 : List (Fin 30) := [3,7,10,11,20,23,29]
private noncomputable def box1024 : List (Fin 30) := [3,6,11,15,17,20,29]
private noncomputable def box1025 : List (Fin 30) := [4,7,10,12,17,26,27]
private noncomputable def box1026 : List (Fin 30) := [4,9,11,14,17,21,25]
private noncomputable def box1027 : List (Fin 30) := [5,7,9,11,17,23,29]
private noncomputable def box1028 : List (Fin 30) := [3,6,9,12,19,24,29]
private noncomputable def box1029 : List (Fin 30) := [4,6,10,12,17,23,29]
private noncomputable def box1030 : List (Fin 30) := [2,7,10,12,18,24,29]
private noncomputable def box1031 : List (Fin 30) := [4,7,9,11,18,24,29]
private noncomputable def box1032 : List (Fin 30) := [4,6,10,14,17,24,27]
private noncomputable def box1033 : List (Fin 30) := [4,8,10,14,18,20,27]
private noncomputable def box1034 : List (Fin 30) := [3,6,11,13,20,24,27]
private noncomputable def box1035 : List (Fin 30) := [3,6,11,14,19,23,27]
private noncomputable def box1036 : List (Fin 30) := [4,6,9,14,20,23,27]
private noncomputable def box1037 : List (Fin 30) := [4,9,12,15,18,20,24]
private noncomputable def box1038 : List (Fin 30) := [4,9,12,13,15,22,27]
private noncomputable def leaf173 : SignCertificate.Tree 30 := .leaf [(33120,box657),(1530,box1019),(1860,box1020),(45330,box1018),(2010,box1021),(12450,box1022),(9840,box1023),(4170,box1024),(1770,box1025),(240,box1026),(12690,box924),(240,box1027),(5430,box1028),(2940,box1029),(12450,box1030),(6960,box1031),(13740,box1032),(4830,box1033),(3120,box1034),(7020,box1035),(5280,box1036),(2340,box1037),(5940,box1038)] [] 45570
private theorem checked173 : leaf173.checkCount tally 6 475020 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 29 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1039 : List (Fin 30) := [3,5,7,11,18,23,29]
private noncomputable def pos174 := box1039 :: pos172
private noncomputable def neg174 := box1039 :: neg159
private noncomputable def mask174 : Nat := unionDigits% 30 1 1 mask157 [3,5,6,13,18,21,27] [1,4,5,7,21,26,29] [1,3,6,12,20,24,29] [3,5,9,11,20,21,26] [1,6,8,13,15,24,27] [1,5,8,11,18,23,29] [1,5,8,16,21,22,26] [3,5,7,11,18,23,29]
private theorem cached174 : fullMask 1 box1039 ||| mask172 = mask174 := by decide +kernel
private theorem eq174 : fullUnion 1 pos174 = mask174 := (congrArg (fun a => fullMask 1 box1039 ||| a) eq172).trans cached174
private noncomputable def box1040 : List (Fin 30) := [2,4,9,19,20,24,28]
private noncomputable def box1041 : List (Fin 30) := [1,6,10,13,19,26,29]
private noncomputable def box1042 : List (Fin 30) := [2,8,12,13,20,23,26]
private noncomputable def box1043 : List (Fin 30) := [4,6,8,14,21,24,27]
private noncomputable def box1044 : List (Fin 30) := [1,6,12,14,21,24,28]
private noncomputable def box1045 : List (Fin 30) := [6,7,10,14,18,20,26]
private noncomputable def box1046 : List (Fin 30) := [4,7,10,14,18,22,26]
private noncomputable def box1047 : List (Fin 30) := [4,8,10,14,20,21,25]
private noncomputable def box1048 : List (Fin 30) := [4,6,9,15,20,24,26]
private noncomputable def box1049 : List (Fin 30) := [4,6,10,13,18,24,27]
private noncomputable def box1050 : List (Fin 30) := [2,6,9,15,22,24,27]
private noncomputable def box1051 : List (Fin 30) := [2,6,10,14,19,26,27]
private noncomputable def box1052 : List (Fin 30) := [3,6,11,14,19,22,27]
private noncomputable def box1053 : List (Fin 30) := [4,9,10,14,18,19,27]
private noncomputable def box1054 : List (Fin 30) := [1,9,13,14,20,23,27]
private noncomputable def box1055 : List (Fin 30) := [6,8,12,14,19,20,23]
private noncomputable def box1056 : List (Fin 30) := [4,9,12,14,17,21,24]
private noncomputable def leaf175 : SignCertificate.Tree 30 := .leaf [(30,box1040),(330,box1041),(2790,box924),(4080,box1039),(30,box1042),(3330,box657),(1110,box1043),(30,box1044),(30,box1045),(300,box1046),(1890,box1047),(90,box1048),(600,box1049),(990,box1050),(30,box1051),(330,box1052),(1020,box11),(30,box1053),(120,box1054),(1200,box10),(180,box1055),(360,box1056)] [] 4410
private theorem checked175 : leaf175.checkCount tally 6 475020 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 29 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1057 : List (Fin 30) := [1,3,8,16,18,26,29]
private noncomputable def pos176 := box1057 :: pos174
private noncomputable def neg176 := box1057 :: neg159
private noncomputable def mask176 := fullMask 1 box1057 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1057 ||| a) eq174
private noncomputable def box1058 : List (Fin 30) := [3,7,11,14,17,20,27]
private noncomputable def box1059 : List (Fin 30) := [2,6,9,11,20,25,29]
private noncomputable def box1060 : List (Fin 30) := [5,7,10,12,17,21,27]
private noncomputable def box1061 : List (Fin 30) := [5,7,10,13,19,21,25]
private noncomputable def box1062 : List (Fin 30) := [5,6,9,12,21,23,27]
private noncomputable def box1063 : List (Fin 30) := [4,7,11,13,21,23,24]
private noncomputable def box1064 : List (Fin 30) := [4,6,9,11,21,24,28]
private noncomputable def box1065 : List (Fin 30) := [1,9,11,14,19,23,27]
private noncomputable def box1066 : List (Fin 30) := [4,7,10,14,20,23,24]
private noncomputable def box1067 : List (Fin 30) := [1,6,9,12,22,25,29]
private noncomputable def box1068 : List (Fin 30) := [4,7,11,12,17,22,27]
private noncomputable def box1069 : List (Fin 30) := [4,6,11,14,17,21,27]
private noncomputable def box1070 : List (Fin 30) := [2,6,9,14,22,24,27]
private noncomputable def box1071 : List (Fin 30) := [5,7,11,13,15,22,26]
private noncomputable def box1072 : List (Fin 30) := [1,6,9,15,22,24,28]
private noncomputable def box1073 : List (Fin 30) := [4,8,10,11,17,22,28]
private noncomputable def box1074 : List (Fin 30) := [5,9,11,13,17,20,24]
private noncomputable def box1075 : List (Fin 30) := [5,8,10,14,20,21,23]
private noncomputable def box1076 : List (Fin 30) := [3,8,11,15,17,22,24]
private noncomputable def box1077 : List (Fin 30) := [3,6,9,13,19,23,28]
private noncomputable def box1078 : List (Fin 30) := [3,6,10,15,18,22,27]
private noncomputable def box1079 : List (Fin 30) := [4,9,10,14,18,21,24]
private noncomputable def box1080 : List (Fin 30) := [4,7,10,11,19,24,27]
private noncomputable def box1081 : List (Fin 30) := [2,6,11,15,20,23,26]
private noncomputable def box1082 : List (Fin 30) := [1,4,10,17,22,24,28]
private noncomputable def leaf177 : SignCertificate.Tree 30 := .leaf [(25530,box657),(5250,box924),(990,box1058),(33480,box1057),(4170,box1059),(2700,box1060),(2700,box1061),(7410,box1062),(2460,box1063),(870,box1064),(11220,box11),(1080,box1065),(17790,box1066),(4350,box1067),(11070,box1068),(4620,box1069),(7500,box1070),(3720,box1071),(1320,box1072),(390,box1073),(6690,box1074),(7560,box1075),(570,box1076),(900,box1077),(6060,box1078),(2460,box1079),(570,box1080),(4800,box1081),(1770,box1082)] [] 42000
private theorem checked177 : leaf177.checkCount tally 6 475020 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 29 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1083 : List (Fin 30) := [1,7,12,14,20,22,26]
private noncomputable def box1084 : List (Fin 30) := [1,7,11,17,19,21,26]
private noncomputable def box1085 : List (Fin 30) := [1,7,11,16,17,20,28]
private noncomputable def box1086 : List (Fin 30) := [1,6,16,17,18,21,26]
private noncomputable def box1087 : List (Fin 30) := [2,7,9,18,20,22,24]
private noncomputable def box1088 : List (Fin 30) := [4,6,10,11,15,22,29]
private noncomputable def box1089 : List (Fin 30) := [4,5,6,11,23,27,28]
private noncomputable def box1090 : List (Fin 30) := [3,4,6,10,23,28,29]
private noncomputable def box1091 : List (Fin 30) := [0,6,12,14,18,26,29]
private noncomputable def box1092 : List (Fin 30) := [2,3,12,16,19,24,27]
private noncomputable def box1093 : List (Fin 30) := [2,4,10,15,19,24,27]
private noncomputable def box1094 : List (Fin 30) := [2,4,11,14,18,25,27]
private noncomputable def box1095 : List (Fin 30) := [3,4,10,14,19,24,27]
private noncomputable def box1096 : List (Fin 30) := [3,4,11,15,18,22,27]
private noncomputable def box1097 : List (Fin 30) := [5,8,9,14,16,19,24]
private noncomputable def box1098 : List (Fin 30) := [5,8,9,13,16,19,25]
private noncomputable def box1099 : List (Fin 30) := [1,3,8,13,24,27,29]
private noncomputable def box1100 : List (Fin 30) := [0,3,8,18,23,27,29]
private noncomputable def leaf178 : SignCertificate.Tree 30 := .leaf [(7650,box1083),(2550,box1084),(2430,box1085),(2460,box1086),(5640,box1087),(6210,box1088),(1770,box1089),(4020,box1090),(2040,box1091),(2250,box1092),(960,box1093),(1290,box1094),(3030,box1095),(2970,box1096),(3360,box924),(1920,box11),(3210,box1097),(8010,box1098),(2130,box1099),(7080,box657),(2820,box1100)] [] 17220
private theorem checked178 : leaf178.checkCount tally 6 475020 mask176 pos176 neg159 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 29 6 pos176 neg159 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf178 thresholdOK eq176 checked178
private theorem ok176 : SignCertificate.Excludes 29 6 pos174 neg159 := SignCertificate.splitExcludes box1057 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 29 6 pos172 neg159 := SignCertificate.splitExcludes box1039 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 29 6 pos170 neg159 := SignCertificate.splitExcludes box1018 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 29 6 pos168 neg159 := SignCertificate.splitExcludes box996 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 29 6 pos166 neg159 := SignCertificate.splitExcludes box981 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 29 6 pos164 neg159 := SignCertificate.splitExcludes box968 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 29 6 pos162 neg159 := SignCertificate.splitExcludes box954 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 29 6 pos160 neg159 := SignCertificate.splitExcludes box938 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 29 6 pos157 neg159 := SignCertificate.splitExcludes box925 (by decide) ok162 ok161
private noncomputable def box1101 : List (Fin 30) := [1,3,6,9,14,27,29]
private noncomputable def pos179 := box1101 :: pos159
private noncomputable def neg179 := box1101 :: neg112
private noncomputable def mask179 := fullMask 1 box1101 ||| mask159
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1101 ||| a) eq159
private noncomputable def box1102 : List (Fin 30) := [7,9,12,15,17,23,24]
private noncomputable def box1103 : List (Fin 30) := [6,8,10,17,20,23,24]
private noncomputable def box1104 : List (Fin 30) := [7,10,12,15,20,22,23]
private noncomputable def box1105 : List (Fin 30) := [4,8,11,16,18,21,26]
private noncomputable def box1106 : List (Fin 30) := [3,7,12,17,20,23,25]
private noncomputable def box1107 : List (Fin 30) := [4,8,13,15,18,22,25]
private noncomputable def box1108 : List (Fin 30) := [5,7,11,16,18,23,25]
private noncomputable def box1109 : List (Fin 30) := [4,8,11,14,18,23,26]
private noncomputable def box1110 : List (Fin 30) := [2,7,13,17,19,23,26]
private noncomputable def box1111 : List (Fin 30) := [4,9,11,16,21,23,24]
private noncomputable def box1112 : List (Fin 30) := [5,8,11,18,19,22,24]
private noncomputable def box1113 : List (Fin 30) := [5,9,11,17,20,21,24]
private noncomputable def box1114 : List (Fin 30) := [2,8,10,16,22,24,26]
private noncomputable def box1115 : List (Fin 30) := [2,7,10,17,22,24,26]
private noncomputable def box1116 : List (Fin 30) := [4,8,11,13,19,23,26]
private noncomputable def box1117 : List (Fin 30) := [4,10,11,13,18,23,26]
private noncomputable def leaf180 : SignCertificate.Tree 30 := .leaf [(1170,box657),(2520,box1101),(240,box1102),(120,box1103),(330,box1104),(630,box1105),(1350,box11),(600,box1106),(600,box1107),(150,box1108),(210,box1109),(390,box1110),(150,box1111),(630,box1112),(390,box1113),(240,box1114),(720,box1115),(30,box10),(60,box1116),(300,box1117)] [(30,box694)] 2520
private theorem checked180 : leaf180.checkCount tally 6 475020 mask159 pos159 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 29 6 pos159 neg179 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf180 thresholdOK eq159 checked180
private noncomputable def box1118 : List (Fin 30) := [1,7,9,14,16,18,27]
private noncomputable def pos181 := box1118 :: pos179
private noncomputable def neg181 := box1118 :: neg112
private noncomputable def mask181 := fullMask 1 box1118 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1118 ||| a) eq179
private noncomputable def box1119 : List (Fin 30) := [3,5,10,18,23,24,26]
private noncomputable def box1120 : List (Fin 30) := [4,5,8,12,22,24,29]
private noncomputable def box1121 : List (Fin 30) := [4,6,10,11,21,23,29]
private noncomputable def box1122 : List (Fin 30) := [4,8,10,17,20,22,25]
private noncomputable def box1123 : List (Fin 30) := [3,8,11,18,20,22,25]
private noncomputable def box1124 : List (Fin 30) := [3,6,10,17,20,24,26]
private noncomputable def box1125 : List (Fin 30) := [3,6,11,15,20,24,26]
private noncomputable def box1126 : List (Fin 30) := [4,7,10,13,21,24,26]
private noncomputable def box1127 : List (Fin 30) := [2,8,11,15,22,23,26]
private noncomputable def box1128 : List (Fin 30) := [2,5,11,13,21,23,29]
private noncomputable def box1129 : List (Fin 30) := [4,6,8,12,22,23,29]
private noncomputable def box1130 : List (Fin 30) := [3,5,11,12,21,23,29]
private noncomputable def box1131 : List (Fin 30) := [4,6,11,16,20,22,26]
private noncomputable def leaf182 : SignCertificate.Tree 30 := .leaf [(300,box657),(420,box1118),(30,box1119),(90,box1120),(60,box1121),(120,box11),(90,box1122),(30,box1123),(180,box1124),(60,box1125),(60,box1126),(60,box1127),(60,box1128),(90,box1129),(120,box1130),(30,box1131)] [] 420
private theorem checked182 : leaf182.checkCount tally 6 475020 mask179 pos179 neg181 := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 29 6 pos179 neg181 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf182 thresholdOK eq179 checked182
private noncomputable def box1132 : List (Fin 30) := [2,4,9,13,18,23,26]
private noncomputable def pos183 := box1132 :: pos181
private noncomputable def neg183 := box1132 :: neg112
private noncomputable def mask183 := fullMask 1 box1132 ||| mask181
private theorem eq183 : fullUnion 1 pos183 = mask183 := congrArg (fun a => fullMask 1 box1132 ||| a) eq181
private noncomputable def box1133 : List (Fin 30) := [3,6,11,12,20,22,29]
private noncomputable def box1134 : List (Fin 30) := [5,7,11,15,19,22,25]
private noncomputable def box1135 : List (Fin 30) := [1,6,10,14,20,25,29]
private noncomputable def box1136 : List (Fin 30) := [1,6,10,15,20,24,29]
private noncomputable def box1137 : List (Fin 30) := [6,7,11,14,15,24,27]
private noncomputable def box1138 : List (Fin 30) := [3,7,8,14,20,22,29]
private noncomputable def box1139 : List (Fin 30) := [3,7,11,15,20,21,27]
private noncomputable def box1140 : List (Fin 30) := [1,6,11,15,21,25,28]
private noncomputable def box1141 : List (Fin 30) := [3,6,8,15,22,25,27]
private noncomputable def box1142 : List (Fin 30) := [1,7,11,13,21,24,29]
private noncomputable def box1143 : List (Fin 30) := [5,7,12,14,20,22,25]
private noncomputable def box1144 : List (Fin 30) := [3,7,11,12,20,25,27]
private noncomputable def box1145 : List (Fin 30) := [3,6,10,14,17,22,29]
private noncomputable def box1146 : List (Fin 30) := [3,5,7,13,22,25,29]
private noncomputable def leaf184 : SignCertificate.Tree 30 := .leaf [(60,box657),(270,box10),(420,box1132),(90,box1133),(90,box1134),(270,box11),(60,box1135),(60,box1136),(60,box1137),(120,box1138),(30,box1139),(90,box1140),(30,box1141),(30,box1142),(30,box1143),(30,box1144),(30,box1145),(30,box1146)] [] 420
private theorem checked184 : leaf184.checkCount tally 6 475020 mask181 pos181 neg183 := by decide +kernel
private theorem ok184 : SignCertificate.Excludes 29 6 pos181 neg183 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf184 thresholdOK eq181 checked184
private noncomputable def box1147 : List (Fin 30) := [1,4,6,12,21,23,29]
private noncomputable def pos185 := box1147 :: pos183
private noncomputable def neg185 := box1147 :: neg112
private noncomputable def mask185 := fullMask 1 box1147 ||| mask183
private theorem eq185 : fullUnion 1 pos185 = mask185 := congrArg (fun a => fullMask 1 box1147 ||| a) eq183
private noncomputable def box1148 : List (Fin 30) := [3,9,11,14,17,22,27]
private noncomputable def box1149 : List (Fin 30) := [3,8,11,16,18,22,26]
private noncomputable def box1150 : List (Fin 30) := [5,8,10,14,18,22,26]
private noncomputable def box1151 : List (Fin 30) := [3,7,9,16,20,25,26]
private noncomputable def box1152 : List (Fin 30) := [3,7,9,17,20,24,26]
private noncomputable def box1153 : List (Fin 30) := [5,7,11,14,18,20,27]
private noncomputable def box1154 : List (Fin 30) := [7,9,11,16,18,20,24]
private noncomputable def box1155 : List (Fin 30) := [5,8,11,16,18,22,24]
private noncomputable def box1156 : List (Fin 30) := [3,7,10,15,17,24,27]
private noncomputable def box1157 : List (Fin 30) := [5,8,10,13,19,22,26]
private noncomputable def leaf186 : SignCertificate.Tree 30 := .leaf [(180,box657),(210,box1147),(60,box1148),(60,box10),(30,box1149),(60,box1150),(30,box1151),(60,box1152),(60,box1153),(30,box1154),(30,box282),(30,box1155),(30,box1156),(30,box1157)] [] 210
private theorem checked186 : leaf186.checkCount tally 6 475020 mask183 pos183 neg185 := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 29 6 pos183 neg185 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf186 thresholdOK eq183 checked186
private noncomputable def box1158 : List (Fin 30) := [1,3,8,12,20,24,29]
private noncomputable def pos187 := box1158 :: pos185
private noncomputable def neg187 := box1158 :: neg112
private noncomputable def mask187 := fullMask 1 box1158 ||| mask185
private theorem eq187 : fullUnion 1 pos187 = mask187 := congrArg (fun a => fullMask 1 box1158 ||| a) eq185
private noncomputable def box1159 : List (Fin 30) := [4,6,10,14,18,23,27]
private noncomputable def box1160 : List (Fin 30) := [4,6,9,16,18,23,27]
private noncomputable def box1161 : List (Fin 30) := [5,7,10,15,17,22,26]
private noncomputable def box1162 : List (Fin 30) := [5,9,11,17,19,21,23]
private noncomputable def box1163 : List (Fin 30) := [2,7,11,16,20,23,26]
private noncomputable def box1164 : List (Fin 30) := [2,9,11,14,20,22,27]
private noncomputable def box1165 : List (Fin 30) := [5,7,11,14,18,21,26]
private noncomputable def box1166 : List (Fin 30) := [4,7,11,13,21,22,26]
private noncomputable def box1167 : List (Fin 30) := [6,9,10,14,17,22,25]
private noncomputable def box1168 : List (Fin 30) := [4,6,11,14,17,21,28]
private noncomputable def leaf188 : SignCertificate.Tree 30 := .leaf [(150,box657),(210,box1158),(60,box1159),(90,box1160),(30,box10),(90,box1161),(30,box11),(30,box1162),(30,box1163),(30,box1164),(60,box1165),(30,box1166),(30,box1167),(30,box1168)] [] 210
private theorem checked188 : leaf188.checkCount tally 6 475020 mask185 pos185 neg187 := by decide +kernel
private theorem ok188 : SignCertificate.Excludes 29 6 pos185 neg187 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf188 thresholdOK eq185 checked188
private noncomputable def box1169 : List (Fin 30) := [1,8,11,16,18,20,24]
private noncomputable def pos189 := box1169 :: pos187
private noncomputable def neg189 := box1169 :: neg112
private noncomputable def mask189 := fullMask 1 box1169 ||| mask187
private theorem eq189 : fullUnion 1 pos189 = mask189 := congrArg (fun a => fullMask 1 box1169 ||| a) eq187
private noncomputable def box1170 : List (Fin 30) := [4,7,9,12,20,23,27]
private noncomputable def box1171 : List (Fin 30) := [3,6,9,12,21,22,29]
private noncomputable def box1172 : List (Fin 30) := [5,6,10,12,17,21,29]
private noncomputable def box1173 : List (Fin 30) := [5,7,10,14,16,21,27]
private noncomputable def box1174 : List (Fin 30) := [5,7,10,12,18,22,27]
private noncomputable def box1175 : List (Fin 30) := [5,7,10,12,15,25,27]
private noncomputable def box1176 : List (Fin 30) := [4,7,10,14,17,23,26]
private noncomputable def box1177 : List (Fin 30) := [1,5,10,17,22,26,27]
private noncomputable def box1178 : List (Fin 30) := [4,5,9,11,17,26,29]
private noncomputable def box1179 : List (Fin 30) := [1,4,7,17,22,27,29]
private noncomputable def box1180 : List (Fin 30) := [3,5,6,14,22,26,29]
private noncomputable def box1181 : List (Fin 30) := [3,5,9,14,20,23,28]
private noncomputable def box1182 : List (Fin 30) := [2,5,9,17,21,24,27]
private noncomputable def box1183 : List (Fin 30) := [3,5,9,16,21,23,27]
private noncomputable def box1184 : List (Fin 30) := [3,6,10,14,19,23,27]
private noncomputable def box1185 : List (Fin 30) := [3,6,12,15,17,22,27]
private noncomputable def box1186 : List (Fin 30) := [4,6,10,14,17,21,28]
private noncomputable def box1187 : List (Fin 30) := [3,5,8,14,17,25,29]
private noncomputable def box1188 : List (Fin 30) := [4,6,10,13,21,22,27]
private noncomputable def box1189 : List (Fin 30) := [3,5,8,13,17,26,29]
private noncomputable def leaf190 : SignCertificate.Tree 30 := .leaf [(990,box657),(390,box1170),(930,box1169),(390,box1171),(90,box1172),(30,box1173),(120,box1174),(30,box1175),(450,box1176),(90,box1177),(120,box1178),(30,box1179),(60,box10),(360,box1180),(30,box1181),(60,box1182),(60,box1183),(120,box1184),(30,box1185),(30,box1186),(30,box1187),(30,box1188),(30,box1189)] [] 1050
private theorem checked190 : leaf190.checkCount tally 6 475020 mask187 pos187 neg189 := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 29 6 pos187 neg189 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf190 thresholdOK eq187 checked190
private noncomputable def box1190 : List (Fin 30) := [1,4,8,12,20,26,29]
private noncomputable def pos191 := box1190 :: pos189
private noncomputable def neg191 := box1190 :: neg112
private noncomputable def mask191 : Nat := unionDigits% 30 1 1 mask157 [0,9,12,16,17,22,25] [1,3,6,9,14,27,29] [1,7,9,14,16,18,27] [2,4,9,13,18,23,26] [1,4,6,12,21,23,29] [1,3,8,12,20,24,29] [1,8,11,16,18,20,24] [1,4,8,12,20,26,29]
private theorem cached191 : fullMask 1 box1190 ||| mask189 = mask191 := by decide +kernel
private theorem eq191 : fullUnion 1 pos191 = mask191 := (congrArg (fun a => fullMask 1 box1190 ||| a) eq189).trans cached191
private noncomputable def box1191 : List (Fin 30) := [4,7,10,14,18,23,25]
private noncomputable def box1192 : List (Fin 30) := [4,7,11,17,18,22,24]
private noncomputable def box1193 : List (Fin 30) := [3,5,10,16,21,23,26]
private noncomputable def box1194 : List (Fin 30) := [2,6,10,17,19,22,27]
private noncomputable def box1195 : List (Fin 30) := [3,6,9,13,21,23,27]
private noncomputable def box1196 : List (Fin 30) := [3,7,10,17,21,23,24]
private noncomputable def box1197 : List (Fin 30) := [3,6,9,13,17,22,29]
private noncomputable def box1198 : List (Fin 30) := [5,7,9,14,17,22,26]
private noncomputable def box1199 : List (Fin 30) := [2,6,11,13,16,23,29]
private noncomputable def box1200 : List (Fin 30) := [3,6,11,16,19,23,25]
private noncomputable def box1201 : List (Fin 30) := [5,7,11,14,19,21,24]
private noncomputable def box1202 : List (Fin 30) := [5,9,11,14,18,22,23]
private noncomputable def box1203 : List (Fin 30) := [2,5,9,15,20,23,28]
private noncomputable def box1204 : List (Fin 30) := [2,7,11,14,21,23,26]
private noncomputable def box1205 : List (Fin 30) := [2,6,10,13,21,24,27]
private noncomputable def box1206 : List (Fin 30) := [2,6,9,14,18,24,28]
private noncomputable def box1207 : List (Fin 30) := [3,7,11,14,21,22,25]
private noncomputable def box1208 : List (Fin 30) := [2,7,11,13,18,24,27]
private noncomputable def box1209 : List (Fin 30) := [5,7,10,14,18,21,25]
private noncomputable def box1210 : List (Fin 30) := [3,6,9,15,18,23,27]
private noncomputable def box1211 : List (Fin 30) := [2,5,11,17,20,22,27]
private noncomputable def leaf192 : SignCertificate.Tree 30 := .leaf [(2160,box657),(510,box1191),(570,box1192),(240,box1193),(60,box1194),(360,box1195),(210,box1196),(1620,box10),(660,box1197),(2700,box1190),(540,box1198),(420,box1199),(420,box1200),(840,box1201),(840,box1078),(540,box1202),(1080,box11),(180,box1203),(300,box1204),(60,box1205),(360,box1206),(450,box1207),(120,box1208),(240,box1209),(600,box1210),(120,box1211)] [] 3780
private theorem checked192 : leaf192.checkCount tally 6 475020 mask189 pos189 neg191 := by decide +kernel
private theorem ok192 : SignCertificate.Excludes 29 6 pos189 neg191 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf192 thresholdOK eq189 checked192
private noncomputable def box1212 : List (Fin 30) := [1,9,12,13,21,24,26]
private noncomputable def box1213 : List (Fin 30) := [1,8,11,12,18,23,29]
private noncomputable def box1214 : List (Fin 30) := [2,5,6,17,21,24,28]
private noncomputable def box1215 : List (Fin 30) := [2,5,6,16,20,26,28]
private noncomputable def box1216 : List (Fin 30) := [2,5,6,15,19,25,29]
private noncomputable def box1217 : List (Fin 30) := [1,6,7,15,21,25,29]
private noncomputable def box1218 : List (Fin 30) := [3,4,11,15,16,23,28]
private noncomputable def box1219 : List (Fin 30) := [2,4,11,16,20,23,27]
private noncomputable def box1220 : List (Fin 30) := [2,4,11,15,21,23,27]
private noncomputable def box1221 : List (Fin 30) := [2,4,10,18,22,23,26]
private noncomputable def box1222 : List (Fin 30) := [3,6,7,13,19,22,29]
private noncomputable def box1223 : List (Fin 30) := [3,7,9,14,19,21,26]
private noncomputable def box1224 : List (Fin 30) := [3,7,10,13,18,20,27]
private noncomputable def box1225 : List (Fin 30) := [5,7,12,13,14,21,26]
private noncomputable def box1226 : List (Fin 30) := [5,7,9,12,13,21,29]
private noncomputable def box1227 : List (Fin 30) := [1,5,10,14,20,25,28]
private noncomputable def box1228 : List (Fin 30) := [1,4,9,18,22,25,27]
private noncomputable def box1229 : List (Fin 30) := [1,6,11,13,18,25,28]
private noncomputable def box1230 : List (Fin 30) := [1,5,11,13,21,25,28]
private noncomputable def box1231 : List (Fin 30) := [1,6,11,14,17,23,29]
private noncomputable def box1232 : List (Fin 30) := [4,6,9,17,20,22,24]
private noncomputable def leaf193 : SignCertificate.Tree 30 := .leaf [(390,box1212),(5640,box1213),(330,box1214),(30,box1215),(4830,box1216),(180,box1217),(7860,box10),(3210,box1218),(90,box1219),(2220,box1220),(2940,box1221),(1230,box1222),(7590,box1223),(2460,box1224),(3540,box1225),(480,box1226),(1230,box1227),(1860,box1228),(1590,box1229),(750,box1230),(3300,box11),(4050,box657),(2130,box1231),(4170,box1232)] [] 14490
private theorem checked193 : leaf193.checkCount tally 6 475020 mask191 pos191 neg112 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 29 6 pos191 neg112 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf193 thresholdOK eq191 checked193
private theorem ok191 : SignCertificate.Excludes 29 6 pos189 neg112 := SignCertificate.splitExcludes box1190 (by decide) ok193 ok192
private theorem ok189 : SignCertificate.Excludes 29 6 pos187 neg112 := SignCertificate.splitExcludes box1169 (by decide) ok191 ok190
private theorem ok187 : SignCertificate.Excludes 29 6 pos185 neg112 := SignCertificate.splitExcludes box1158 (by decide) ok189 ok188
private theorem ok185 : SignCertificate.Excludes 29 6 pos183 neg112 := SignCertificate.splitExcludes box1147 (by decide) ok187 ok186
private theorem ok183 : SignCertificate.Excludes 29 6 pos181 neg112 := SignCertificate.splitExcludes box1132 (by decide) ok185 ok184
private theorem ok181 : SignCertificate.Excludes 29 6 pos179 neg112 := SignCertificate.splitExcludes box1118 (by decide) ok183 ok182
private theorem ok179 : SignCertificate.Excludes 29 6 pos159 neg112 := SignCertificate.splitExcludes box1101 (by decide) ok181 ok180
private theorem ok159 : SignCertificate.Excludes 29 6 pos157 neg112 := SignCertificate.splitExcludes box924 (by decide) ok179 ok160
private theorem ok157 : SignCertificate.Excludes 29 6 pos155 neg112 := SignCertificate.splitExcludes box917 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 29 6 pos153 neg112 := SignCertificate.splitExcludes box911 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 29 6 pos151 neg112 := SignCertificate.splitExcludes box897 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 29 6 pos149 neg112 := SignCertificate.splitExcludes box890 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 29 6 pos147 neg112 := SignCertificate.splitExcludes box879 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 29 6 pos121 neg112 := SignCertificate.splitExcludes box874 (by decide) ok149 ok148
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg112 := SignCertificate.splitExcludes box694 (by decide) ok147 ok122
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg112 := SignCertificate.splitExcludes box686 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg112 := SignCertificate.splitExcludes box681 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg112 := SignCertificate.splitExcludes box675 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos110 neg112 := SignCertificate.splitExcludes box658 (by decide) ok115 ok114
private theorem ok112 : SignCertificate.Excludes 29 6 pos110 seedNeg := SignCertificate.splitExcludes box657 (by decide) region7 ok113
private theorem ok110 : SignCertificate.Excludes 29 6 pos108 seedNeg := SignCertificate.splitExcludes box650 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 29 6 pos106 seedNeg := SignCertificate.splitExcludes box642 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 seedNeg := SignCertificate.splitExcludes box636 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box629 (by decide) ok106 ok105
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box12 (by decide) ok104 ok1

theorem region8 : SignCertificate.Excludes 29 6 [[1,4,7,14,18,22,26],[2,6,8,11,15,22,25],[0,3,6,13,19,23,29],[1,6,8,11,17,23,25],[2,4,8,11,15,23,25],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,8,10,16,17,24,27],[0,5,12,16,19,21,28]] := ok0

end MMSConjecture.N30K7
