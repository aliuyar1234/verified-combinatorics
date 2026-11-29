import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [3,4,7,12,18,21,25]
private noncomputable def box1 : List (Fin 30) := [1,5,10,13,17,19,24]
private noncomputable def box2 : List (Fin 30) := [3,5,7,11,18,19,21]
private noncomputable def box3 : List (Fin 30) := [1,4,7,14,18,22,26]
private noncomputable def box4 : List (Fin 30) := [2,6,8,11,15,22,25]
private noncomputable def box5 : List (Fin 30) := [0,3,6,13,19,23,29]
private noncomputable def box6 : List (Fin 30) := [1,6,8,11,17,23,25]
private noncomputable def box7 : List (Fin 30) := [2,4,8,11,15,23,25]
private noncomputable def box8 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box9 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box10 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box11 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box12 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12]
private noncomputable def box13 : List (Fin 30) := [0,5,8,13,21,25,28]
private noncomputable def box14 : List (Fin 30) := [0,6,13,14,20,22,27]
private noncomputable def box15 : List (Fin 30) := [0,8,10,16,17,24,27]
private noncomputable def box16 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def seedNeg : List (List (Fin 30)) := [box13,box14,box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26] [2,4,8,11,15,23,25] [1,6,8,11,17,23,25] [0,3,6,13,19,23,29] [2,6,8,11,15,22,25] [1,4,7,14,18,22,26] [3,5,7,11,18,19,21] [1,5,10,13,17,19,24] [3,4,7,12,18,21,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box17 : List (Fin 30) := [2,4,6,7,17,19,29]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 30) := [3,9,11,18,22,23,26]
private noncomputable def box19 : List (Fin 30) := [3,10,14,15,20,23,26]
private noncomputable def box20 : List (Fin 30) := [3,9,12,15,21,24,26]
private noncomputable def box21 : List (Fin 30) := [9,11,12,15,18,23,25]
private noncomputable def leaf1 : SignCertificate.Tree 30 := .leaf [(210,box17),(150,box13),(90,box14),(120,box15),(30,box18),(90,box19),(90,box20),(60,box16),(60,box21)] [] 210
private theorem checked1 : leaf1.checkCount tally 6 475020 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box22 : List (Fin 30) := [1,3,8,10,17,24,28]
private noncomputable def pos2 := box22 :: pos0
private noncomputable def neg2 := box22 :: seedNeg
private noncomputable def mask2 := fullMask 1 box22 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box22 ||| a) eq0
private noncomputable def box23 : List (Fin 30) := [4,9,11,16,21,22,26]
private noncomputable def box24 : List (Fin 30) := [5,7,13,15,19,23,26]
private noncomputable def box25 : List (Fin 30) := [4,7,14,19,21,23,25]
private noncomputable def box26 : List (Fin 30) := [7,11,12,16,18,22,25]
private noncomputable def box27 : List (Fin 30) := [6,9,12,16,18,21,26]
private noncomputable def box28 : List (Fin 30) := [5,9,12,16,19,21,26]
private noncomputable def box29 : List (Fin 30) := [5,7,12,16,21,22,26]
private noncomputable def leaf3 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box23),(360,box22),(90,box24),(30,box25),(60,box16),(30,box26),(30,box27),(30,box28),(30,box29)] [] 210
private theorem checked3 : leaf3.checkCount tally 6 475020 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 29 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box30 : List (Fin 30) := [2,4,7,10,11,23,29]
private noncomputable def pos4 := box30 :: pos2
private noncomputable def neg4 := box30 :: seedNeg
private noncomputable def mask4 := fullMask 1 box30 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box30 ||| a) eq2
private noncomputable def box31 : List (Fin 30) := [3,8,13,17,18,25,26]
private noncomputable def box32 : List (Fin 30) := [3,8,15,18,19,22,26]
private noncomputable def box33 : List (Fin 30) := [3,7,14,17,19,24,26]
private noncomputable def box34 : List (Fin 30) := [3,8,12,16,19,24,26]
private noncomputable def box35 : List (Fin 30) := [5,8,14,17,18,23,25]
private noncomputable def leaf5 : SignCertificate.Tree 30 := .leaf [(90,box13),(210,box30),(120,box16),(60,box15),(150,box14),(60,box31),(60,box32),(60,box33),(30,box34),(60,box35)] [] 210
private theorem checked5 : leaf5.checkCount tally 6 475020 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 29 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box36 : List (Fin 30) := [3,7,9,12,17,18,23]
private noncomputable def pos6 := box36 :: pos4
private noncomputable def neg6 := box36 :: seedNeg
private noncomputable def mask6 := fullMask 1 box36 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box36 ||| a) eq4
private noncomputable def box37 : List (Fin 30) := [2,6,10,15,19,25,29]
private noncomputable def box38 : List (Fin 30) := [2,4,10,16,23,26,29]
private noncomputable def box39 : List (Fin 30) := [2,9,11,17,20,21,29]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(210,box13),(270,box36),(30,box37),(180,box14),(150,box38),(30,box15),(30,box39)] [] 210
private theorem checked7 : leaf7.checkCount tally 6 475020 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box40 : List (Fin 30) := [0,8,14,15,17,20,26]
private noncomputable def pos8 := box40 :: pos6
private noncomputable def neg8 := box40 :: seedNeg
private noncomputable def mask8 := fullMask 1 box40 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box40 ||| a) eq6
private noncomputable def box41 : List (Fin 30) := [2,6,11,14,16,19,23]
private noncomputable def pos9 := box41 :: pos6
private noncomputable def neg9 := box41 :: neg8
private noncomputable def mask9 := fullMask 1 box41 ||| mask6
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box41 ||| a) eq6
private noncomputable def box42 : List (Fin 30) := [1,7,10,14,22,26,29]
private noncomputable def box43 : List (Fin 30) := [3,4,9,15,21,27,29]
private noncomputable def box44 : List (Fin 30) := [3,4,10,18,22,26,28]
private noncomputable def box45 : List (Fin 30) := [1,4,11,19,22,27,29]
private noncomputable def box46 : List (Fin 30) := [4,7,9,12,21,25,28]
private noncomputable def box47 : List (Fin 30) := [3,4,9,19,21,25,29]
private noncomputable def box48 : List (Fin 30) := [4,7,10,12,25,26,27]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(60,box42),(450,box13),(690,box41),(60,box43),(90,box44),(240,box15),(90,box45),(30,box46),(60,box47),(30,box48)] [] 420
private theorem checked10 : leaf10.checkCount tally 6 475020 mask6 pos6 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos6 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq6 checked10
private noncomputable def box49 : List (Fin 30) := [2,7,9,10,17,18,26]
private noncomputable def pos11 := box49 :: pos9
private noncomputable def neg11 := box49 :: neg8
private noncomputable def mask11 := fullMask 1 box49 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box49 ||| a) eq9
private noncomputable def box50 : List (Fin 30) := [3,4,11,16,22,24,29]
private noncomputable def box51 : List (Fin 30) := [5,6,12,16,19,22,27]
private noncomputable def box52 : List (Fin 30) := [3,11,12,17,20,24,25]
private noncomputable def box53 : List (Fin 30) := [4,8,13,15,20,24,25]
private noncomputable def box54 : List (Fin 30) := [4,9,12,15,20,24,25]
private noncomputable def leaf12 : SignCertificate.Tree 30 := .leaf [(960,box13),(1830,box49),(1080,box50),(60,box15),(30,box51),(480,box16),(1440,box14),(30,box52),(180,box53),(210,box54)] [] 1470
private theorem checked12 : leaf12.checkCount tally 6 475020 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box55 : List (Fin 30) := [1,4,10,12,17,21,27]
private noncomputable def pos13 := box55 :: pos11
private noncomputable def neg13 := box55 :: neg8
private noncomputable def mask13 := fullMask 1 box55 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box55 ||| a) eq11
private noncomputable def box56 : List (Fin 30) := [3,6,9,16,19,23,29]
private noncomputable def box57 : List (Fin 30) := [3,7,9,14,19,23,29]
private noncomputable def box58 : List (Fin 30) := [2,6,9,16,20,24,29]
private noncomputable def box59 : List (Fin 30) := [3,7,14,18,22,24,25]
private noncomputable def box60 : List (Fin 30) := [6,7,10,15,19,25,26]
private noncomputable def box61 : List (Fin 30) := [3,7,11,16,23,24,26]
private noncomputable def box62 : List (Fin 30) := [6,7,12,15,21,24,25]
private noncomputable def box63 : List (Fin 30) := [3,6,9,14,18,25,29]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(90,box13),(330,box55),(120,box40),(30,box56),(60,box57),(90,box58),(30,box59),(30,box60),(60,box61),(30,box62),(30,box63)] [] 210
private theorem checked14 : leaf14.checkCount tally 6 475020 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box64 : List (Fin 30) := [4,7,9,11,15,19,23]
private noncomputable def pos15 := box64 :: pos13
private noncomputable def neg15 := box64 :: neg8
private noncomputable def mask15 : Nat := unionDigits% 30 1 1 seedMask [2,4,6,7,17,19,29] [1,3,8,10,17,24,28] [2,4,7,10,11,23,29] [3,7,9,12,17,18,23] [2,6,11,14,16,19,23] [2,7,9,10,17,18,26] [1,4,10,12,17,21,27] [4,7,9,11,15,19,23]
private theorem cached15 : fullMask 1 box64 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box64 ||| a) eq13).trans cached15
private noncomputable def box65 : List (Fin 30) := [2,3,12,18,22,26,29]
private noncomputable def box66 : List (Fin 30) := [3,5,11,14,18,25,29]
private noncomputable def box67 : List (Fin 30) := [3,6,10,16,17,24,29]
private noncomputable def box68 : List (Fin 30) := [2,6,12,17,18,25,28]
private noncomputable def box69 : List (Fin 30) := [3,6,9,17,21,25,27]
private noncomputable def box70 : List (Fin 30) := [2,6,10,14,21,24,29]
private noncomputable def box71 : List (Fin 30) := [3,5,12,17,21,24,27]
private noncomputable def leaf16 : SignCertificate.Tree 30 := .leaf [(300,box40),(1320,box64),(840,box14),(1080,box13),(960,box65),(30,box66),(210,box67),(120,box68),(30,box69),(360,box15),(60,box70),(30,box71),(60,box16)] [] 1260
private theorem checked16 : leaf16.checkCount tally 6 475020 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 29 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box72 : List (Fin 30) := [2,3,7,10,19,23,29]
private noncomputable def pos17 := box72 :: pos15
private noncomputable def neg17 := box72 :: neg8
private noncomputable def mask17 := fullMask 1 box72 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box72 ||| a) eq15
private noncomputable def box73 : List (Fin 30) := [5,10,12,16,18,22,25]
private noncomputable def box74 : List (Fin 30) := [4,6,12,15,18,22,28]
private noncomputable def box75 : List (Fin 30) := [4,6,12,14,18,23,28]
private noncomputable def box76 : List (Fin 30) := [4,10,12,13,17,24,27]
private noncomputable def box77 : List (Fin 30) := [5,6,12,15,18,23,27]
private noncomputable def box78 : List (Fin 30) := [4,6,12,16,20,24,26]
private noncomputable def box79 : List (Fin 30) := [4,6,11,16,22,24,26]
private noncomputable def box80 : List (Fin 30) := [4,6,11,17,21,24,26]
private noncomputable def box81 : List (Fin 30) := [4,6,12,15,21,22,27]
private noncomputable def box82 : List (Fin 30) := [4,9,12,16,20,22,25]
private noncomputable def box83 : List (Fin 30) := [4,8,12,17,18,22,26]
private noncomputable def box84 : List (Fin 30) := [4,9,11,16,18,21,27]
private noncomputable def leaf18 : SignCertificate.Tree 30 := .leaf [(90,box14),(420,box72),(300,box13),(270,box40),(90,box73),(60,box74),(60,box75),(30,box76),(180,box15),(30,box77),(30,box78),(60,box79),(30,box80),(60,box81),(30,box82),(30,box83),(30,box84)] [] 420
private theorem checked18 : leaf18.checkCount tally 6 475020 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 29 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box85 : List (Fin 30) := [0,4,7,15,18,26,28]
private noncomputable def pos19 := box85 :: pos17
private noncomputable def neg19 := box85 :: neg8
private noncomputable def mask19 := fullMask 1 box85 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box85 ||| a) eq17
private noncomputable def box86 : List (Fin 30) := [2,5,9,11,13,20,29]
private noncomputable def pos20 := box86 :: pos17
private noncomputable def neg20 := box86 :: neg19
private noncomputable def mask20 := fullMask 1 box86 ||| mask17
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box86 ||| a) eq17
private noncomputable def box87 : List (Fin 30) := [4,6,13,18,21,24,25]
private noncomputable def box88 : List (Fin 30) := [3,7,15,17,21,23,25]
private noncomputable def box89 : List (Fin 30) := [6,7,16,19,21,22,24]
private noncomputable def box90 : List (Fin 30) := [3,6,12,18,22,23,26]
private noncomputable def box91 : List (Fin 30) := [4,8,12,16,19,23,25]
private noncomputable def box92 : List (Fin 30) := [3,10,14,17,19,22,25]
private noncomputable def box93 : List (Fin 30) := [3,9,12,17,20,23,25]
private noncomputable def box94 : List (Fin 30) := [3,8,12,17,20,24,25]
private noncomputable def box95 : List (Fin 30) := [6,9,10,14,22,24,25]
private noncomputable def box96 : List (Fin 30) := [4,8,10,17,22,24,25]
private noncomputable def box97 : List (Fin 30) := [3,9,15,19,22,23,24]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(1260,box85),(120,box87),(390,box88),(30,box89),(660,box14),(1680,box86),(1020,box15),(420,box90),(210,box91),(210,box92),(420,box16),(270,box93),(360,box94),(30,box95),(90,box96),(30,box97)] [] 1680
private theorem checked21 : leaf21.checkCount tally 6 475020 mask17 pos17 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos17 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq17 checked21
private noncomputable def box98 : List (Fin 30) := [1,2,6,10,15,26,29]
private noncomputable def pos22 := box98 :: pos20
private noncomputable def neg22 := box98 :: neg19
private noncomputable def mask22 := fullMask 1 box98 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box98 ||| a) eq20
private noncomputable def box99 : List (Fin 30) := [2,7,12,18,19,23,27]
private noncomputable def box100 : List (Fin 30) := [5,9,11,17,18,22,25]
private noncomputable def box101 : List (Fin 30) := [5,8,13,14,20,22,25]
private noncomputable def box102 : List (Fin 30) := [5,8,9,13,21,23,27]
private noncomputable def box103 : List (Fin 30) := [3,7,11,16,19,21,28]
private noncomputable def box104 : List (Fin 30) := [3,8,9,14,20,23,28]
private noncomputable def box105 : List (Fin 30) := [3,7,11,14,19,24,27]
private noncomputable def box106 : List (Fin 30) := [4,8,11,14,18,22,27]
private noncomputable def box107 : List (Fin 30) := [4,9,11,13,19,22,27]
private noncomputable def box108 : List (Fin 30) := [4,7,9,14,20,24,27]
private noncomputable def box109 : List (Fin 30) := [3,7,11,13,18,24,28]
private noncomputable def box110 : List (Fin 30) := [3,7,12,18,22,23,25]
private noncomputable def box111 : List (Fin 30) := [4,9,12,17,20,23,24]
private noncomputable def box112 : List (Fin 30) := [3,7,9,17,21,23,27]
private noncomputable def box113 : List (Fin 30) := [4,9,11,16,19,23,25]
private noncomputable def box114 : List (Fin 30) := [3,8,13,17,21,22,25]
private noncomputable def box115 : List (Fin 30) := [5,9,13,16,19,22,24]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(30,box99),(1890,box98),(240,box100),(540,box40),(210,box101),(30,box102),(360,box13),(150,box103),(990,box16),(30,box104),(360,box105),(480,box106),(60,box107),(270,box108),(360,box109),(600,box110),(840,box111),(120,box112),(240,box113),(240,box114),(60,box115)] [] 1890
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box116 : List (Fin 30) := [2,9,10,13,17,22,24]
private noncomputable def pos24 := box116 :: pos22
private noncomputable def neg24 := box116 :: neg19
private noncomputable def mask24 := fullMask 1 box116 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box116 ||| a) eq22
private noncomputable def box117 : List (Fin 30) := [3,7,12,14,19,23,27]
private noncomputable def box118 : List (Fin 30) := [3,6,11,14,20,25,27]
private noncomputable def box119 : List (Fin 30) := [3,6,11,16,20,23,27]
private noncomputable def box120 : List (Fin 30) := [4,6,12,14,19,23,27]
private noncomputable def box121 : List (Fin 30) := [5,8,11,12,19,23,27]
private noncomputable def box122 : List (Fin 30) := [4,8,12,19,20,21,25]
private noncomputable def box123 : List (Fin 30) := [3,7,12,18,20,24,25]
private noncomputable def box124 : List (Fin 30) := [3,6,8,14,19,25,29]
private noncomputable def box125 : List (Fin 30) := [3,6,8,12,23,25,29]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(750,box85),(390,box13),(900,box116),(420,box16),(60,box117),(150,box118),(420,box119),(30,box120),(150,box121),(60,box122),(30,box123),(120,box40),(30,box124),(90,box125)] [] 840
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box126 : List (Fin 30) := [1,4,6,11,22,25,27]
private noncomputable def pos26 := box126 :: pos24
private noncomputable def neg26 := box126 :: neg19
private noncomputable def mask26 := fullMask 1 box126 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box126 ||| a) eq24
private noncomputable def box127 : List (Fin 30) := [3,7,10,13,18,23,29]
private noncomputable def box128 : List (Fin 30) := [2,6,9,13,22,24,29]
private noncomputable def box129 : List (Fin 30) := [3,7,9,13,18,24,29]
private noncomputable def box130 : List (Fin 30) := [8,9,10,17,21,23,24]
private noncomputable def box131 : List (Fin 30) := [2,8,10,18,22,24,26]
private noncomputable def box132 : List (Fin 30) := [5,9,12,16,19,22,24]
private noncomputable def box133 : List (Fin 30) := [2,9,10,15,19,23,28]
private noncomputable def box134 : List (Fin 30) := [2,7,10,14,18,24,29]
private noncomputable def box135 : List (Fin 30) := [3,8,9,12,21,24,28]
private noncomputable def box136 : List (Fin 30) := [3,9,10,12,19,24,28]
private noncomputable def box137 : List (Fin 30) := [5,9,13,16,20,21,24]
private noncomputable def box138 : List (Fin 30) := [2,5,10,16,21,24,28]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(300,box16),(390,box40),(420,box126),(240,box127),(30,box128),(120,box129),(30,box130),(30,box131),(60,box132),(30,box133),(30,box134),(30,box135),(30,box136),(30,box137),(30,box138)] [] 420
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box139 : List (Fin 30) := [3,9,11,14,16,20,23]
private noncomputable def pos28 := box139 :: pos26
private noncomputable def neg28 := box139 :: neg19
private noncomputable def mask28 := fullMask 1 box139 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box139 ||| a) eq26
private noncomputable def box140 : List (Fin 30) := [2,6,10,16,22,24,27]
private noncomputable def box141 : List (Fin 30) := [2,7,12,18,19,24,26]
private noncomputable def box142 : List (Fin 30) := [4,8,10,12,19,24,27]
private noncomputable def box143 : List (Fin 30) := [2,6,9,12,22,25,29]
private noncomputable def box144 : List (Fin 30) := [4,6,9,13,19,22,29]
private noncomputable def box145 : List (Fin 30) := [2,6,12,15,19,25,27]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(90,box140),(60,box16),(210,box139),(150,box13),(150,box85),(60,box141),(30,box14),(30,box142),(30,box15),(30,box143),(30,box144),(30,box145)] [] 210
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box146 : List (Fin 30) := [2,6,11,14,18,20,25]
private noncomputable def pos30 := box146 :: pos28
private noncomputable def neg30 := box146 :: neg19
private noncomputable def mask30 := fullMask 1 box146 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box146 ||| a) eq28
private noncomputable def box147 : List (Fin 30) := [1,9,12,13,20,23,29]
private noncomputable def box148 : List (Fin 30) := [3,7,9,15,19,23,27]
private noncomputable def box149 : List (Fin 30) := [4,8,9,13,19,23,27]
private noncomputable def box150 : List (Fin 30) := [3,10,12,13,20,23,26]
private noncomputable def box151 : List (Fin 30) := [4,10,13,15,19,23,24]
private noncomputable def box152 : List (Fin 30) := [3,4,10,15,21,23,29]
private noncomputable def box153 : List (Fin 30) := [4,7,9,12,17,23,29]
private noncomputable def box154 : List (Fin 30) := [3,7,9,17,21,23,26]
private noncomputable def box155 : List (Fin 30) := [3,8,9,13,17,23,29]
private noncomputable def box156 : List (Fin 30) := [3,7,9,12,19,23,29]
private noncomputable def box157 : List (Fin 30) := [1,5,9,16,23,24,29]
private noncomputable def box158 : List (Fin 30) := [3,7,9,13,22,24,27]
private noncomputable def box159 : List (Fin 30) := [3,5,12,15,22,24,26]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(4470,box15),(990,box147),(7980,box146),(4080,box16),(2700,box85),(3120,box13),(360,box148),(540,box149),(390,box150),(120,box151),(3000,box152),(1620,box153),(510,box154),(210,box155),(180,box156),(60,box157),(2610,box158),(720,box159),(540,box40)] [] 7980
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box160 : List (Fin 30) := [2,4,10,15,19,22,26]
private noncomputable def pos32 := box160 :: pos30
private noncomputable def neg32 := box160 :: neg19
private noncomputable def mask32 : Nat := unionDigits% 30 1 1 mask15 [2,3,7,10,19,23,29] [2,5,9,11,13,20,29] [1,2,6,10,15,26,29] [2,9,10,13,17,22,24] [1,4,6,11,22,25,27] [3,9,11,14,16,20,23] [2,6,11,14,18,20,25] [2,4,10,15,19,22,26]
private theorem cached32 : fullMask 1 box160 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box160 ||| a) eq30).trans cached32
private noncomputable def box161 : List (Fin 30) := [3,7,11,17,21,23,25]
private noncomputable def box162 : List (Fin 30) := [3,6,9,14,17,23,29]
private noncomputable def box163 : List (Fin 30) := [3,7,9,12,18,23,29]
private noncomputable def box164 : List (Fin 30) := [5,6,11,16,19,24,25]
private noncomputable def box165 : List (Fin 30) := [6,9,12,15,18,20,25]
private noncomputable def box166 : List (Fin 30) := [3,6,10,12,18,25,28]
private noncomputable def box167 : List (Fin 30) := [6,7,11,17,18,22,25]
private noncomputable def box168 : List (Fin 30) := [4,7,12,14,20,24,25]
private noncomputable def box169 : List (Fin 30) := [1,7,11,14,18,24,29]
private noncomputable def box170 : List (Fin 30) := [3,6,9,13,17,24,29]
private noncomputable def box171 : List (Fin 30) := [3,7,10,12,20,25,27]
private noncomputable def box172 : List (Fin 30) := [2,6,11,12,18,25,29]
private noncomputable def box173 : List (Fin 30) := [6,7,11,12,17,23,27]
private noncomputable def box174 : List (Fin 30) := [3,6,11,13,17,24,28]
private noncomputable def box175 : List (Fin 30) := [3,7,11,14,18,23,27]
private noncomputable def box176 : List (Fin 30) := [3,6,9,14,20,24,27]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(780,box16),(870,box15),(600,box14),(1350,box13),(90,box85),(360,box40),(180,box161),(2160,box160),(300,box162),(990,box163),(180,box164),(180,box165),(30,box166),(150,box167),(60,box168),(570,box169),(300,box170),(30,box171),(150,box172),(90,box173),(60,box174),(150,box175),(270,box176)] [] 2310
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box177 : List (Fin 30) := [1,5,9,12,21,24,27]
private noncomputable def pos34 := box177 :: pos32
private noncomputable def neg34 := box177 :: neg19
private noncomputable def mask34 := fullMask 1 box177 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box177 ||| a) eq32
private noncomputable def box178 : List (Fin 30) := [2,4,13,16,18,25,28]
private noncomputable def box179 : List (Fin 30) := [3,8,13,16,21,23,24]
private noncomputable def box180 : List (Fin 30) := [3,6,10,13,17,22,29]
private noncomputable def box181 : List (Fin 30) := [2,8,14,18,20,22,25]
private noncomputable def box182 : List (Fin 30) := [4,6,14,16,18,23,25]
private noncomputable def box183 : List (Fin 30) := [3,8,11,16,20,23,25]
private noncomputable def box184 : List (Fin 30) := [4,7,11,16,19,23,25]
private noncomputable def box185 : List (Fin 30) := [2,6,10,15,19,23,28]
private noncomputable def box186 : List (Fin 30) := [2,7,11,14,16,25,28]
private noncomputable def box187 : List (Fin 30) := [3,6,11,13,19,22,28]
private noncomputable def box188 : List (Fin 30) := [4,10,11,14,20,22,25]
private noncomputable def box189 : List (Fin 30) := [2,8,10,13,19,22,29]
private noncomputable def box190 : List (Fin 30) := [2,7,11,16,19,21,28]
private noncomputable def box191 : List (Fin 30) := [2,11,13,18,19,22,25]
private noncomputable def box192 : List (Fin 30) := [2,7,11,13,19,22,29]
private noncomputable def box193 : List (Fin 30) := [3,7,10,14,18,23,27]
private noncomputable def box194 : List (Fin 30) := [2,4,9,16,19,25,29]
private noncomputable def box195 : List (Fin 30) := [2,4,11,14,19,25,29]
private noncomputable def box196 : List (Fin 30) := [2,7,10,13,18,23,29]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(420,box178),(60,box179),(3360,box85),(4200,box40),(180,box16),(7380,box177),(4050,box180),(1110,box181),(480,box182),(2160,box183),(1590,box184),(1920,box185),(60,box186),(1110,box187),(90,box188),(30,box189),(510,box190),(30,box191),(570,box192),(180,box193),(180,box194),(1440,box195),(1290,box196)] [] 7560
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box197 : List (Fin 30) := [5,7,10,11,17,20,25]
private noncomputable def pos36 := box197 :: pos34
private noncomputable def neg36 := box197 :: neg19
private noncomputable def mask36 := fullMask 1 box197 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box197 ||| a) eq34
private noncomputable def box198 : List (Fin 30) := [1,3,12,16,22,24,29]
private noncomputable def box199 : List (Fin 30) := [3,6,9,13,17,24,28]
private noncomputable def box200 : List (Fin 30) := [2,6,10,12,19,24,29]
private noncomputable def box201 : List (Fin 30) := [2,8,12,18,19,23,25]
private noncomputable def box202 : List (Fin 30) := [2,9,10,12,19,22,29]
private noncomputable def box203 : List (Fin 30) := [2,6,12,16,18,23,27]
private noncomputable def box204 : List (Fin 30) := [2,4,9,14,21,24,29]
private noncomputable def box205 : List (Fin 30) := [3,8,9,13,18,24,27]
private noncomputable def box206 : List (Fin 30) := [3,8,9,16,19,23,26]
private noncomputable def box207 : List (Fin 30) := [2,3,9,15,22,25,29]
private noncomputable def box208 : List (Fin 30) := [3,9,11,15,19,23,25]
private noncomputable def box209 : List (Fin 30) := [1,9,13,16,19,23,26]
private noncomputable def box210 : List (Fin 30) := [3,8,11,12,19,23,27]
private noncomputable def box211 : List (Fin 30) := [1,3,13,15,23,24,29]
private noncomputable def box212 : List (Fin 30) := [1,3,11,17,22,24,29]
private noncomputable def box213 : List (Fin 30) := [2,8,10,13,19,23,28]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(330,box197),(90,box16),(270,box85),(30,box40),(240,box14),(90,box198),(30,box199),(30,box200),(30,box201),(30,box202),(120,box203),(150,box204),(30,box205),(90,box206),(30,box207),(30,box208),(30,box209),(30,box210),(60,box211),(30,box212),(30,box213)] [] 420
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box214 : List (Fin 30) := [1,10,13,18,20,22,24]
private noncomputable def box215 : List (Fin 30) := [2,3,9,14,23,24,29]
private noncomputable def box216 : List (Fin 30) := [2,5,12,15,19,23,27]
private noncomputable def box217 : List (Fin 30) := [2,5,10,15,21,24,27]
private noncomputable def box218 : List (Fin 30) := [2,4,10,19,22,23,27]
private noncomputable def box219 : List (Fin 30) := [4,10,11,16,19,22,23]
private noncomputable def box220 : List (Fin 30) := [2,7,12,14,17,23,27]
private noncomputable def box221 : List (Fin 30) := [1,7,11,14,16,23,29]
private noncomputable def box222 : List (Fin 30) := [1,7,10,13,18,23,29]
private noncomputable def box223 : List (Fin 30) := [2,6,12,18,21,22,25]
private noncomputable def box224 : List (Fin 30) := [4,6,9,12,19,23,27]
private noncomputable def box225 : List (Fin 30) := [1,6,12,16,20,22,27]
private noncomputable def box226 : List (Fin 30) := [4,6,12,16,19,22,24]
private noncomputable def box227 : List (Fin 30) := [3,5,10,12,16,25,28]
private noncomputable def box228 : List (Fin 30) := [3,5,10,11,18,25,28]
private noncomputable def box229 : List (Fin 30) := [1,3,12,15,18,25,29]
private noncomputable def box230 : List (Fin 30) := [3,5,9,11,16,25,29]
private noncomputable def box231 : List (Fin 30) := [2,6,9,11,19,24,29]
private noncomputable def box232 : List (Fin 30) := [1,7,11,16,21,24,26]
private noncomputable def box233 : List (Fin 30) := [3,7,9,11,19,21,29]
private noncomputable def box234 : List (Fin 30) := [3,4,10,13,18,23,29]
private noncomputable def box235 : List (Fin 30) := [3,9,11,13,17,21,27]
private noncomputable def box236 : List (Fin 30) := [3,7,10,13,17,23,27]
private noncomputable def leaf38 : SignCertificate.Tree 30 := .leaf [(2760,box214),(3330,box215),(14040,box40),(10530,box13),(90,box216),(2850,box217),(3120,box218),(1590,box219),(4710,box220),(390,box221),(2850,box222),(2670,box223),(1770,box224),(5670,box225),(6660,box226),(630,box227),(4050,box228),(270,box229),(4320,box230),(5700,box231),(1170,box232),(3540,box233),(7260,box85),(2070,box234),(1710,box235),(2550,box236)] [] 22470
private theorem checked38 : leaf38.checkCount tally 6 475020 mask36 pos36 neg19 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg19 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf38 thresholdOK eq36 checked38
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg19 := SignCertificate.splitExcludes box197 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg19 := SignCertificate.splitExcludes box177 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg19 := SignCertificate.splitExcludes box160 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg19 := SignCertificate.splitExcludes box146 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg19 := SignCertificate.splitExcludes box139 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg19 := SignCertificate.splitExcludes box126 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg19 := SignCertificate.splitExcludes box116 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg19 := SignCertificate.splitExcludes box98 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos17 neg19 := SignCertificate.splitExcludes box86 (by decide) ok22 ok21
private noncomputable def box237 : List (Fin 30) := [1,4,11,14,19,22,24]
private noncomputable def pos39 := box237 :: pos19
private noncomputable def neg39 := box237 :: neg8
private noncomputable def mask39 := fullMask 1 box237 ||| mask19
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box237 ||| a) eq19
private noncomputable def box238 : List (Fin 30) := [3,7,10,13,17,27,28]
private noncomputable def box239 : List (Fin 30) := [4,7,10,13,18,26,27]
private noncomputable def box240 : List (Fin 30) := [3,7,9,16,20,21,29]
private noncomputable def box241 : List (Fin 30) := [5,7,9,12,18,23,29]
private noncomputable def box242 : List (Fin 30) := [2,6,9,16,18,25,29]
private noncomputable def box243 : List (Fin 30) := [3,6,9,15,18,26,28]
private noncomputable def box244 : List (Fin 30) := [3,7,12,15,18,23,27]
private noncomputable def box245 : List (Fin 30) := [3,6,10,13,18,24,29]
private noncomputable def box246 : List (Fin 30) := [3,7,9,13,17,25,29]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(360,box237),(30,box238),(30,box239),(120,box15),(60,box240),(30,box241),(60,box16),(90,box13),(60,box242),(30,box243),(30,box244),(30,box245),(30,box246)] [(60,box8)] 210
private theorem checked40 : leaf40.checkCount tally 6 475020 mask19 pos19 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos19 neg39 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq19 checked40
private noncomputable def box247 : List (Fin 30) := [3,6,9,11,13,17,27]
private noncomputable def pos41 := box247 :: pos39
private noncomputable def neg41 := box247 :: neg8
private noncomputable def mask41 := fullMask 1 box247 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box247 ||| a) eq39
private noncomputable def box248 : List (Fin 30) := [2,7,12,18,22,23,26]
private noncomputable def box249 : List (Fin 30) := [1,6,11,16,21,24,29]
private noncomputable def box250 : List (Fin 30) := [4,7,12,16,20,23,25]
private noncomputable def box251 : List (Fin 30) := [2,4,10,18,22,24,29]
private noncomputable def box252 : List (Fin 30) := [3,7,10,15,23,24,26]
private noncomputable def box253 : List (Fin 30) := [2,7,10,19,23,25,26]
private noncomputable def leaf42 : SignCertificate.Tree 30 := .leaf [(30,box248),(30,box249),(180,box247),(30,box14),(120,box16),(120,box40),(120,box13),(60,box250),(150,box251),(30,box252),(30,box253)] [] 210
private theorem checked42 : leaf42.checkCount tally 6 475020 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 29 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box254 : List (Fin 30) := [1,6,10,14,16,19,26]
private noncomputable def pos43 := box254 :: pos41
private noncomputable def neg43 := box254 :: neg8
private noncomputable def mask43 := fullMask 1 box254 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box254 ||| a) eq41
private noncomputable def box255 : List (Fin 30) := [2,7,11,16,17,23,29]
private noncomputable def box256 : List (Fin 30) := [4,9,11,18,21,23,24]
private noncomputable def box257 : List (Fin 30) := [3,4,8,22,23,24,29]
private noncomputable def box258 : List (Fin 30) := [3,4,10,18,22,23,29]
private noncomputable def box259 : List (Fin 30) := [3,8,9,12,21,23,29]
private noncomputable def leaf44 : SignCertificate.Tree 30 := .leaf [(30,box255),(210,box13),(420,box254),(60,box256),(60,box257),(90,box258),(30,box259)] [] 210
private theorem checked44 : leaf44.checkCount tally 6 475020 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 29 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box260 : List (Fin 30) := [2,4,7,10,23,24,27]
private noncomputable def pos45 := box260 :: pos43
private noncomputable def neg45 := box260 :: neg8
private noncomputable def mask45 := fullMask 1 box260 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box260 ||| a) eq43
private noncomputable def box261 : List (Fin 30) := [3,9,11,13,18,22,28]
private noncomputable def box262 : List (Fin 30) := [3,6,11,16,17,22,29]
private noncomputable def box263 : List (Fin 30) := [6,10,12,13,19,22,25]
private noncomputable def box264 : List (Fin 30) := [3,5,9,12,22,25,29]
private noncomputable def box265 : List (Fin 30) := [3,6,10,13,17,25,29]
private noncomputable def box266 : List (Fin 30) := [3,6,9,16,19,22,29]
private noncomputable def box267 : List (Fin 30) := [6,8,11,16,18,22,25]
private noncomputable def leaf46 : SignCertificate.Tree 30 := .leaf [(150,box16),(210,box40),(210,box260),(60,box261),(30,box262),(30,box263),(30,box264),(60,box265),(60,box13),(30,box266),(30,box267)] [] 210
private theorem checked46 : leaf46.checkCount tally 6 475020 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 29 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box268 : List (Fin 30) := [2,4,6,16,19,22,26]
private noncomputable def pos47 := box268 :: pos45
private noncomputable def neg47 := box268 :: neg8
private noncomputable def mask47 := fullMask 1 box268 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box268 ||| a) eq45
private noncomputable def box269 : List (Fin 30) := [1,8,11,15,18,24,29]
private noncomputable def box270 : List (Fin 30) := [1,9,12,15,20,23,28]
private noncomputable def box271 : List (Fin 30) := [4,9,10,12,15,24,29]
private noncomputable def box272 : List (Fin 30) := [3,10,13,14,20,23,25]
private noncomputable def box273 : List (Fin 30) := [3,8,10,15,18,23,27]
private noncomputable def box274 : List (Fin 30) := [2,7,11,12,20,24,29]
private noncomputable def box275 : List (Fin 30) := [7,9,12,14,18,23,24]
private noncomputable def box276 : List (Fin 30) := [5,7,11,12,15,24,29]
private noncomputable def box277 : List (Fin 30) := [3,7,11,12,18,23,29]
private noncomputable def box278 : List (Fin 30) := [3,7,10,11,21,24,29]
private noncomputable def box279 : List (Fin 30) := [7,10,11,14,20,22,24]
private noncomputable def leaf48 : SignCertificate.Tree 30 := .leaf [(390,box268),(30,box269),(30,box270),(30,box271),(30,box16),(360,box13),(60,box272),(60,box273),(120,box15),(240,box40),(30,box14),(30,box274),(30,box275),(30,box276),(240,box277),(60,box278),(30,box279)] [] 420
private theorem checked48 : leaf48.checkCount tally 6 475020 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 29 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box280 : List (Fin 30) := [1,2,5,9,21,26,29]
private noncomputable def pos49 := box280 :: pos47
private noncomputable def neg49 := box280 :: neg8
private noncomputable def mask49 : Nat := unionDigits% 30 1 1 mask15 [2,3,7,10,19,23,29] [0,4,7,15,18,26,28] [1,4,11,14,19,22,24] [3,6,9,11,13,17,27] [1,6,10,14,16,19,26] [2,4,7,10,23,24,27] [2,4,6,16,19,22,26] [1,2,5,9,21,26,29]
private theorem cached49 : fullMask 1 box280 ||| mask47 = mask49 := by decide +kernel
private theorem eq49 : fullUnion 1 pos49 = mask49 := (congrArg (fun a => fullMask 1 box280 ||| a) eq47).trans cached49
private noncomputable def box281 : List (Fin 30) := [3,7,10,15,18,22,28]
private noncomputable def box282 : List (Fin 30) := [4,10,11,17,19,23,24]
private noncomputable def box283 : List (Fin 30) := [4,9,12,14,18,23,25]
private noncomputable def box284 : List (Fin 30) := [4,10,12,13,19,24,25]
private noncomputable def box285 : List (Fin 30) := [4,10,12,14,18,22,25]
private noncomputable def box286 : List (Fin 30) := [6,8,13,16,17,23,24]
private noncomputable def box287 : List (Fin 30) := [5,8,12,17,19,20,25]
private noncomputable def box288 : List (Fin 30) := [4,6,11,17,18,22,27]
private noncomputable def box289 : List (Fin 30) := [3,7,11,13,18,23,28]
private noncomputable def box290 : List (Fin 30) := [4,6,10,13,19,23,28]
private noncomputable def box291 : List (Fin 30) := [4,6,11,13,17,24,28]
private noncomputable def box292 : List (Fin 30) := [3,7,10,14,19,24,27]
private noncomputable def box293 : List (Fin 30) := [3,6,11,16,19,23,27]
private noncomputable def box294 : List (Fin 30) := [4,9,12,15,19,23,24]
private noncomputable def box295 : List (Fin 30) := [4,7,11,15,20,24,25]
private noncomputable def box296 : List (Fin 30) := [3,8,12,16,19,23,25]
private noncomputable def leaf50 : SignCertificate.Tree 30 := .leaf [(390,box281),(1470,box280),(420,box16),(120,box15),(180,box14),(750,box40),(60,box282),(30,box283),(300,box284),(420,box285),(330,box286),(90,box287),(60,box288),(540,box289),(30,box290),(90,box291),(90,box292),(270,box293),(30,box294),(450,box295),(180,box296)] [] 1470
private theorem checked50 : leaf50.checkCount tally 6 475020 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 29 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box297 : List (Fin 30) := [4,7,9,10,15,18,26]
private noncomputable def pos51 := box297 :: pos49
private noncomputable def neg51 := box297 :: neg8
private noncomputable def mask51 := fullMask 1 box297 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box297 ||| a) eq49
private noncomputable def box298 : List (Fin 30) := [2,6,12,15,17,23,29]
private noncomputable def box299 : List (Fin 30) := [3,5,11,15,17,23,29]
private noncomputable def box300 : List (Fin 30) := [3,4,9,19,22,23,29]
private noncomputable def box301 : List (Fin 30) := [2,4,8,18,23,25,29]
private noncomputable def box302 : List (Fin 30) := [3,6,9,14,21,23,28]
private noncomputable def box303 : List (Fin 30) := [3,9,12,14,19,24,25]
private noncomputable def box304 : List (Fin 30) := [3,8,13,14,20,24,25]
private noncomputable def box305 : List (Fin 30) := [3,7,10,16,18,20,29]
private noncomputable def box306 : List (Fin 30) := [2,3,13,18,22,24,29]
private noncomputable def box307 : List (Fin 30) := [2,3,12,19,23,24,29]
private noncomputable def box308 : List (Fin 30) := [2,3,11,17,23,25,29]
private noncomputable def box309 : List (Fin 30) := [2,8,11,19,22,24,25]
private noncomputable def box310 : List (Fin 30) := [2,11,13,19,22,23,24]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(270,box298),(870,box299),(2100,box16),(30,box300),(30,box301),(60,box40),(4140,box297),(60,box302),(120,box303),(120,box304),(3060,box14),(2040,box13),(60,box305),(150,box306),(1710,box307),(1080,box308),(810,box309),(150,box310),(1140,box15)] [] 4200
private theorem checked52 : leaf52.checkCount tally 6 475020 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box311 : List (Fin 30) := [1,2,9,15,18,22,29]
private noncomputable def pos53 := box311 :: pos51
private noncomputable def neg53 := box311 :: neg8
private noncomputable def mask53 := fullMask 1 box311 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box311 ||| a) eq51
private noncomputable def box312 : List (Fin 30) := [4,7,11,13,17,24,27]
private noncomputable def box313 : List (Fin 30) := [3,7,10,16,20,23,26]
private noncomputable def box314 : List (Fin 30) := [4,6,10,13,19,25,27]
private noncomputable def box315 : List (Fin 30) := [4,6,12,16,20,24,25]
private noncomputable def box316 : List (Fin 30) := [4,6,10,12,19,24,28]
private noncomputable def box317 : List (Fin 30) := [4,10,12,14,19,21,25]
private noncomputable def box318 : List (Fin 30) := [3,6,11,17,20,23,26]
private noncomputable def box319 : List (Fin 30) := [3,8,11,14,17,23,27]
private noncomputable def box320 : List (Fin 30) := [3,7,12,14,19,24,26]
private noncomputable def box321 : List (Fin 30) := [5,7,11,14,16,23,27]
private noncomputable def box322 : List (Fin 30) := [3,7,10,14,19,23,27]
private noncomputable def box323 : List (Fin 30) := [5,6,11,12,21,24,27]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(210,box311),(120,box13),(30,box16),(60,box40),(60,box312),(60,box313),(30,box314),(30,box315),(60,box316),(30,box317),(60,box318),(30,box319),(30,box320),(30,box321),(30,box322),(30,box323)] [] 210
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box324 : List (Fin 30) := [3,4,12,15,16,19,24]
private noncomputable def pos55 := box324 :: pos53
private noncomputable def neg55 := box324 :: neg8
private noncomputable def mask55 := fullMask 1 box324 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box324 ||| a) eq53
private noncomputable def box325 : List (Fin 30) := [2,6,10,14,19,23,29]
private noncomputable def box326 : List (Fin 30) := [1,6,8,17,20,26,29]
private noncomputable def box327 : List (Fin 30) := [5,7,10,11,18,22,29]
private noncomputable def box328 : List (Fin 30) := [2,7,9,11,21,26,29]
private noncomputable def box329 : List (Fin 30) := [2,6,11,17,20,23,27]
private noncomputable def box330 : List (Fin 30) := [2,6,12,18,21,23,26]
private noncomputable def box331 : List (Fin 30) := [2,7,11,18,20,23,26]
private noncomputable def box332 : List (Fin 30) := [1,5,11,17,22,23,29]
private noncomputable def box333 : List (Fin 30) := [3,7,10,12,17,23,29]
private noncomputable def box334 : List (Fin 30) := [1,6,9,19,22,23,29]
private noncomputable def box335 : List (Fin 30) := [3,7,10,15,18,23,27]
private noncomputable def box336 : List (Fin 30) := [4,7,10,14,17,23,27]
private noncomputable def box337 : List (Fin 30) := [1,7,10,17,22,23,28]
private noncomputable def box338 : List (Fin 30) := [2,7,9,15,18,23,29]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(360,box325),(30,box326),(540,box14),(720,box15),(360,box40),(1710,box324),(360,box327),(690,box328),(1800,box13),(390,box329),(60,box330),(300,box331),(150,box332),(120,box333),(90,box334),(60,box335),(180,box336),(90,box337),(90,box338)] [] 1890
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box339 : List (Fin 30) := [2,4,11,16,18,21,25]
private noncomputable def pos57 := box339 :: pos55
private noncomputable def neg57 := box339 :: neg8
private noncomputable def mask57 := fullMask 1 box339 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box339 ||| a) eq55
private noncomputable def box340 : List (Fin 30) := [1,6,9,15,22,24,29]
private noncomputable def box341 : List (Fin 30) := [2,6,10,15,20,23,28]
private noncomputable def box342 : List (Fin 30) := [4,6,10,15,17,24,27]
private noncomputable def box343 : List (Fin 30) := [5,6,9,12,18,24,28]
private noncomputable def box344 : List (Fin 30) := [5,6,11,12,15,24,29]
private noncomputable def box345 : List (Fin 30) := [1,7,10,14,20,24,29]
private noncomputable def box346 : List (Fin 30) := [3,7,10,12,16,24,29]
private noncomputable def box347 : List (Fin 30) := [3,6,10,14,19,24,27]
private noncomputable def leaf58 : SignCertificate.Tree 30 := .leaf [(90,box340),(570,box339),(90,box16),(210,box14),(420,box13),(120,box15),(240,box40),(120,box335),(30,box171),(330,box163),(60,box341),(60,box342),(60,box343),(60,box344),(90,box345),(60,box346),(90,box347)] [] 630
private theorem checked58 : leaf58.checkCount tally 6 475020 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box348 : List (Fin 30) := [3,7,9,11,15,23,26]
private noncomputable def pos59 := box348 :: pos57
private noncomputable def neg59 := box348 :: neg8
private noncomputable def mask59 := fullMask 1 box348 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box348 ||| a) eq57
private noncomputable def box349 : List (Fin 30) := [1,5,15,20,23,25,26]
private noncomputable def box350 : List (Fin 30) := [2,4,8,17,22,25,29]
private noncomputable def box351 : List (Fin 30) := [2,4,9,18,21,24,29]
private noncomputable def box352 : List (Fin 30) := [2,4,10,17,19,25,29]
private noncomputable def box353 : List (Fin 30) := [2,6,11,15,18,24,28]
private noncomputable def box354 : List (Fin 30) := [2,6,12,14,18,22,29]
private noncomputable def box355 : List (Fin 30) := [2,6,8,16,19,24,29]
private noncomputable def box356 : List (Fin 30) := [4,8,12,17,18,22,24]
private noncomputable def box357 : List (Fin 30) := [4,5,15,18,20,23,25]
private noncomputable def box358 : List (Fin 30) := [1,5,14,17,18,24,29]
private noncomputable def box359 : List (Fin 30) := [4,7,11,16,18,23,25]
private noncomputable def box360 : List (Fin 30) := [2,5,7,18,23,24,29]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(480,box166),(30,box349),(8340,box348),(90,box350),(930,box351),(5280,box352),(2790,box13),(2610,box15),(5100,box16),(450,box40),(6210,box14),(450,box353),(1170,box354),(510,box355),(2370,box356),(60,box357),(450,box358),(90,box359),(390,box360)] [] 8820
private theorem checked60 : leaf60.checkCount tally 6 475020 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box361 : List (Fin 30) := [3,4,7,12,19,22,29]
private noncomputable def pos61 := box361 :: pos59
private noncomputable def neg61 := box361 :: neg8
private noncomputable def mask61 := fullMask 1 box361 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box361 ||| a) eq59
private noncomputable def box362 : List (Fin 30) := [2,6,11,15,18,23,28]
private noncomputable def box363 : List (Fin 30) := [2,10,11,14,18,22,27]
private noncomputable def box364 : List (Fin 30) := [2,9,11,15,21,24,25]
private noncomputable def box365 : List (Fin 30) := [2,6,10,16,20,24,27]
private noncomputable def box366 : List (Fin 30) := [5,6,11,16,18,22,26]
private noncomputable def box367 : List (Fin 30) := [2,6,11,18,22,23,26]
private noncomputable def box368 : List (Fin 30) := [5,8,10,13,18,24,25]
private noncomputable def leaf62 : SignCertificate.Tree 30 := .leaf [(210,box361),(150,box13),(30,box14),(150,box40),(60,box362),(30,box363),(30,box364),(60,box365),(90,box15),(30,box366),(30,box367),(30,box368)] [] 210
private theorem checked62 : leaf62.checkCount tally 6 475020 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box369 : List (Fin 30) := [3,7,11,13,18,22,23]
private noncomputable def pos63 := box369 :: pos61
private noncomputable def neg63 := box369 :: neg8
private noncomputable def mask63 := fullMask 1 box369 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box369 ||| a) eq61
private noncomputable def box370 : List (Fin 30) := [1,5,9,16,18,26,29]
private noncomputable def box371 : List (Fin 30) := [2,6,10,15,20,23,27]
private noncomputable def box372 : List (Fin 30) := [4,6,10,12,19,24,27]
private noncomputable def box373 : List (Fin 30) := [2,6,9,15,18,24,28]
private noncomputable def box374 : List (Fin 30) := [1,4,11,16,19,26,29]
private noncomputable def box375 : List (Fin 30) := [2,7,9,12,19,25,28]
private noncomputable def box376 : List (Fin 30) := [2,6,10,12,17,25,29]
private noncomputable def box377 : List (Fin 30) := [2,4,9,12,23,26,29]
private noncomputable def box378 : List (Fin 30) := [1,4,9,17,19,27,29]
private noncomputable def box379 : List (Fin 30) := [2,3,9,16,22,25,29]
private noncomputable def box380 : List (Fin 30) := [1,4,10,14,21,26,29]
private noncomputable def box381 : List (Fin 30) := [3,6,10,15,19,24,26]
private noncomputable def box382 : List (Fin 30) := [2,4,9,14,21,25,29]
private noncomputable def box383 : List (Fin 30) := [1,4,9,15,21,26,29]
private noncomputable def box384 : List (Fin 30) := [1,4,12,16,20,24,29]
private noncomputable def box385 : List (Fin 30) := [2,4,9,17,20,24,29]
private noncomputable def box386 : List (Fin 30) := [4,6,9,14,17,25,27]
private noncomputable def box387 : List (Fin 30) := [2,4,10,15,17,27,29]
private noncomputable def box388 : List (Fin 30) := [2,5,9,16,22,24,27]
private noncomputable def box389 : List (Fin 30) := [2,6,9,12,16,27,29]
private noncomputable def leaf64 : SignCertificate.Tree 30 := .leaf [(120,box370),(120,box15),(600,box40),(330,box16),(690,box13),(1080,box369),(420,box371),(330,box372),(60,box373),(180,box374),(180,box375),(210,box376),(30,box377),(120,box378),(60,box379),(30,box380),(120,box381),(30,box382),(180,box383),(150,box384),(90,box385),(90,box386),(30,box387),(120,box388),(30,box389)] [] 1260
private theorem checked64 : leaf64.checkCount tally 6 475020 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 29 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box390 : List (Fin 30) := [2,6,9,13,20,23,27]
private noncomputable def pos65 := box390 :: pos63
private noncomputable def neg65 := box390 :: neg8
private noncomputable def mask65 : Nat := unionDigits% 30 1 1 mask49 [4,7,9,10,15,18,26] [1,2,9,15,18,22,29] [3,4,12,15,16,19,24] [2,4,11,16,18,21,25] [3,7,9,11,15,23,26] [3,4,7,12,19,22,29] [3,7,11,13,18,22,23] [2,6,9,13,20,23,27]
private theorem cached65 : fullMask 1 box390 ||| mask63 = mask65 := by decide +kernel
private theorem eq65 : fullUnion 1 pos65 = mask65 := (congrArg (fun a => fullMask 1 box390 ||| a) eq63).trans cached65
private noncomputable def box391 : List (Fin 30) := [3,7,12,15,17,22,26]
private noncomputable def box392 : List (Fin 30) := [4,7,8,15,19,23,26]
private noncomputable def box393 : List (Fin 30) := [4,6,8,15,19,24,26]
private noncomputable def box394 : List (Fin 30) := [4,6,9,16,19,22,26]
private noncomputable def box395 : List (Fin 30) := [1,3,10,17,21,24,29]
private noncomputable def box396 : List (Fin 30) := [3,9,11,16,19,21,24]
private noncomputable def box397 : List (Fin 30) := [3,6,9,14,21,24,26]
private noncomputable def box398 : List (Fin 30) := [4,8,11,14,17,21,25]
private noncomputable def box399 : List (Fin 30) := [2,5,10,12,18,24,29]
private noncomputable def box400 : List (Fin 30) := [3,4,11,16,22,23,27]
private noncomputable def box401 : List (Fin 30) := [3,7,11,13,16,24,27]
private noncomputable def box402 : List (Fin 30) := [3,4,11,15,21,24,27]
private noncomputable def box403 : List (Fin 30) := [2,3,10,15,22,25,28]
private noncomputable def box404 : List (Fin 30) := [2,7,10,14,22,23,26]
private noncomputable def box405 : List (Fin 30) := [1,4,9,12,23,26,29]
private noncomputable def box406 : List (Fin 30) := [1,3,10,14,21,26,29]
private noncomputable def box407 : List (Fin 30) := [1,4,10,14,22,26,28]
private noncomputable def box408 : List (Fin 30) := [3,7,10,11,19,23,28]
private noncomputable def box409 : List (Fin 30) := [1,7,11,14,19,22,28]
private noncomputable def box410 : List (Fin 30) := [3,6,12,16,18,22,26]
private noncomputable def box411 : List (Fin 30) := [1,4,11,16,18,25,29]
private noncomputable def box412 : List (Fin 30) := [3,6,9,12,17,23,29]
private noncomputable def box413 : List (Fin 30) := [3,5,10,14,19,24,27]
private noncomputable def box414 : List (Fin 30) := [4,7,10,16,18,22,25]
private noncomputable def box415 : List (Fin 30) := [1,7,11,15,18,24,27]
private noncomputable def leaf66 : SignCertificate.Tree 30 := .leaf [(6360,box13),(4110,box16),(3330,box391),(780,box392),(2220,box393),(810,box394),(3240,box395),(1350,box396),(150,box397),(11760,box390),(1110,box398),(5670,box399),(8220,box40),(870,box400),(570,box401),(900,box402),(1200,box403),(60,box404),(1830,box405),(180,box406),(150,box407),(600,box408),(6270,box409),(960,box410),(4980,box411),(2790,box412),(2550,box413),(5040,box414),(2040,box415)] [] 18690
private theorem checked66 : leaf66.checkCount tally 6 475020 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 29 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box416 : List (Fin 30) := [1,5,8,15,21,24,27]
private noncomputable def box417 : List (Fin 30) := [1,5,8,14,20,26,27]
private noncomputable def box418 : List (Fin 30) := [1,5,8,11,15,26,29]
private noncomputable def box419 : List (Fin 30) := [1,5,11,16,20,23,26]
private noncomputable def box420 : List (Fin 30) := [2,5,8,15,17,23,28]
private noncomputable def box421 : List (Fin 30) := [7,8,12,13,16,18,20]
private noncomputable def box422 : List (Fin 30) := [7,8,10,13,14,19,22]
private noncomputable def box423 : List (Fin 30) := [0,5,15,18,20,22,25]
private noncomputable def box424 : List (Fin 30) := [0,6,7,13,23,24,29]
private noncomputable def box425 : List (Fin 30) := [0,5,12,19,21,23,25]
private noncomputable def box426 : List (Fin 30) := [2,3,4,17,23,26,28]
private noncomputable def box427 : List (Fin 30) := [0,3,4,17,23,28,29]
private noncomputable def box428 : List (Fin 30) := [1,3,4,17,20,27,29]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(270,box416),(30,box417),(90,box418),(240,box419),(30,box420),(330,box421),(210,box422),(30,box423),(60,box424),(90,box425),(150,box426),(240,box427),(30,box428)] [] 420
private theorem checked67 : leaf67.checkCount tally 6 475020 mask65 pos65 neg8 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos65 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq65 checked67
private theorem ok65 : SignCertificate.Excludes 29 6 pos63 neg8 := SignCertificate.splitExcludes box390 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 29 6 pos61 neg8 := SignCertificate.splitExcludes box369 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg8 := SignCertificate.splitExcludes box361 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos57 neg8 := SignCertificate.splitExcludes box348 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg8 := SignCertificate.splitExcludes box339 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg8 := SignCertificate.splitExcludes box324 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg8 := SignCertificate.splitExcludes box311 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos49 neg8 := SignCertificate.splitExcludes box297 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 29 6 pos47 neg8 := SignCertificate.splitExcludes box280 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 29 6 pos45 neg8 := SignCertificate.splitExcludes box268 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 29 6 pos43 neg8 := SignCertificate.splitExcludes box260 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 29 6 pos41 neg8 := SignCertificate.splitExcludes box254 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 29 6 pos39 neg8 := SignCertificate.splitExcludes box247 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 29 6 pos19 neg8 := SignCertificate.splitExcludes box237 (by decide) ok41 ok40
private theorem ok19 : SignCertificate.Excludes 29 6 pos17 neg8 := SignCertificate.splitExcludes box85 (by decide) ok39 ok20
private theorem ok17 : SignCertificate.Excludes 29 6 pos15 neg8 := SignCertificate.splitExcludes box72 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 29 6 pos13 neg8 := SignCertificate.splitExcludes box64 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 29 6 pos11 neg8 := SignCertificate.splitExcludes box55 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg8 := SignCertificate.splitExcludes box49 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.splitExcludes box41 (by decide) ok11 ok10
private noncomputable def box429 : List (Fin 30) := [2,4,10,11,17,24,26]
private noncomputable def pos68 := box429 :: pos8
private noncomputable def neg68 := box429 :: seedNeg
private noncomputable def mask68 := fullMask 1 box429 ||| mask8
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box429 ||| a) eq8
private noncomputable def box430 : List (Fin 30) := [3,7,9,15,18,23,29]
private noncomputable def box431 : List (Fin 30) := [8,9,15,17,19,20,25]
private noncomputable def box432 : List (Fin 30) := [6,8,12,16,18,23,25]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(120,box13),(240,box429),(120,box430),(60,box57),(180,box14),(120,box16),(30,box431),(30,box432)] [] 210
private theorem checked69 : leaf69.checkCount tally 6 475020 mask8 pos8 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos8 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq8 checked69
private noncomputable def box433 : List (Fin 30) := [3,7,9,11,15,18,26]
private noncomputable def pos70 := box433 :: pos68
private noncomputable def neg70 := box433 :: seedNeg
private noncomputable def mask70 := fullMask 1 box433 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box433 ||| a) eq68
private noncomputable def box434 : List (Fin 30) := [2,4,13,19,22,23,29]
private noncomputable def box435 : List (Fin 30) := [4,6,12,20,23,24,25]
private noncomputable def box436 : List (Fin 30) := [2,4,12,17,21,24,29]
private noncomputable def box437 : List (Fin 30) := [2,4,10,16,22,25,29]
private noncomputable def box438 : List (Fin 30) := [2,6,9,17,19,24,29]
private noncomputable def box439 : List (Fin 30) := [2,7,10,14,20,23,29]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(90,box13),(210,box433),(60,box434),(60,box435),(120,box16),(90,box15),(120,box14),(30,box436),(60,box437),(30,box438),(30,box439)] [] 210
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box440 : List (Fin 30) := [2,3,9,10,15,20,29]
private noncomputable def pos72 := box440 :: pos70
private noncomputable def neg72 := box440 :: seedNeg
private noncomputable def mask72 : Nat := unionDigits% 30 1 1 seedMask [2,4,6,7,17,19,29] [1,3,8,10,17,24,28] [2,4,7,10,11,23,29] [3,7,9,12,17,18,23] [0,8,14,15,17,20,26] [2,4,10,11,17,24,26] [3,7,9,11,15,18,26] [2,3,9,10,15,20,29]
private theorem cached72 : fullMask 1 box440 ||| mask70 = mask72 := by decide +kernel
private theorem eq72 : fullUnion 1 pos72 = mask72 := (congrArg (fun a => fullMask 1 box440 ||| a) eq70).trans cached72
private noncomputable def box441 : List (Fin 30) := [3,7,14,17,19,23,26]
private noncomputable def box442 : List (Fin 30) := [4,7,12,14,19,25,26]
private noncomputable def box443 : List (Fin 30) := [6,7,13,16,17,24,26]
private noncomputable def box444 : List (Fin 30) := [4,6,12,17,20,23,26]
private noncomputable def box445 : List (Fin 30) := [4,7,11,18,22,23,25]
private noncomputable def box446 : List (Fin 30) := [4,6,11,16,21,24,26]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(120,box15),(210,box440),(90,box14),(90,box13),(120,box16),(30,box441),(60,box442),(60,box443),(30,box444),(60,box445),(30,box446)] [] 210
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box447 : List (Fin 30) := [2,6,11,15,17,19,22]
private noncomputable def pos74 := box447 :: pos72
private noncomputable def neg74 := box447 :: seedNeg
private noncomputable def mask74 := fullMask 1 box447 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box447 ||| a) eq72
private noncomputable def box448 : List (Fin 30) := [4,7,10,12,22,25,27]
private noncomputable def box449 : List (Fin 30) := [2,4,10,14,23,26,29]
private noncomputable def box450 : List (Fin 30) := [3,4,12,14,20,25,29]
private noncomputable def box451 : List (Fin 30) := [1,4,12,15,24,26,29]
private noncomputable def box452 : List (Fin 30) := [3,4,7,18,23,26,29]
private noncomputable def box453 : List (Fin 30) := [3,7,9,12,21,24,29]
private noncomputable def box454 : List (Fin 30) := [4,7,9,14,21,24,27]
private noncomputable def box455 : List (Fin 30) := [4,7,9,12,20,23,29]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(120,box14),(810,box447),(660,box13),(420,box15),(60,box448),(150,box449),(180,box450),(60,box451),(60,box452),(60,box453),(30,box454),(90,box455)] [] 630
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box456 : List (Fin 30) := [0,3,6,15,22,25,28]
private noncomputable def pos76 := box456 :: pos74
private noncomputable def neg76 := box456 :: seedNeg
private noncomputable def mask76 := fullMask 1 box456 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box456 ||| a) eq74
private noncomputable def box457 : List (Fin 30) := [5,9,11,12,17,19,21]
private noncomputable def pos77 := box457 :: pos74
private noncomputable def neg77 := box457 :: neg76
private noncomputable def mask77 := fullMask 1 box457 ||| mask74
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box457 ||| a) eq74
private noncomputable def box458 : List (Fin 30) := [2,8,10,14,19,23,29]
private noncomputable def box459 : List (Fin 30) := [2,7,10,13,20,24,29]
private noncomputable def box460 : List (Fin 30) := [2,4,12,14,20,26,29]
private noncomputable def box461 : List (Fin 30) := [4,8,13,14,18,24,26]
private noncomputable def box462 : List (Fin 30) := [2,4,10,16,20,26,29]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(300,box456),(210,box457),(30,box458),(30,box459),(120,box15),(30,box460),(90,box14),(60,box461),(30,box462)] [] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask74 pos74 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos74 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq74 checked78
private noncomputable def box463 : List (Fin 30) := [2,5,11,14,18,20,25]
private noncomputable def pos79 := box463 :: pos77
private noncomputable def neg79 := box463 :: neg76
private noncomputable def mask79 := fullMask 1 box463 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box463 ||| a) eq77
private noncomputable def box464 : List (Fin 30) := [4,9,12,13,19,24,26]
private noncomputable def box465 : List (Fin 30) := [1,8,10,16,20,23,29]
private noncomputable def box466 : List (Fin 30) := [4,6,10,12,19,23,29]
private noncomputable def box467 : List (Fin 30) := [4,7,10,13,17,22,29]
private noncomputable def box468 : List (Fin 30) := [1,7,11,17,19,23,29]
private noncomputable def box469 : List (Fin 30) := [1,7,13,17,18,23,29]
private noncomputable def box470 : List (Fin 30) := [4,7,9,15,19,23,27]
private noncomputable def box471 : List (Fin 30) := [4,6,9,12,20,23,29]
private noncomputable def box472 : List (Fin 30) := [3,7,8,13,21,23,29]
private noncomputable def box473 : List (Fin 30) := [2,8,9,13,21,23,29]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(600,box456),(270,box464),(810,box463),(30,box465),(90,box466),(150,box467),(120,box14),(30,box468),(30,box469),(300,box16),(570,box15),(150,box470),(180,box471),(60,box472),(210,box473)] [] 840
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box474 : List (Fin 30) := [4,7,10,13,14,18,26]
private noncomputable def pos81 := box474 :: pos79
private noncomputable def neg81 := box474 :: neg76
private noncomputable def mask81 := fullMask 1 box474 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box474 ||| a) eq79
private noncomputable def box475 : List (Fin 30) := [2,6,11,17,21,23,27]
private noncomputable def box476 : List (Fin 30) := [4,9,12,15,20,22,25]
private noncomputable def box477 : List (Fin 30) := [1,4,12,18,21,24,29]
private noncomputable def box478 : List (Fin 30) := [2,5,8,18,22,23,29]
private noncomputable def box479 : List (Fin 30) := [2,8,9,16,19,22,29]
private noncomputable def box480 : List (Fin 30) := [1,8,9,18,20,23,29]
private noncomputable def box481 : List (Fin 30) := [2,6,9,13,20,24,29]
private noncomputable def box482 : List (Fin 30) := [2,8,9,18,20,24,27]
private noncomputable def box483 : List (Fin 30) := [5,9,11,17,20,23,24]
private noncomputable def box484 : List (Fin 30) := [3,7,9,11,21,24,29]
private noncomputable def box485 : List (Fin 30) := [2,7,9,12,19,25,29]
private noncomputable def box486 : List (Fin 30) := [2,10,12,20,22,23,25]
private noncomputable def box487 : List (Fin 30) := [2,9,12,16,21,23,26]
private noncomputable def box488 : List (Fin 30) := [2,9,10,16,20,23,27]
private noncomputable def box489 : List (Fin 30) := [3,8,10,12,20,23,28]
private noncomputable def box490 : List (Fin 30) := [2,8,12,14,21,23,27]
private noncomputable def box491 : List (Fin 30) := [2,5,10,15,20,23,29]
private noncomputable def box492 : List (Fin 30) := [2,8,12,15,19,23,27]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(270,box475),(3660,box456),(210,box476),(3930,box474),(60,box477),(2850,box16),(450,box478),(150,box479),(180,box480),(270,box481),(1020,box482),(720,box483),(480,box484),(60,box485),(1650,box15),(270,box486),(270,box487),(840,box488),(60,box489),(270,box490),(180,box491),(150,box492)] [] 4200
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box493 : List (Fin 30) := [1,5,9,11,18,19,29]
private noncomputable def pos83 := box493 :: pos81
private noncomputable def neg83 := box493 :: neg76
private noncomputable def mask83 := fullMask 1 box493 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box493 ||| a) eq81
private noncomputable def box494 : List (Fin 30) := [2,6,10,12,21,26,28]
private noncomputable def box495 : List (Fin 30) := [4,8,11,14,19,23,26]
private noncomputable def box496 : List (Fin 30) := [2,7,14,16,21,23,26]
private noncomputable def box497 : List (Fin 30) := [4,8,13,17,20,21,25]
private noncomputable def box498 : List (Fin 30) := [4,10,14,17,20,21,24]
private noncomputable def box499 : List (Fin 30) := [4,7,10,13,20,23,27]
private noncomputable def box500 : List (Fin 30) := [4,8,10,13,16,24,28]
private noncomputable def box501 : List (Fin 30) := [2,4,12,16,21,24,28]
private noncomputable def box502 : List (Fin 30) := [4,7,11,15,17,21,28]
private noncomputable def box503 : List (Fin 30) := [4,8,11,13,20,24,26]
private noncomputable def box504 : List (Fin 30) := [2,7,12,13,20,23,28]
private noncomputable def box505 : List (Fin 30) := [3,7,10,16,21,24,26]
private noncomputable def box506 : List (Fin 30) := [3,7,10,14,16,25,28]
private noncomputable def box507 : List (Fin 30) := [3,9,12,15,21,23,25]
private noncomputable def box508 : List (Fin 30) := [4,9,12,15,17,23,26]
private noncomputable def box509 : List (Fin 30) := [4,7,12,14,17,23,27]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(60,box494),(2220,box456),(210,box495),(3150,box493),(1440,box15),(1050,box496),(450,box497),(180,box498),(1080,box14),(150,box499),(30,box500),(30,box501),(240,box502),(1020,box503),(420,box504),(450,box505),(150,box506),(330,box507),(360,box508),(480,box509)] [] 3150
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box510 : List (Fin 30) := [4,6,9,13,18,21,23]
private noncomputable def pos85 := box510 :: pos83
private noncomputable def neg85 := box510 :: neg76
private noncomputable def mask85 := fullMask 1 box510 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box510 ||| a) eq83
private noncomputable def box511 : List (Fin 30) := [2,6,14,19,20,23,26]
private noncomputable def box512 : List (Fin 30) := [1,5,11,14,20,25,29]
private noncomputable def box513 : List (Fin 30) := [2,3,12,14,20,27,29]
private noncomputable def box514 : List (Fin 30) := [2,5,11,14,19,25,28]
private noncomputable def box515 : List (Fin 30) := [2,9,13,15,19,20,29]
private noncomputable def box516 : List (Fin 30) := [2,8,11,12,18,24,29]
private noncomputable def box517 : List (Fin 30) := [2,8,11,13,19,26,27]
private noncomputable def box518 : List (Fin 30) := [2,5,9,12,20,26,29]
private noncomputable def box519 : List (Fin 30) := [3,8,12,14,20,23,26]
private noncomputable def box520 : List (Fin 30) := [3,7,12,14,19,25,26]
private noncomputable def box521 : List (Fin 30) := [3,8,11,15,19,23,26]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(870,box456),(1260,box510),(30,box511),(1110,box15),(150,box512),(30,box513),(210,box514),(90,box14),(330,box515),(30,box516),(30,box517),(600,box518),(30,box519),(270,box520),(60,box521),(300,box16)] [] 1260
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box522 : List (Fin 30) := [1,3,5,9,14,27,29]
private noncomputable def pos87 := box522 :: pos85
private noncomputable def neg87 := box522 :: neg76
private noncomputable def mask87 := fullMask 1 box522 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box522 ||| a) eq85
private noncomputable def box523 : List (Fin 30) := [2,8,13,18,20,23,25]
private noncomputable def box524 : List (Fin 30) := [2,8,11,17,19,24,26]
private noncomputable def box525 : List (Fin 30) := [2,9,11,16,20,23,26]
private noncomputable def box526 : List (Fin 30) := [7,8,13,15,18,23,24]
private noncomputable def box527 : List (Fin 30) := [7,8,11,17,19,22,24]
private noncomputable def box528 : List (Fin 30) := [4,7,12,13,20,24,26]
private noncomputable def box529 : List (Fin 30) := [6,7,12,17,20,22,24]
private noncomputable def box530 : List (Fin 30) := [2,10,13,17,20,22,25]
private noncomputable def box531 : List (Fin 30) := [7,10,11,15,18,21,25]
private noncomputable def box532 : List (Fin 30) := [2,7,10,17,21,24,26]
private noncomputable def box533 : List (Fin 30) := [4,8,11,15,18,23,26]
private noncomputable def box534 : List (Fin 30) := [4,10,13,16,18,23,24]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(210,box522),(150,box16),(60,box456),(30,box523),(30,box524),(30,box525),(30,box526),(30,box527),(30,box528),(30,box529),(90,box530),(30,box531),(30,box532),(90,box533),(30,box534)] [] 210
private theorem checked88 : leaf88.checkCount tally 6 475020 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box535 : List (Fin 30) := [1,5,9,13,18,21,28]
private noncomputable def pos89 := box535 :: pos87
private noncomputable def neg89 := box535 :: neg76
private noncomputable def mask89 : Nat := unionDigits% 30 1 1 mask72 [2,6,11,15,17,19,22] [5,9,11,12,17,19,21] [2,5,11,14,18,20,25] [4,7,10,13,14,18,26] [1,5,9,11,18,19,29] [4,6,9,13,18,21,23] [1,3,5,9,14,27,29] [1,5,9,13,18,21,28]
private theorem cached89 : fullMask 1 box535 ||| mask87 = mask89 := by decide +kernel
private theorem eq89 : fullUnion 1 pos89 = mask89 := (congrArg (fun a => fullMask 1 box535 ||| a) eq87).trans cached89
private noncomputable def box536 : List (Fin 30) := [3,6,8,15,19,23,28]
private noncomputable def box537 : List (Fin 30) := [4,7,9,14,20,22,27]
private noncomputable def box538 : List (Fin 30) := [4,6,11,14,19,22,27]
private noncomputable def box539 : List (Fin 30) := [3,10,11,16,20,22,25]
private noncomputable def box540 : List (Fin 30) := [2,7,12,15,20,24,26]
private noncomputable def box541 : List (Fin 30) := [4,8,12,14,17,20,28]
private noncomputable def box542 : List (Fin 30) := [2,4,12,16,19,23,29]
private noncomputable def box543 : List (Fin 30) := [3,4,11,14,20,23,29]
private noncomputable def box544 : List (Fin 30) := [2,4,10,13,20,25,29]
private noncomputable def box545 : List (Fin 30) := [4,8,12,15,17,23,26]
private noncomputable def box546 : List (Fin 30) := [4,6,10,12,17,23,29]
private noncomputable def box547 : List (Fin 30) := [4,8,11,14,19,22,26]
private noncomputable def box548 : List (Fin 30) := [2,8,11,16,20,23,26]
private noncomputable def box549 : List (Fin 30) := [3,7,11,17,20,23,25]
private noncomputable def box550 : List (Fin 30) := [4,6,11,16,19,23,26]
private noncomputable def box551 : List (Fin 30) := [2,7,11,14,19,24,27]
private noncomputable def box552 : List (Fin 30) := [2,7,12,14,19,23,27]
private noncomputable def box553 : List (Fin 30) := [3,7,10,14,17,25,27]
private noncomputable def leaf90 : SignCertificate.Tree 30 := .leaf [(120,box536),(1560,box15),(30,box537),(270,box538),(1590,box456),(3240,box535),(360,box539),(1380,box540),(240,box541),(240,box542),(150,box543),(270,box544),(60,box545),(450,box546),(810,box547),(270,box548),(90,box296),(450,box549),(630,box550),(210,box551),(690,box552),(390,box553)] [] 3150
private theorem checked90 : leaf90.checkCount tally 6 475020 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 29 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box554 : List (Fin 30) := [1,2,7,14,20,26,27]
private noncomputable def pos91 := box554 :: pos89
private noncomputable def neg91 := box554 :: neg76
private noncomputable def mask91 := fullMask 1 box554 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box554 ||| a) eq89
private noncomputable def box555 : List (Fin 30) := [4,8,11,16,18,23,25]
private noncomputable def box556 : List (Fin 30) := [3,6,11,13,17,22,29]
private noncomputable def box557 : List (Fin 30) := [3,6,10,13,18,22,29]
private noncomputable def box558 : List (Fin 30) := [6,10,11,15,18,22,24]
private noncomputable def box559 : List (Fin 30) := [4,8,9,12,17,22,29]
private noncomputable def box560 : List (Fin 30) := [5,6,9,13,15,24,29]
private noncomputable def box561 : List (Fin 30) := [3,5,9,15,17,24,29]
private noncomputable def box562 : List (Fin 30) := [3,10,13,15,19,23,24]
private noncomputable def box563 : List (Fin 30) := [4,9,13,16,19,21,24]
private noncomputable def box564 : List (Fin 30) := [3,10,13,17,18,23,24]
private noncomputable def box565 : List (Fin 30) := [5,10,12,16,18,21,24]
private noncomputable def box566 : List (Fin 30) := [4,6,9,11,18,24,29]
private noncomputable def box567 : List (Fin 30) := [4,6,10,13,17,22,29]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(180,box555),(120,box456),(60,box15),(300,box16),(60,box556),(120,box557),(630,box554),(180,box558),(240,box559),(30,box560),(60,box561),(60,box562),(90,box563),(30,box564),(180,box208),(90,box565),(30,box566),(150,box13),(90,box567)] [] 630
private theorem checked92 : leaf92.checkCount tally 6 475020 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box568 : List (Fin 30) := [4,7,9,11,14,20,29]
private noncomputable def pos93 := box568 :: pos91
private noncomputable def neg93 := box568 :: neg76
private noncomputable def mask93 := fullMask 1 box568 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box568 ||| a) eq91
private noncomputable def box569 : List (Fin 30) := [2,4,14,17,19,24,27]
private noncomputable def box570 : List (Fin 30) := [2,8,13,17,19,22,25]
private noncomputable def box571 : List (Fin 30) := [2,8,13,15,18,23,26]
private noncomputable def box572 : List (Fin 30) := [2,9,12,13,21,23,26]
private noncomputable def box573 : List (Fin 30) := [2,5,11,13,18,24,29]
private noncomputable def box574 : List (Fin 30) := [2,7,10,17,19,24,26]
private noncomputable def box575 : List (Fin 30) := [2,5,12,16,21,24,26]
private noncomputable def box576 : List (Fin 30) := [2,5,11,18,21,24,26]
private noncomputable def box577 : List (Fin 30) := [2,6,12,18,21,23,25]
private noncomputable def box578 : List (Fin 30) := [2,5,12,13,21,25,27]
private noncomputable def box579 : List (Fin 30) := [3,5,13,17,19,21,27]
private noncomputable def box580 : List (Fin 30) := [2,10,12,17,18,23,25]
private noncomputable def box581 : List (Fin 30) := [1,5,13,18,21,23,27]
private noncomputable def box582 : List (Fin 30) := [3,5,10,17,21,23,26]
private noncomputable def box583 : List (Fin 30) := [4,5,12,16,19,23,26]
private noncomputable def box584 : List (Fin 30) := [3,6,12,15,19,23,26]
private noncomputable def box585 : List (Fin 30) := [4,7,11,13,19,23,26]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(60,box569),(4530,box15),(1200,box14),(2640,box16),(5730,box568),(4890,box456),(1110,box570),(1290,box571),(1200,box572),(600,box573),(810,box574),(720,box575),(210,box576),(150,box577),(60,box578),(480,box579),(720,box580),(600,box581),(870,box582),(750,box583),(690,box584),(390,box585)] [] 6930
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box586 : List (Fin 30) := [4,9,11,14,15,23,26]
private noncomputable def box587 : List (Fin 30) := [5,9,11,15,16,20,26]
private noncomputable def box588 : List (Fin 30) := [2,7,12,13,20,23,26]
private noncomputable def box589 : List (Fin 30) := [2,6,11,13,20,23,27]
private noncomputable def box590 : List (Fin 30) := [1,3,11,14,19,26,29]
private noncomputable def box591 : List (Fin 30) := [1,6,10,12,19,24,29]
private noncomputable def box592 : List (Fin 30) := [4,6,9,12,18,22,29]
private noncomputable def box593 : List (Fin 30) := [2,7,9,12,18,23,29]
private noncomputable def box594 : List (Fin 30) := [4,8,9,17,18,22,25]
private noncomputable def box595 : List (Fin 30) := [2,4,8,15,20,23,29]
private noncomputable def box596 : List (Fin 30) := [2,4,7,14,21,24,29]
private noncomputable def box597 : List (Fin 30) := [3,4,8,14,18,24,29]
private noncomputable def box598 : List (Fin 30) := [2,10,11,16,18,21,26]
private noncomputable def box599 : List (Fin 30) := [3,9,12,14,17,21,26]
private noncomputable def box600 : List (Fin 30) := [4,9,10,13,19,21,26]
private noncomputable def box601 : List (Fin 30) := [2,7,10,13,18,24,27]
private noncomputable def box602 : List (Fin 30) := [5,8,10,13,18,21,26]
private noncomputable def box603 : List (Fin 30) := [6,9,11,14,17,20,25]
private noncomputable def box604 : List (Fin 30) := [1,5,10,17,20,24,27]
private noncomputable def box605 : List (Fin 30) := [4,7,11,14,20,23,24]
private noncomputable def box606 : List (Fin 30) := [4,7,12,15,18,21,25]
private noncomputable def box607 : List (Fin 30) := [3,7,11,14,17,23,26]
private noncomputable def box608 : List (Fin 30) := [1,7,11,17,18,23,27]
private noncomputable def leaf95 : SignCertificate.Tree 30 := .leaf [(3390,box13),(8940,box15),(3150,box586),(5790,box587),(5700,box14),(2190,box588),(4560,box589),(7080,box590),(18960,box16),(3630,box591),(1020,box592),(5880,box593),(10470,box594),(7200,box595),(16620,box456),(2550,box596),(1290,box597),(120,box598),(1080,box599),(4140,box600),(11310,box601),(2520,box602),(2280,box603),(3150,box604),(2940,box605),(1050,box606),(7740,box607),(150,box608)] [] 33810
private theorem checked95 : leaf95.checkCount tally 6 475020 mask93 pos93 neg76 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg76 := SignCertificate.splitExcludes box568 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos89 neg76 := SignCertificate.splitExcludes box554 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg76 := SignCertificate.splitExcludes box535 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg76 := SignCertificate.splitExcludes box522 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg76 := SignCertificate.splitExcludes box510 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg76 := SignCertificate.splitExcludes box493 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg76 := SignCertificate.splitExcludes box474 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg76 := SignCertificate.splitExcludes box463 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.splitExcludes box457 (by decide) ok79 ok78
private noncomputable def box609 : List (Fin 30) := [2,3,9,11,15,23,29]
private noncomputable def pos96 := box609 :: pos76
private noncomputable def neg96 := box609 :: seedNeg
private noncomputable def mask96 := fullMask 1 box609 ||| mask76
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box609 ||| a) eq76
private noncomputable def box610 : List (Fin 30) := [2,7,11,20,22,24,26]
private noncomputable def box611 : List (Fin 30) := [1,7,8,16,21,26,29]
private noncomputable def box612 : List (Fin 30) := [4,6,8,17,20,25,27]
private noncomputable def box613 : List (Fin 30) := [6,8,9,14,20,24,26]
private noncomputable def box614 : List (Fin 30) := [5,8,10,14,19,23,26]
private noncomputable def box615 : List (Fin 30) := [6,7,12,14,17,25,26]
private noncomputable def box616 : List (Fin 30) := [4,7,13,14,18,25,26]
private noncomputable def box617 : List (Fin 30) := [4,7,10,18,20,22,26]
private noncomputable def box618 : List (Fin 30) := [3,7,10,19,20,24,26]
private noncomputable def box619 : List (Fin 30) := [4,6,10,17,20,24,26]
private noncomputable def box620 : List (Fin 30) := [4,7,13,18,19,22,25]
private noncomputable def box621 : List (Fin 30) := [4,6,12,15,19,25,26]
private noncomputable def box622 : List (Fin 30) := [4,7,11,16,18,24,26]
private noncomputable def leaf97 : SignCertificate.Tree 30 := .leaf [(30,box610),(30,box611),(750,box16),(1230,box609),(660,box15),(30,box612),(30,box613),(30,box614),(270,box615),(60,box616),(600,box14),(480,box13),(240,box617),(30,box618),(300,box619),(390,box620),(30,box621),(210,box622)] [] 1260
private theorem checked97 : leaf97.checkCount tally 6 475020 mask76 pos76 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 29 6 pos76 neg96 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf97 thresholdOK eq76 checked97
private noncomputable def box623 : List (Fin 30) := [2,7,9,11,17,23,25]
private noncomputable def pos98 := box623 :: pos96
private noncomputable def neg98 := box623 :: seedNeg
private noncomputable def mask98 := fullMask 1 box623 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box623 ||| a) eq96
private noncomputable def box624 : List (Fin 30) := [3,4,11,15,18,26,29]
private noncomputable def box625 : List (Fin 30) := [3,4,15,16,19,23,29]
private noncomputable def box626 : List (Fin 30) := [4,6,8,15,18,23,29]
private noncomputable def box627 : List (Fin 30) := [3,4,10,15,18,28,29]
private noncomputable def box628 : List (Fin 30) := [3,5,8,15,20,24,29]
private noncomputable def box629 : List (Fin 30) := [1,4,10,15,24,27,29]
private noncomputable def box630 : List (Fin 30) := [4,8,10,15,20,22,26]
private noncomputable def box631 : List (Fin 30) := [3,4,10,15,22,26,28]
private noncomputable def box632 : List (Fin 30) := [1,4,10,19,21,26,29]
private noncomputable def leaf99 : SignCertificate.Tree 30 := .leaf [(330,box14),(30,box13),(570,box623),(90,box624),(30,box625),(330,box16),(90,box626),(30,box627),(60,box628),(60,box15),(30,box629),(30,box630),(60,box631),(60,box632)] [] 420
private theorem checked99 : leaf99.checkCount tally 6 475020 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 29 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box633 : List (Fin 30) := [5,7,8,10,12,16,23]
private noncomputable def pos100 := box633 :: pos98
private noncomputable def neg100 := box633 :: seedNeg
private noncomputable def mask100 := fullMask 1 box633 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box633 ||| a) eq98
private noncomputable def box634 : List (Fin 30) := [1,4,14,18,19,26,29]
private noncomputable def box635 : List (Fin 30) := [3,9,14,17,18,24,25]
private noncomputable def box636 : List (Fin 30) := [1,3,14,19,24,25,29]
private noncomputable def box637 : List (Fin 30) := [2,4,11,18,21,25,28]
private noncomputable def box638 : List (Fin 30) := [2,4,9,17,24,26,28]
private noncomputable def box639 : List (Fin 30) := [2,3,14,19,22,26,28]
private noncomputable def box640 : List (Fin 30) := [1,3,15,19,21,26,29]
private noncomputable def box641 : List (Fin 30) := [2,4,9,16,20,26,29]
private noncomputable def leaf101 : SignCertificate.Tree 30 := .leaf [(240,box633),(30,box634),(180,box14),(30,box635),(60,box636),(120,box637),(30,box638),(30,box639),(90,box640),(60,box15),(30,box641)] [] 210
private theorem checked101 : leaf101.checkCount tally 6 475020 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 29 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box642 : List (Fin 30) := [2,3,7,9,15,26,29]
private noncomputable def pos102 := box642 :: pos100
private noncomputable def neg102 := box642 :: seedNeg
private noncomputable def mask102 := fullMask 1 box642 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box642 ||| a) eq100
private noncomputable def box643 : List (Fin 30) := [6,10,11,17,18,22,24]
private noncomputable def box644 : List (Fin 30) := [4,10,11,16,21,23,24]
private noncomputable def box645 : List (Fin 30) := [4,9,12,16,18,22,25]
private noncomputable def box646 : List (Fin 30) := [4,8,11,16,19,23,25]
private noncomputable def box647 : List (Fin 30) := [4,10,14,17,18,22,24]
private noncomputable def box648 : List (Fin 30) := [4,10,12,14,19,22,25]
private noncomputable def leaf103 : SignCertificate.Tree 30 := .leaf [(210,box642),(60,box13),(150,box14),(150,box16),(60,box643),(30,box644),(30,box645),(90,box646),(60,box15),(30,box647),(30,box648)] [] 210
private theorem checked103 : leaf103.checkCount tally 6 475020 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 29 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box649 : List (Fin 30) := [1,3,9,16,18,20,27]
private noncomputable def pos104 := box649 :: pos102
private noncomputable def neg104 := box649 :: seedNeg
private noncomputable def mask104 := fullMask 1 box649 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box649 ||| a) eq102
private noncomputable def box650 : List (Fin 30) := [4,7,11,15,19,22,26]
private noncomputable def box651 : List (Fin 30) := [6,7,12,14,17,23,26]
private noncomputable def box652 : List (Fin 30) := [2,9,12,15,21,23,26]
private noncomputable def box653 : List (Fin 30) := [2,6,10,12,22,24,29]
private noncomputable def box654 : List (Fin 30) := [2,11,12,14,21,24,26]
private noncomputable def box655 : List (Fin 30) := [2,6,9,14,19,24,29]
private noncomputable def box656 : List (Fin 30) := [2,6,11,15,19,22,29]
private noncomputable def box657 : List (Fin 30) := [6,11,12,15,17,23,24]
private noncomputable def box658 : List (Fin 30) := [6,10,11,14,17,23,25]
private noncomputable def box659 : List (Fin 30) := [2,7,13,15,17,22,29]
private noncomputable def box660 : List (Fin 30) := [4,7,11,14,21,22,26]
private noncomputable def box661 : List (Fin 30) := [4,8,12,14,17,24,26]
private noncomputable def box662 : List (Fin 30) := [4,7,10,13,15,24,29]
private noncomputable def leaf105 : SignCertificate.Tree 30 := .leaf [(360,box13),(60,box16),(480,box649),(180,box650),(60,box651),(30,box652),(120,box653),(30,box654),(90,box655),(30,box656),(60,box657),(60,box658),(60,box659),(60,box660),(60,box661),(60,box662)] [] 420
private theorem checked105 : leaf105.checkCount tally 6 475020 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 29 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box663 : List (Fin 30) := [1,2,5,12,20,25,29]
private noncomputable def pos106 := box663 :: pos104
private noncomputable def neg106 := box663 :: seedNeg
private noncomputable def mask106 : Nat := unionDigits% 30 1 1 mask72 [2,6,11,15,17,19,22] [0,3,6,15,22,25,28] [2,3,9,11,15,23,29] [2,7,9,11,17,23,25] [5,7,8,10,12,16,23] [2,3,7,9,15,26,29] [1,3,9,16,18,20,27] [1,2,5,12,20,25,29]
private theorem cached106 : fullMask 1 box663 ||| mask104 = mask106 := by decide +kernel
private theorem eq106 : fullUnion 1 pos106 = mask106 := (congrArg (fun a => fullMask 1 box663 ||| a) eq104).trans cached106
private noncomputable def box664 : List (Fin 30) := [4,6,12,17,18,23,26]
private noncomputable def box665 : List (Fin 30) := [3,7,12,15,19,23,26]
private noncomputable def box666 : List (Fin 30) := [4,7,11,14,19,23,26]
private noncomputable def box667 : List (Fin 30) := [4,9,11,13,18,21,27]
private noncomputable def box668 : List (Fin 30) := [4,8,10,15,18,21,27]
private noncomputable def box669 : List (Fin 30) := [4,8,9,15,17,22,28]
private noncomputable def box670 : List (Fin 30) := [3,8,9,14,18,23,28]
private noncomputable def box671 : List (Fin 30) := [6,9,11,15,19,22,24]
private noncomputable def box672 : List (Fin 30) := [3,7,11,15,18,21,28]
private noncomputable def box673 : List (Fin 30) := [4,7,10,15,21,22,26]
private noncomputable def box674 : List (Fin 30) := [3,6,10,15,19,22,28]
private noncomputable def box675 : List (Fin 30) := [3,6,10,16,19,23,27]
private noncomputable def box676 : List (Fin 30) := [4,6,9,16,21,24,26]
private noncomputable def box677 : List (Fin 30) := [3,7,9,14,18,24,28]
private noncomputable def box678 : List (Fin 30) := [4,7,10,13,18,22,28]
private noncomputable def box679 : List (Fin 30) := [4,9,11,16,17,22,26]
private noncomputable def box680 : List (Fin 30) := [6,9,13,14,18,22,24]
private noncomputable def leaf107 : SignCertificate.Tree 30 := .leaf [(2280,box15),(870,box14),(3990,box663),(840,box16),(120,box664),(1110,box665),(1290,box666),(510,box667),(30,box668),(510,box669),(1170,box670),(120,box671),(900,box672),(540,box558),(450,box673),(330,box674),(300,box675),(390,box676),(180,box677),(60,box678),(630,box679),(480,box680)] [] 3990
private theorem checked107 : leaf107.checkCount tally 6 475020 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 29 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box681 : List (Fin 30) := [1,7,8,10,15,22,27]
private noncomputable def pos108 := box681 :: pos106
private noncomputable def neg108 := box681 :: seedNeg
private noncomputable def mask108 := fullMask 1 box681 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box681 ||| a) eq106
private noncomputable def box682 : List (Fin 30) := [2,6,11,14,18,23,29]
private noncomputable def box683 : List (Fin 30) := [2,4,11,18,19,24,29]
private noncomputable def box684 : List (Fin 30) := [4,5,12,17,20,23,26]
private noncomputable def box685 : List (Fin 30) := [3,9,13,17,18,22,25]
private noncomputable def box686 : List (Fin 30) := [4,9,12,13,17,24,26]
private noncomputable def box687 : List (Fin 30) := [4,10,13,14,17,21,26]
private noncomputable def box688 : List (Fin 30) := [3,4,13,14,19,24,29]
private noncomputable def box689 : List (Fin 30) := [3,4,14,16,17,25,29]
private noncomputable def box690 : List (Fin 30) := [3,4,11,14,18,26,29]
private noncomputable def box691 : List (Fin 30) := [3,5,14,17,19,25,26]
private noncomputable def box692 : List (Fin 30) := [2,11,13,17,19,23,25]
private noncomputable def box693 : List (Fin 30) := [2,9,13,16,20,24,25]
private noncomputable def box694 : List (Fin 30) := [4,6,14,16,18,22,26]
private noncomputable def box695 : List (Fin 30) := [3,6,12,16,20,23,26]
private noncomputable def box696 : List (Fin 30) := [4,6,12,16,20,23,25]
private noncomputable def box697 : List (Fin 30) := [3,6,11,16,20,24,26]
private noncomputable def leaf109 : SignCertificate.Tree 30 := .leaf [(960,box682),(1290,box683),(150,box14),(2130,box16),(1710,box13),(90,box684),(4170,box681),(270,box685),(120,box686),(150,box687),(480,box688),(270,box689),(810,box690),(60,box691),(30,box692),(1530,box693),(660,box694),(1530,box695),(120,box696),(570,box697)] [] 3990
private theorem checked109 : leaf109.checkCount tally 6 475020 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 29 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box698 : List (Fin 30) := [3,4,7,11,17,19,29]
private noncomputable def pos110 := box698 :: pos108
private noncomputable def neg110 := box698 :: seedNeg
private noncomputable def mask110 := fullMask 1 box698 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box698 ||| a) eq108
private noncomputable def box699 : List (Fin 30) := [2,9,12,18,19,22,26]
private noncomputable def box700 : List (Fin 30) := [2,9,11,15,20,24,26]
private noncomputable def box701 : List (Fin 30) := [2,6,12,16,23,24,26]
private noncomputable def box702 : List (Fin 30) := [2,10,14,15,18,24,26]
private noncomputable def box703 : List (Fin 30) := [6,8,10,12,20,23,26]
private noncomputable def box704 : List (Fin 30) := [5,10,12,15,21,22,23]
private noncomputable def box705 : List (Fin 30) := [8,10,12,15,18,22,23]
private noncomputable def box706 : List (Fin 30) := [2,7,12,16,22,23,26]
private noncomputable def box707 : List (Fin 30) := [2,10,12,15,23,24,25]
private noncomputable def box708 : List (Fin 30) := [2,9,15,16,18,23,26]
private noncomputable def leaf111 : SignCertificate.Tree 30 := .leaf [(1260,box698),(1110,box13),(60,box16),(540,box15),(810,box14),(180,box699),(60,box700),(300,box701),(210,box702),(150,box703),(90,box704),(120,box705),(150,box706),(150,box707),(210,box708)] [] 1260
private theorem checked111 : leaf111.checkCount tally 6 475020 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 29 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box709 : List (Fin 30) := [1,6,12,15,18,20,23]
private noncomputable def pos112 := box709 :: pos110
private noncomputable def neg112 := box709 :: seedNeg
private noncomputable def mask112 := fullMask 1 box709 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box709 ||| a) eq110
private noncomputable def box710 : List (Fin 30) := [2,6,9,14,21,24,28]
private noncomputable def box711 : List (Fin 30) := [4,5,9,13,18,24,29]
private noncomputable def box712 : List (Fin 30) := [3,4,11,14,22,23,29]
private noncomputable def box713 : List (Fin 30) := [3,5,8,14,18,26,29]
private noncomputable def box714 : List (Fin 30) := [2,5,8,13,21,26,29]
private noncomputable def box715 : List (Fin 30) := [4,7,11,14,17,22,27]
private noncomputable def box716 : List (Fin 30) := [4,7,10,14,16,22,28]
private noncomputable def box717 : List (Fin 30) := [2,4,11,17,19,26,28]
private noncomputable def box718 : List (Fin 30) := [4,7,9,11,17,26,29]
private noncomputable def box719 : List (Fin 30) := [2,3,10,17,22,26,29]
private noncomputable def box720 : List (Fin 30) := [2,4,11,15,19,25,29]
private noncomputable def box721 : List (Fin 30) := [3,7,11,14,19,22,27]
private noncomputable def box722 : List (Fin 30) := [3,4,9,15,19,26,29]
private noncomputable def box723 : List (Fin 30) := [3,7,10,16,19,24,26]
private noncomputable def box724 : List (Fin 30) := [4,9,10,14,18,22,26]
private noncomputable def box725 : List (Fin 30) := [2,4,9,13,24,26,29]
private noncomputable def leaf113 : SignCertificate.Tree 30 := .leaf [(30,box710),(30,box711),(510,box15),(1080,box709),(120,box712),(30,box713),(90,box714),(900,box13),(120,box715),(90,box716),(30,box717),(180,box718),(210,box719),(150,box720),(420,box721),(90,box722),(180,box723),(90,box724),(150,box725)] [] 1050
private theorem checked113 : leaf113.checkCount tally 6 475020 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 29 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box726 : List (Fin 30) := [1,3,9,14,17,22,29]
private noncomputable def pos114 := box726 :: pos112
private noncomputable def neg114 := box726 :: seedNeg
private noncomputable def mask114 := fullMask 1 box726 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box726 ||| a) eq112
private noncomputable def box727 : List (Fin 30) := [5,7,11,12,19,25,26]
private noncomputable def box728 : List (Fin 30) := [3,7,10,18,20,24,25]
private noncomputable def box729 : List (Fin 30) := [4,7,10,13,20,23,26]
private noncomputable def box730 : List (Fin 30) := [2,7,10,16,22,25,26]
private noncomputable def box731 : List (Fin 30) := [2,8,10,16,20,25,26]
private noncomputable def box732 : List (Fin 30) := [2,8,11,15,18,24,27]
private noncomputable def box733 : List (Fin 30) := [2,7,11,15,18,25,27]
private noncomputable def box734 : List (Fin 30) := [4,6,11,13,18,23,27]
private noncomputable def box735 : List (Fin 30) := [5,6,11,13,20,23,26]
private noncomputable def box736 : List (Fin 30) := [4,6,11,16,19,24,25]
private noncomputable def box737 : List (Fin 30) := [5,6,11,16,19,23,25]
private noncomputable def box738 : List (Fin 30) := [2,6,10,15,21,24,27]
private noncomputable def box739 : List (Fin 30) := [6,7,12,15,18,20,26]
private noncomputable def box740 : List (Fin 30) := [2,6,10,14,19,24,28]
private noncomputable def box741 : List (Fin 30) := [4,6,8,12,24,26,27]
private noncomputable def box742 : List (Fin 30) := [2,6,11,18,19,23,27]
private noncomputable def box743 : List (Fin 30) := [2,6,12,16,18,25,27]
private noncomputable def box744 : List (Fin 30) := [2,7,11,14,20,24,27]
private noncomputable def box745 : List (Fin 30) := [2,8,12,15,20,23,26]
private noncomputable def leaf115 : SignCertificate.Tree 30 := .leaf [(13860,box726),(6960,box16),(1020,box727),(1110,box728),(6090,box729),(120,box730),(780,box731),(1920,box15),(720,box359),(2610,box732),(1770,box733),(2550,box734),(240,box735),(2430,box736),(660,box737),(1920,box738),(4980,box13),(2040,box739),(1920,box740),(960,box741),(870,box742),(270,box743),(990,box744),(2610,box745)] [] 13860
private theorem checked115 : leaf115.checkCount tally 6 475020 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 29 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box746 : List (Fin 30) := [1,9,12,14,16,18,24]
private noncomputable def pos116 := box746 :: pos114
private noncomputable def neg116 := box746 :: seedNeg
private noncomputable def mask116 := fullMask 1 box746 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box746 ||| a) eq114
private noncomputable def box747 : List (Fin 30) := [2,4,11,17,20,23,29]
private noncomputable def box748 : List (Fin 30) := [4,6,11,15,18,21,27]
private noncomputable def box749 : List (Fin 30) := [4,6,7,15,21,26,27]
private noncomputable def box750 : List (Fin 30) := [4,7,9,11,22,25,27]
private noncomputable def box751 : List (Fin 30) := [2,3,11,15,22,26,29]
private noncomputable def box752 : List (Fin 30) := [3,7,10,15,20,23,26]
private noncomputable def box753 : List (Fin 30) := [2,6,7,16,19,26,29]
private noncomputable def box754 : List (Fin 30) := [2,6,7,15,19,27,29]
private noncomputable def box755 : List (Fin 30) := [3,6,10,16,19,22,27]
private noncomputable def leaf117 : SignCertificate.Tree 30 := .leaf [(120,box747),(210,box13),(210,box746),(30,box748),(30,box749),(30,box750),(30,box751),(90,box752),(30,box753),(30,box754),(90,box755)] [] 210
private theorem checked117 : leaf117.checkCount tally 6 475020 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 29 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box756 : List (Fin 30) := [3,4,10,13,16,22,26]
private noncomputable def pos118 := box756 :: pos116
private noncomputable def neg118 := box756 :: seedNeg
private noncomputable def mask118 := fullMask 1 box756 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box756 ||| a) eq116
private noncomputable def box757 : List (Fin 30) := [1,7,9,15,20,24,29]
private noncomputable def box758 : List (Fin 30) := [6,7,11,14,17,23,25]
private noncomputable def box759 : List (Fin 30) := [2,6,9,17,20,24,27]
private noncomputable def box760 : List (Fin 30) := [2,6,10,14,18,23,29]
private noncomputable def box761 : List (Fin 30) := [1,6,11,15,20,23,29]
private noncomputable def box762 : List (Fin 30) := [1,7,12,18,19,24,27]
private noncomputable def box763 : List (Fin 30) := [2,8,11,15,18,23,27]
private noncomputable def box764 : List (Fin 30) := [1,7,9,14,20,25,29]
private noncomputable def box765 : List (Fin 30) := [6,8,9,14,19,23,25]
private noncomputable def leaf119 : SignCertificate.Tree 30 := .leaf [(120,box16),(90,box13),(210,box756),(90,box757),(30,box758),(60,box759),(30,box760),(30,box172),(30,box761),(60,box762),(90,box763),(30,box764),(30,box765)] [] 210
private theorem checked119 : leaf119.checkCount tally 6 475020 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 29 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box766 : List (Fin 30) := [1,6,8,13,16,25,26]
private noncomputable def pos120 := box766 :: pos118
private noncomputable def neg120 := box766 :: seedNeg
private noncomputable def mask120 := fullMask 1 box766 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box766 ||| a) eq118
private noncomputable def box767 : List (Fin 30) := [4,10,11,15,18,22,24]
private noncomputable def box768 : List (Fin 30) := [3,4,11,14,19,24,29]
private noncomputable def box769 : List (Fin 30) := [2,7,9,12,21,23,29]
private noncomputable def box770 : List (Fin 30) := [2,7,11,15,18,24,27]
private noncomputable def box771 : List (Fin 30) := [3,5,11,15,19,23,27]
private noncomputable def box772 : List (Fin 30) := [2,4,9,18,22,24,28]
private noncomputable def box773 : List (Fin 30) := [3,7,9,15,20,22,27]
private noncomputable def box774 : List (Fin 30) := [2,7,9,15,20,24,27]
private noncomputable def box775 : List (Fin 30) := [3,5,10,15,18,23,28]
private noncomputable def box776 : List (Fin 30) := [2,8,11,14,20,22,27]
private noncomputable def box777 : List (Fin 30) := [2,4,10,17,20,23,29]
private noncomputable def box778 : List (Fin 30) := [3,7,11,14,18,22,27]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(90,box14),(420,box766),(270,box16),(120,box767),(150,box768),(150,box769),(30,box770),(30,box771),(30,box772),(90,box773),(30,box774),(60,box15),(120,box775),(60,box776),(120,box777),(30,box778)] [] 420
private theorem checked121 : leaf121.checkCount tally 6 475020 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box779 : List (Fin 30) := [4,7,9,12,15,19,25]
private noncomputable def pos122 := box779 :: pos120
private noncomputable def neg122 := box779 :: seedNeg
private noncomputable def mask122 : Nat := unionDigits% 30 1 1 mask106 [1,7,8,10,15,22,27] [3,4,7,11,17,19,29] [1,6,12,15,18,20,23] [1,3,9,14,17,22,29] [1,9,12,14,16,18,24] [3,4,10,13,16,22,26] [1,6,8,13,16,25,26] [4,7,9,12,15,19,25]
private theorem cached122 : fullMask 1 box779 ||| mask120 = mask122 := by decide +kernel
private theorem eq122 : fullUnion 1 pos122 = mask122 := (congrArg (fun a => fullMask 1 box779 ||| a) eq120).trans cached122
private noncomputable def box780 : List (Fin 30) := [2,5,7,18,22,24,28]
private noncomputable def box781 : List (Fin 30) := [1,5,9,15,22,24,29]
private noncomputable def box782 : List (Fin 30) := [2,3,10,18,23,25,28]
private noncomputable def box783 : List (Fin 30) := [2,3,13,17,21,23,29]
private noncomputable def box784 : List (Fin 30) := [3,9,11,14,18,22,26]
private noncomputable def box785 : List (Fin 30) := [3,6,11,14,18,20,29]
private noncomputable def box786 : List (Fin 30) := [1,6,13,17,20,23,27]
private noncomputable def box787 : List (Fin 30) := [3,6,10,14,18,22,28]
private noncomputable def box788 : List (Fin 30) := [3,6,12,16,18,23,26]
private noncomputable def box789 : List (Fin 30) := [2,5,10,14,19,23,29]
private noncomputable def box790 : List (Fin 30) := [2,8,11,14,22,23,26]
private noncomputable def box791 : List (Fin 30) := [2,6,11,15,23,24,26]
private noncomputable def box792 : List (Fin 30) := [2,6,11,18,20,23,26]
private noncomputable def box793 : List (Fin 30) := [1,4,11,16,21,24,29]
private noncomputable def box794 : List (Fin 30) := [3,5,11,15,21,24,26]
private noncomputable def box795 : List (Fin 30) := [3,5,11,17,18,23,27]
private noncomputable def box796 : List (Fin 30) := [1,3,11,17,21,26,29]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(480,box780),(420,box781),(930,box13),(1710,box15),(2670,box779),(630,box782),(450,box783),(60,box784),(630,box785),(150,box786),(330,box787),(180,box788),(1140,box14),(360,box789),(510,box790),(30,box791),(570,box792),(120,box760),(480,box793),(30,box794),(780,box16),(150,box795),(690,box796)] [] 3150
private theorem checked123 : leaf123.checkCount tally 6 475020 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box797 : List (Fin 30) := [1,5,8,11,17,25,29]
private noncomputable def pos124 := box797 :: pos122
private noncomputable def neg124 := box797 :: seedNeg
private noncomputable def mask124 := fullMask 1 box797 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box797 ||| a) eq122
private noncomputable def box798 : List (Fin 30) := [2,4,10,16,20,24,28]
private noncomputable def box799 : List (Fin 30) := [2,7,13,15,17,23,27]
private noncomputable def box800 : List (Fin 30) := [3,7,10,13,18,23,27]
private noncomputable def box801 : List (Fin 30) := [2,4,12,15,18,26,28]
private noncomputable def box802 : List (Fin 30) := [2,4,9,17,22,23,28]
private noncomputable def box803 : List (Fin 30) := [4,7,9,16,18,23,26]
private noncomputable def box804 : List (Fin 30) := [3,9,11,15,19,23,24]
private noncomputable def box805 : List (Fin 30) := [3,10,12,15,19,21,24]
private noncomputable def box806 : List (Fin 30) := [3,9,12,15,17,21,26]
private noncomputable def box807 : List (Fin 30) := [3,7,10,14,19,23,26]
private noncomputable def box808 : List (Fin 30) := [2,7,11,15,19,24,26]
private noncomputable def box809 : List (Fin 30) := [2,4,9,16,21,24,28]
private noncomputable def box810 : List (Fin 30) := [2,7,10,15,18,22,28]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(90,box798),(420,box797),(330,box14),(30,box799),(60,box800),(30,box801),(60,box802),(120,box803),(90,box16),(30,box804),(120,box805),(90,box806),(120,box807),(60,box808),(120,box809),(30,box810)] [] 420
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box811 : List (Fin 30) := [3,9,10,12,20,22,25]
private noncomputable def pos126 := box811 :: pos124
private noncomputable def neg126 := box811 :: seedNeg
private noncomputable def mask126 := fullMask 1 box811 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box811 ||| a) eq124
private noncomputable def box812 : List (Fin 30) := [1,4,9,17,20,24,29]
private noncomputable def box813 : List (Fin 30) := [4,6,9,14,18,24,26]
private noncomputable def box814 : List (Fin 30) := [2,6,11,14,18,23,27]
private noncomputable def box815 : List (Fin 30) := [2,7,10,15,18,22,27]
private noncomputable def box816 : List (Fin 30) := [2,5,12,16,19,23,26]
private noncomputable def box817 : List (Fin 30) := [4,7,12,15,18,20,25]
private noncomputable def box818 : List (Fin 30) := [1,7,11,15,19,23,27]
private noncomputable def box819 : List (Fin 30) := [4,7,11,14,16,22,26]
private noncomputable def box820 : List (Fin 30) := [3,8,10,14,16,20,28]
private noncomputable def box821 : List (Fin 30) := [3,6,12,16,18,22,25]
private noncomputable def box822 : List (Fin 30) := [2,6,12,15,19,23,26]
private noncomputable def box823 : List (Fin 30) := [3,7,10,14,17,19,29]
private noncomputable def box824 : List (Fin 30) := [3,6,8,14,19,23,27]
private noncomputable def box825 : List (Fin 30) := [3,7,9,14,16,21,29]
private noncomputable def box826 : List (Fin 30) := [3,8,10,13,18,23,26]
private noncomputable def box827 : List (Fin 30) := [2,4,10,13,18,26,29]
private noncomputable def box828 : List (Fin 30) := [3,7,11,15,17,22,26]
private noncomputable def box829 : List (Fin 30) := [1,7,10,13,18,24,29]
private noncomputable def box830 : List (Fin 30) := [3,6,9,15,17,24,27]
private noncomputable def box831 : List (Fin 30) := [3,4,10,16,19,24,27]
private noncomputable def box832 : List (Fin 30) := [4,7,10,13,16,19,29]
private noncomputable def box833 : List (Fin 30) := [3,4,9,15,19,24,28]
private noncomputable def box834 : List (Fin 30) := [1,4,10,15,20,25,29]
private noncomputable def box835 : List (Fin 30) := [2,4,8,15,19,25,29]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(11940,box13),(2490,box14),(11430,box812),(1470,box813),(9720,box814),(2730,box815),(1740,box816),(8790,box16),(60,box817),(2010,box818),(4530,box819),(1590,box820),(810,box821),(5700,box811),(5370,box822),(300,box823),(2550,box15),(630,box824),(1740,box825),(3000,box826),(150,box827),(6210,box828),(4530,box829),(1980,box830),(360,box831),(360,box832),(150,box833),(1200,box834),(2760,box835)] [] 22470
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box836 : List (Fin 30) := [1,5,9,15,20,24,26]
private noncomputable def box837 : List (Fin 30) := [1,5,9,13,18,23,29]
private noncomputable def box838 : List (Fin 30) := [2,5,8,17,21,23,24]
private noncomputable def box839 : List (Fin 30) := [0,5,12,14,19,23,28]
private noncomputable def box840 : List (Fin 30) := [0,5,13,14,18,26,27]
private noncomputable def box841 : List (Fin 30) := [1,2,4,21,22,26,29]
private noncomputable def box842 : List (Fin 30) := [1,3,4,13,24,27,29]
private noncomputable def box843 : List (Fin 30) := [3,4,11,12,18,20,29]
private noncomputable def box844 : List (Fin 30) := [2,3,4,16,23,25,29]
private noncomputable def box845 : List (Fin 30) := [8,9,10,11,16,17,26]
private noncomputable def box846 : List (Fin 30) := [8,9,10,11,16,18,25]
private noncomputable def box847 : List (Fin 30) := [6,7,10,11,16,17,27]
private noncomputable def box848 : List (Fin 30) := [8,10,12,14,17,18,19]
private noncomputable def leaf128 : SignCertificate.Tree 30 := .leaf [(3390,box836),(30,box837),(1020,box838),(1770,box839),(720,box16),(240,box840),(480,box841),(360,box842),(1620,box843),(240,box844),(90,box845),(120,box846),(900,box847),(720,box848)] [] 2730
private theorem checked128 : leaf128.checkCount tally 6 475020 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 seedNeg := SignCertificate.splitExcludes box811 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 seedNeg := SignCertificate.splitExcludes box797 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos120 seedNeg := SignCertificate.splitExcludes box779 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 29 6 pos118 seedNeg := SignCertificate.splitExcludes box766 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 29 6 pos116 seedNeg := SignCertificate.splitExcludes box756 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 29 6 pos114 seedNeg := SignCertificate.splitExcludes box746 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 29 6 pos112 seedNeg := SignCertificate.splitExcludes box726 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 29 6 pos110 seedNeg := SignCertificate.splitExcludes box709 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 29 6 pos108 seedNeg := SignCertificate.splitExcludes box698 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 29 6 pos106 seedNeg := SignCertificate.splitExcludes box681 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 29 6 pos104 seedNeg := SignCertificate.splitExcludes box663 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 29 6 pos102 seedNeg := SignCertificate.splitExcludes box649 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 29 6 pos100 seedNeg := SignCertificate.splitExcludes box642 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 29 6 pos98 seedNeg := SignCertificate.splitExcludes box633 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 29 6 pos96 seedNeg := SignCertificate.splitExcludes box623 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 29 6 pos76 seedNeg := SignCertificate.splitExcludes box609 (by decide) ok98 ok97
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 seedNeg := SignCertificate.splitExcludes box456 (by decide) ok96 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 seedNeg := SignCertificate.splitExcludes box447 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 seedNeg := SignCertificate.splitExcludes box440 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 seedNeg := SignCertificate.splitExcludes box433 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos8 seedNeg := SignCertificate.splitExcludes box429 (by decide) ok70 ok69
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 seedNeg := SignCertificate.splitExcludes box40 (by decide) ok68 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos4 seedNeg := SignCertificate.splitExcludes box36 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 29 6 pos2 seedNeg := SignCertificate.splitExcludes box30 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box22 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok2 ok1

theorem region4 : SignCertificate.Excludes 29 6 [[3,4,7,12,18,21,25],[1,5,10,13,17,19,24],[3,5,7,11,18,19,21],[1,4,7,14,18,22,26],[2,6,8,11,15,22,25],[0,3,6,13,19,23,29],[1,6,8,11,17,23,25],[2,4,8,11,15,23,25],[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [[0,5,8,13,21,25,28],[0,6,13,14,20,22,27],[0,8,10,16,17,24,27],[0,5,12,16,19,21,28]] := ok0

end MMSConjecture.N30K7
