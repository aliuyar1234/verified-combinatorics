import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00008
import MMSConjecture.Certificates.N30K7.Part00012
import MMSConjecture.Certificates.N30K7.Part00013
import MMSConjecture.Certificates.N30K7.Part00018
import MMSConjecture.Certificates.N30K7.Part00020
import MMSConjecture.Certificates.N30K7.Part00023
import MMSConjecture.Certificates.N30K7.Part00032

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def box1 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def box2 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def box3 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def box4 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def seedPos : List (List (Fin 30)) := [box0,box1,box2,box3,box4]
private noncomputable def seedNeg : List (List (Fin 30)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask [0,4,7,12,16,21,27] [0,3,8,13,19,22,25] [1,4,7,10,14,17,20] [0,6,9,12,17,20,24] [0,4,11,16,20,24,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box5 : List (Fin 30) := [0,5,12,16,19,21,28]
private noncomputable def pos0 := box5 :: seedPos
private noncomputable def neg0 := box5 :: seedNeg
private noncomputable def mask0 := fullMask 1 box5 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box5 ||| a) seedEq
private noncomputable def box6 : List (Fin 30) := [2,4,8,11,15,23,25]
private noncomputable def pos1 := box6 :: seedPos
private noncomputable def neg1 := box6 :: neg0
private noncomputable def mask1 := fullMask 1 box6 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box6 ||| a) seedEq
private noncomputable def box7 : List (Fin 30) := [1,8,10,16,23,26,29]
private noncomputable def leaf2 : SignCertificate.Tree 30 := .leaf [(390,box5),(480,box6),(30,box7)] [] 210
private theorem checked2 : leaf2.checkCount tally 6 475020 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 29 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box8 : List (Fin 30) := [1,6,8,11,17,23,25]
private noncomputable def pos3 := box8 :: pos1
private noncomputable def neg3 := box8 :: neg0
private noncomputable def mask3 := fullMask 1 box8 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box8 ||| a) eq1
private noncomputable def box9 : List (Fin 30) := [3,8,10,15,18,22,29]
private noncomputable def box10 : List (Fin 30) := [3,4,13,15,20,27,29]
private noncomputable def box11 : List (Fin 30) := [4,10,14,15,21,22,26]
private noncomputable def box12 : List (Fin 30) := [3,4,10,17,21,27,29]
private noncomputable def box13 : List (Fin 30) := [4,9,13,14,19,22,27]
private noncomputable def leaf4 : SignCertificate.Tree 30 := .leaf [(420,box8),(210,box5),(60,box9),(120,box10),(30,box11),(30,box12),(30,box13)] [] 210
private theorem checked4 : leaf4.checkCount tally 6 475020 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 29 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box14 : List (Fin 30) := [0,3,6,13,19,23,29]
private noncomputable def pos5 := box14 :: pos3
private noncomputable def neg5 := box14 :: neg0
private noncomputable def mask5 := fullMask 1 box14 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box14 ||| a) eq3
private noncomputable def box15 : List (Fin 30) := [4,7,9,12,15,18,24]
private noncomputable def pos6 := box15 :: pos3
private noncomputable def neg6 := box15 :: neg5
private noncomputable def mask6 := fullMask 1 box15 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box15 ||| a) eq3
private noncomputable def box16 : List (Fin 30) := [2,9,11,16,21,26,27]
private noncomputable def box17 : List (Fin 30) := [2,7,11,18,22,26,27]
private noncomputable def box18 : List (Fin 30) := [1,8,10,21,25,26,28]
private noncomputable def box19 : List (Fin 30) := [2,8,11,16,24,25,27]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box15),(180,box5),(120,box16),(60,box17),(30,box18),(30,box19)] [] 210
private theorem checked7 : leaf7.checkCount tally 6 475020 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box20 : List (Fin 30) := [1,2,5,10,20,22,28]
private noncomputable def pos8 := box20 :: pos6
private noncomputable def neg8 := box20 :: neg5
private noncomputable def mask8 := fullMask 1 box20 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box20 ||| a) eq6
private noncomputable def box21 : List (Fin 30) := [7,8,11,16,18,25,26]
private noncomputable def box22 : List (Fin 30) := [6,9,14,15,17,25,26]
private noncomputable def box23 : List (Fin 30) := [4,9,12,14,17,25,27]
private noncomputable def box24 : List (Fin 30) := [6,9,12,16,21,23,25]
private noncomputable def box25 : List (Fin 30) := [8,12,14,15,18,24,25]
private noncomputable def box26 : List (Fin 30) := [4,8,12,15,21,24,26]
private noncomputable def box27 : List (Fin 30) := [5,8,11,16,17,24,27]
private noncomputable def box28 : List (Fin 30) := [4,9,11,15,18,23,27]
private noncomputable def box29 : List (Fin 30) := [4,9,14,17,18,21,27]
private noncomputable def box30 : List (Fin 30) := [6,11,14,16,18,21,26]
private noncomputable def leaf9 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box20),(30,box21),(30,box22),(90,box23),(30,box24),(30,box25),(60,box26),(60,box27),(30,box28),(30,box29),(90,box30)] [] 210
private theorem checked9 : leaf9.checkCount tally 6 475020 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box31 : List (Fin 30) := [1,5,8,10,14,21,28]
private noncomputable def pos10 := box31 :: pos8
private noncomputable def neg10 := box31 :: neg5
private noncomputable def mask10 := fullMask 1 box31 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box31 ||| a) eq8
private noncomputable def box32 : List (Fin 30) := [6,9,14,17,18,24,25]
private noncomputable def box33 : List (Fin 30) := [4,12,15,17,20,22,25]
private noncomputable def box34 : List (Fin 30) := [4,7,12,17,19,25,26]
private noncomputable def box35 : List (Fin 30) := [4,9,11,16,17,24,27]
private noncomputable def box36 : List (Fin 30) := [2,9,14,18,20,25,26]
private noncomputable def box37 : List (Fin 30) := [2,7,12,16,22,24,27]
private noncomputable def box38 : List (Fin 30) := [4,10,11,16,18,22,27]
private noncomputable def box39 : List (Fin 30) := [7,9,12,15,18,22,26]
private noncomputable def box40 : List (Fin 30) := [2,11,15,17,20,24,26]
private noncomputable def leaf11 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box31),(30,box32),(30,box33),(60,box34),(60,box35),(90,box36),(90,box37),(60,box38),(30,box39),(30,box40)] [] 210
private theorem checked11 : leaf11.checkCount tally 6 475020 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 29 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box41 : List (Fin 30) := [2,7,10,14,17,22,25]
private noncomputable def pos12 := box41 :: pos10
private noncomputable def neg12 := box41 :: neg5
private noncomputable def mask12 := fullMask 1 box41 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box41 ||| a) eq10
private noncomputable def box42 : List (Fin 30) := [4,8,9,15,20,25,27]
private noncomputable def box43 : List (Fin 30) := [1,9,12,18,23,26,27]
private noncomputable def box44 : List (Fin 30) := [5,7,9,12,21,26,28]
private noncomputable def box45 : List (Fin 30) := [1,9,11,16,21,26,28]
private noncomputable def leaf13 : SignCertificate.Tree 30 := .leaf [(210,box14),(60,box42),(150,box5),(390,box41),(30,box43),(30,box44),(30,box45)] [] 210
private theorem checked13 : leaf13.checkCount tally 6 475020 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 29 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box46 : List (Fin 30) := [2,4,8,12,15,24,27]
private noncomputable def pos14 := box46 :: pos12
private noncomputable def neg14 := box46 :: neg5
private noncomputable def mask14 := fullMask 1 box46 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box46 ||| a) eq12
private noncomputable def box47 : List (Fin 30) := [5,9,10,14,21,25,26]
private noncomputable def box48 : List (Fin 30) := [4,9,10,15,21,25,26]
private noncomputable def box49 : List (Fin 30) := [7,9,11,17,18,22,26]
private noncomputable def box50 : List (Fin 30) := [7,10,12,16,18,24,25]
private noncomputable def box51 : List (Fin 30) := [1,8,10,17,22,25,28]
private noncomputable def box52 : List (Fin 30) := [7,10,11,15,20,24,25]
private noncomputable def leaf15 : SignCertificate.Tree 30 := .leaf [(420,box14),(60,box47),(30,box48),(420,box46),(330,box5),(330,box49),(30,box50),(90,box51),(90,box52)] [] 420
private theorem checked15 : leaf15.checkCount tally 6 475020 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 29 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box53 : List (Fin 30) := [1,4,9,11,18,24,27]
private noncomputable def pos16 := box53 :: pos14
private noncomputable def neg16 := box53 :: neg5
private noncomputable def mask16 : Nat := unionDigits% 30 1 1 seedMask [2,4,8,11,15,23,25] [1,6,8,11,17,23,25] [4,7,9,12,15,18,24] [1,2,5,10,20,22,28] [1,5,8,10,14,21,28] [2,7,10,14,17,22,25] [2,4,8,12,15,24,27] [1,4,9,11,18,24,27]
private theorem cached16 : fullMask 1 box53 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box53 ||| a) eq14).trans cached16
private noncomputable def box54 : List (Fin 30) := [2,7,15,17,22,25,26]
private noncomputable def box55 : List (Fin 30) := [6,7,12,16,17,21,28]
private noncomputable def box56 : List (Fin 30) := [6,8,13,16,17,23,26]
private noncomputable def box57 : List (Fin 30) := [5,7,10,16,20,25,26]
private noncomputable def box58 : List (Fin 30) := [8,10,14,15,17,21,26]
private noncomputable def box59 : List (Fin 30) := [7,8,14,15,20,22,25]
private noncomputable def leaf17 : SignCertificate.Tree 30 := .leaf [(210,box14),(270,box53),(30,box54),(30,box55),(120,box5),(30,box56),(30,box57),(120,box58),(60,box59)] [] 210
private theorem checked17 : leaf17.checkCount tally 6 475020 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 29 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box60 : List (Fin 30) := [1,3,6,8,11,24,29]
private noncomputable def pos18 := box60 :: pos16
private noncomputable def neg18 := box60 :: neg5
private noncomputable def mask18 := fullMask 1 box60 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box60 ||| a) eq16
private noncomputable def box61 : List (Fin 30) := [2,8,10,16,22,25,27]
private noncomputable def box62 : List (Fin 30) := [4,7,10,17,21,24,26]
private noncomputable def box63 : List (Fin 30) := [4,7,13,15,20,23,26]
private noncomputable def box64 : List (Fin 30) := [2,10,13,17,20,24,26]
private noncomputable def box65 : List (Fin 30) := [2,10,14,18,20,23,26]
private noncomputable def box66 : List (Fin 30) := [6,10,13,17,18,21,25]
private noncomputable def box67 : List (Fin 30) := [4,10,14,17,18,23,25]
private noncomputable def box68 : List (Fin 30) := [4,9,10,14,18,25,27]
private noncomputable def box69 : List (Fin 30) := [2,9,14,17,20,22,27]
private noncomputable def box70 : List (Fin 30) := [4,7,12,15,18,23,27]
private noncomputable def box71 : List (Fin 30) := [6,8,12,15,18,22,26]
private noncomputable def box72 : List (Fin 30) := [6,9,10,15,19,23,26]
private noncomputable def box73 : List (Fin 30) := [2,9,14,15,22,25,26]
private noncomputable def leaf19 : SignCertificate.Tree 30 := .leaf [(60,box61),(420,box60),(420,box5),(30,box62),(120,box63),(60,box64),(60,box65),(60,box66),(60,box67),(60,box68),(150,box69),(150,box70),(30,box71),(30,box72),(90,box73)] [] 420
private theorem checked19 : leaf19.checkCount tally 6 475020 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 29 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box74 : List (Fin 30) := [1,5,7,10,14,25,28]
private noncomputable def pos20 := box74 :: pos18
private noncomputable def neg20 := box74 :: neg5
private noncomputable def mask20 := fullMask 1 box74 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box74 ||| a) eq18
private noncomputable def box75 : List (Fin 30) := [2,10,13,18,20,23,26]
private noncomputable def box76 : List (Fin 30) := [4,9,15,16,18,21,26]
private noncomputable def box77 : List (Fin 30) := [2,9,13,16,21,24,26]
private noncomputable def box78 : List (Fin 30) := [8,10,12,18,20,21,24]
private noncomputable def box79 : List (Fin 30) := [2,9,12,15,20,24,27]
private noncomputable def box80 : List (Fin 30) := [4,9,11,17,18,21,27]
private noncomputable def box81 : List (Fin 30) := [2,8,12,18,22,24,26]
private noncomputable def box82 : List (Fin 30) := [2,8,15,17,20,22,27]
private noncomputable def box83 : List (Fin 30) := [8,10,14,16,18,22,24]
private noncomputable def box84 : List (Fin 30) := [2,10,12,17,21,22,27]
private noncomputable def box85 : List (Fin 30) := [2,10,11,15,21,24,27]
private noncomputable def box86 : List (Fin 30) := [4,11,15,17,20,22,24]
private noncomputable def box87 : List (Fin 30) := [8,10,12,15,17,21,26]
private noncomputable def box88 : List (Fin 30) := [5,9,11,16,18,22,26]
private noncomputable def box89 : List (Fin 30) := [4,8,12,15,20,22,26]
private noncomputable def leaf21 : SignCertificate.Tree 30 := .leaf [(2940,box74),(2940,box14),(60,box75),(750,box76),(240,box77),(120,box78),(870,box79),(1050,box80),(750,box81),(750,box82),(180,box83),(90,box84),(180,box85),(540,box86),(510,box87),(30,box88),(600,box89)] [] 2940
private theorem checked21 : leaf21.checkCount tally 6 475020 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 29 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box90 : List (Fin 30) := [1,5,8,12,20,21,27]
private noncomputable def pos22 := box90 :: pos20
private noncomputable def neg22 := box90 :: neg5
private noncomputable def mask22 := fullMask 1 box90 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box90 ||| a) eq20
private noncomputable def box91 : List (Fin 30) := [7,10,13,16,17,22,25]
private noncomputable def box92 : List (Fin 30) := [4,9,11,15,18,24,26]
private noncomputable def box93 : List (Fin 30) := [2,8,13,15,17,25,28]
private noncomputable def box94 : List (Fin 30) := [2,7,13,17,22,25,26]
private noncomputable def box95 : List (Fin 30) := [2,7,11,16,18,25,28]
private noncomputable def box96 : List (Fin 30) := [4,7,10,14,17,25,28]
private noncomputable def box97 : List (Fin 30) := [4,9,13,15,17,24,26]
private noncomputable def leaf23 : SignCertificate.Tree 30 := .leaf [(420,box14),(120,box91),(570,box90),(330,box92),(150,box93),(30,box94),(90,box95),(30,box96),(60,box97)] [] 420
private theorem checked23 : leaf23.checkCount tally 6 475020 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 29 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box98 : List (Fin 30) := [1,2,7,12,20,25,28]
private noncomputable def pos24 := box98 :: pos22
private noncomputable def neg24 := box98 :: neg5
private noncomputable def mask24 := fullMask 1 box98 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box98 ||| a) eq22
private noncomputable def box99 : List (Fin 30) := [4,7,12,16,18,22,27]
private noncomputable def box100 : List (Fin 30) := [5,9,11,14,16,24,27]
private noncomputable def box101 : List (Fin 30) := [5,7,11,15,17,24,27]
private noncomputable def box102 : List (Fin 30) := [5,10,11,15,17,21,27]
private noncomputable def box103 : List (Fin 30) := [5,9,11,16,17,23,26]
private noncomputable def box104 : List (Fin 30) := [4,10,14,17,20,22,24]
private noncomputable def box105 : List (Fin 30) := [4,9,12,15,18,22,26]
private noncomputable def box106 : List (Fin 30) := [4,8,10,15,20,22,27]
private noncomputable def box107 : List (Fin 30) := [7,8,11,17,18,21,26]
private noncomputable def box108 : List (Fin 30) := [5,9,10,16,18,24,26]
private noncomputable def box109 : List (Fin 30) := [8,10,14,16,18,21,24]
private noncomputable def leaf25 : SignCertificate.Tree 30 := .leaf [(420,box14),(90,box99),(420,box98),(60,box100),(30,box101),(120,box102),(150,box103),(60,box104),(150,box105),(120,box106),(60,box107),(60,box108),(60,box109)] [] 420
private theorem checked25 : leaf25.checkCount tally 6 475020 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 29 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box110 : List (Fin 30) := [2,8,11,15,16,18,26]
private noncomputable def pos26 := box110 :: pos24
private noncomputable def neg26 := box110 :: neg5
private noncomputable def mask26 := fullMask 1 box110 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box110 ||| a) eq24
private noncomputable def box111 : List (Fin 30) := [1,7,10,19,21,25,28]
private noncomputable def box112 : List (Fin 30) := [5,9,10,15,22,24,25]
private noncomputable def box113 : List (Fin 30) := [4,7,9,14,22,24,27]
private noncomputable def box114 : List (Fin 30) := [4,10,12,14,21,23,25]
private noncomputable def box115 : List (Fin 30) := [5,9,10,12,20,24,27]
private noncomputable def box116 : List (Fin 30) := [1,9,10,17,22,24,28]
private noncomputable def leaf27 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box110),(30,box111),(30,box112),(180,box113),(150,box5),(30,box114),(30,box115),(30,box116)] [] 210
private theorem checked27 : leaf27.checkCount tally 6 475020 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 29 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box117 : List (Fin 30) := [1,4,11,14,16,20,28]
private noncomputable def pos28 := box117 :: pos26
private noncomputable def neg28 := box117 :: neg5
private noncomputable def mask28 := fullMask 1 box117 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box117 ||| a) eq26
private noncomputable def box118 : List (Fin 30) := [2,7,10,17,21,25,27]
private noncomputable def box119 : List (Fin 30) := [2,9,14,16,19,22,27]
private noncomputable def box120 : List (Fin 30) := [5,8,9,15,20,24,26]
private noncomputable def box121 : List (Fin 30) := [2,8,12,17,21,24,26]
private noncomputable def box122 : List (Fin 30) := [5,8,12,17,18,22,25]
private noncomputable def box123 : List (Fin 30) := [5,8,12,15,18,24,25]
private noncomputable def box124 : List (Fin 30) := [5,8,10,12,20,24,27]
private noncomputable def box125 : List (Fin 30) := [5,9,10,15,18,21,27]
private noncomputable def box126 : List (Fin 30) := [2,9,12,17,18,24,27]
private noncomputable def box127 : List (Fin 30) := [5,8,9,14,18,24,27]
private noncomputable def box128 : List (Fin 30) := [5,7,9,14,22,25,26]
private noncomputable def box129 : List (Fin 30) := [7,9,10,15,18,22,26]
private noncomputable def leaf29 : SignCertificate.Tree 30 := .leaf [(180,box118),(420,box14),(30,box119),(420,box117),(30,box120),(150,box121),(60,box122),(60,box123),(90,box124),(30,box125),(60,box126),(30,box127),(120,box128),(120,box129)] [] 420
private theorem checked29 : leaf29.checkCount tally 6 475020 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 29 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box130 : List (Fin 30) := [4,7,8,12,17,22,25]
private noncomputable def pos30 := box130 :: pos28
private noncomputable def neg30 := box130 :: neg5
private noncomputable def mask30 := fullMask 1 box130 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box130 ||| a) eq28
private noncomputable def box131 : List (Fin 30) := [1,10,11,17,18,26,28]
private noncomputable def box132 : List (Fin 30) := [2,7,10,15,21,26,27]
private noncomputable def box133 : List (Fin 30) := [2,9,11,15,20,24,27]
private noncomputable def box134 : List (Fin 30) := [2,9,11,16,18,26,27]
private noncomputable def box135 : List (Fin 30) := [2,11,14,15,18,23,27]
private noncomputable def box136 : List (Fin 30) := [1,8,11,15,23,24,28]
private noncomputable def leaf31 : SignCertificate.Tree 30 := .leaf [(210,box14),(30,box131),(150,box5),(270,box130),(60,box132),(60,box133),(60,box134),(30,box135),(30,box136)] [] 210
private theorem checked31 : leaf31.checkCount tally 6 475020 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 29 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box137 : List (Fin 30) := [2,8,10,11,18,24,26]
private noncomputable def pos32 := box137 :: pos30
private noncomputable def neg32 := box137 :: neg5
private noncomputable def mask32 : Nat := unionDigits% 30 1 1 mask16 [1,3,6,8,11,24,29] [1,5,7,10,14,25,28] [1,5,8,12,20,21,27] [1,2,7,12,20,25,28] [2,8,11,15,16,18,26] [1,4,11,14,16,20,28] [4,7,8,12,17,22,25] [2,8,10,11,18,24,26]
private theorem cached32 : fullMask 1 box137 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box137 ||| a) eq30).trans cached32
private noncomputable def box138 : List (Fin 30) := [4,9,13,15,16,22,27]
private noncomputable def box139 : List (Fin 30) := [1,7,9,17,21,25,28]
private noncomputable def box140 : List (Fin 30) := [4,7,12,15,20,24,25]
private noncomputable def box141 : List (Fin 30) := [3,7,9,13,22,25,27]
private noncomputable def box142 : List (Fin 30) := [5,7,13,15,17,21,27]
private noncomputable def leaf33 : SignCertificate.Tree 30 := .leaf [(210,box14),(210,box137),(120,box138),(150,box5),(60,box139),(60,box140),(30,box141),(60,box142)] [] 210
private theorem checked33 : leaf33.checkCount tally 6 475020 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 29 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box143 : List (Fin 30) := [1,2,7,10,24,27,28]
private noncomputable def pos34 := box143 :: pos32
private noncomputable def neg34 := box143 :: neg5
private noncomputable def mask34 := fullMask 1 box143 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box143 ||| a) eq32
private noncomputable def box144 : List (Fin 30) := [7,8,14,15,17,21,25]
private noncomputable def box145 : List (Fin 30) := [4,9,12,15,18,21,26]
private noncomputable def box146 : List (Fin 30) := [5,9,11,15,17,22,26]
private noncomputable def box147 : List (Fin 30) := [5,8,12,15,18,22,25]
private noncomputable def box148 : List (Fin 30) := [5,9,12,14,18,22,25]
private noncomputable def box149 : List (Fin 30) := [4,11,13,16,17,20,26]
private noncomputable def box150 : List (Fin 30) := [4,8,14,15,21,22,24]
private noncomputable def box151 : List (Fin 30) := [4,9,11,15,17,21,27]
private noncomputable def box152 : List (Fin 30) := [5,8,11,16,19,21,25]
private noncomputable def box153 : List (Fin 30) := [2,9,14,17,21,22,25]
private noncomputable def box154 : List (Fin 30) := [5,10,11,15,17,21,26]
private noncomputable def box155 : List (Fin 30) := [4,8,11,16,18,22,26]
private noncomputable def box156 : List (Fin 30) := [7,9,12,14,17,20,26]
private noncomputable def box157 : List (Fin 30) := [8,10,13,14,17,20,25]
private noncomputable def box158 : List (Fin 30) := [8,9,11,15,17,20,26]
private noncomputable def box159 : List (Fin 30) := [5,9,12,16,18,20,25]
private noncomputable def leaf35 : SignCertificate.Tree 30 := .leaf [(540,box143),(30,box144),(630,box14),(120,box145),(60,box146),(180,box147),(60,box148),(180,box149),(90,box5),(90,box150),(90,box151),(90,box152),(90,box153),(30,box154),(150,box155),(60,box156),(60,box157),(30,box158),(120,box159)] [] 630
private theorem checked35 : leaf35.checkCount tally 6 475020 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 29 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box160 : List (Fin 30) := [2,7,9,12,16,22,28]
private noncomputable def pos36 := box160 :: pos34
private noncomputable def neg36 := box160 :: neg5
private noncomputable def mask36 := fullMask 1 box160 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box160 ||| a) eq34
private noncomputable def box161 : List (Fin 30) := [4,9,11,14,17,25,26]
private noncomputable def box162 : List (Fin 30) := [4,10,11,14,18,20,27]
private noncomputable def box163 : List (Fin 30) := [1,8,11,17,21,23,27]
private noncomputable def box164 : List (Fin 30) := [4,10,14,15,18,20,25]
private noncomputable def box165 : List (Fin 30) := [1,5,13,18,20,25,27]
private noncomputable def box166 : List (Fin 30) := [1,8,15,17,20,23,26]
private noncomputable def box167 : List (Fin 30) := [5,8,14,15,18,20,25]
private noncomputable def box168 : List (Fin 30) := [5,8,10,15,18,22,26]
private noncomputable def box169 : List (Fin 30) := [2,4,11,18,21,25,27]
private noncomputable def box170 : List (Fin 30) := [1,10,11,18,21,24,26]
private noncomputable def box171 : List (Fin 30) := [4,7,10,14,20,24,26]
private noncomputable def box172 : List (Fin 30) := [4,8,10,14,17,24,27]
private noncomputable def box173 : List (Fin 30) := [4,5,8,15,21,26,27]
private noncomputable def box174 : List (Fin 30) := [1,5,14,17,21,24,27]
private noncomputable def box175 : List (Fin 30) := [1,5,11,18,22,25,27]
private noncomputable def box176 : List (Fin 30) := [5,9,11,15,18,21,25]
private noncomputable def leaf37 : SignCertificate.Tree 30 := .leaf [(60,box5),(420,box14),(360,box160),(90,box161),(30,box162),(60,box163),(30,box164),(60,box165),(150,box166),(30,box167),(30,box168),(60,box169),(30,box170),(60,box171),(90,box172),(60,box173),(30,box174),(30,box175),(120,box176)] [] 420
private theorem checked37 : leaf37.checkCount tally 6 475020 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 29 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box177 : List (Fin 30) := [4,10,12,14,17,21,22]
private noncomputable def pos38 := box177 :: pos36
private noncomputable def neg38 := box177 :: neg5
private noncomputable def mask38 := fullMask 1 box177 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box177 ||| a) eq36
private noncomputable def box178 : List (Fin 30) := [1,5,8,16,22,26,28]
private noncomputable def box179 : List (Fin 30) := [5,7,10,12,17,25,27]
private noncomputable def box180 : List (Fin 30) := [4,7,9,16,18,25,26]
private noncomputable def box181 : List (Fin 30) := [2,9,11,15,17,25,27]
private noncomputable def box182 : List (Fin 30) := [2,9,11,14,18,25,27]
private noncomputable def box183 : List (Fin 30) := [2,7,10,15,18,24,28]
private noncomputable def box184 : List (Fin 30) := [2,8,10,16,18,25,27]
private noncomputable def box185 : List (Fin 30) := [4,8,9,14,18,23,27]
private noncomputable def box186 : List (Fin 30) := [1,7,11,15,21,24,27]
private noncomputable def box187 : List (Fin 30) := [4,9,11,15,18,20,26]
private noncomputable def box188 : List (Fin 30) := [2,7,9,17,18,24,28]
private noncomputable def box189 : List (Fin 30) := [1,8,12,17,22,24,25]
private noncomputable def box190 : List (Fin 30) := [2,8,11,15,20,24,26]
private noncomputable def box191 : List (Fin 30) := [5,9,11,14,17,20,26]
private noncomputable def box192 : List (Fin 30) := [5,7,9,14,18,25,26]
private noncomputable def box193 : List (Fin 30) := [2,4,9,15,20,26,28]
private noncomputable def box194 : List (Fin 30) := [1,6,9,16,20,25,28]
private noncomputable def box195 : List (Fin 30) := [2,5,8,16,20,25,28]
private noncomputable def leaf39 : SignCertificate.Tree 30 := .leaf [(210,box178),(210,box5),(840,box14),(120,box179),(90,box180),(450,box177),(60,box181),(90,box182),(120,box183),(150,box184),(120,box185),(300,box186),(120,box187),(60,box188),(60,box189),(180,box190),(90,box191),(90,box192),(60,box193),(60,box194),(120,box195)] [] 840
private theorem checked39 : leaf39.checkCount tally 6 475020 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 29 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box196 : List (Fin 30) := [1,9,11,14,19,23,27]
private noncomputable def box197 : List (Fin 30) := [1,9,10,16,17,23,28]
private noncomputable def box198 : List (Fin 30) := [2,10,13,15,18,21,25]
private noncomputable def box199 : List (Fin 30) := [3,7,8,15,18,21,28]
private noncomputable def box200 : List (Fin 30) := [3,7,8,16,21,23,25]
private noncomputable def box201 : List (Fin 30) := [3,6,7,12,18,26,28]
private noncomputable def box202 : List (Fin 30) := [0,6,12,14,17,24,29]
private noncomputable def box203 : List (Fin 30) := [3,5,12,15,17,25,26]
private noncomputable def box204 : List (Fin 30) := [5,8,10,11,17,22,27]
private noncomputable def box205 : List (Fin 30) := [4,8,11,12,17,22,27]
private noncomputable def box206 : List (Fin 30) := [2,5,9,16,22,23,26]
private noncomputable def box207 : List (Fin 30) := [2,5,12,16,20,22,26]
private noncomputable def leaf40 : SignCertificate.Tree 30 := .leaf [(150,box196),(60,box197),(60,box198),(120,box199),(30,box200),(30,box201),(30,box202),(180,box14),(30,box203),(30,box204),(30,box205),(60,box206),(90,box207)] [] 210
private theorem checked40 : leaf40.checkCount tally 6 475020 mask38 pos38 neg5 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 29 6 pos38 neg5 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf40 thresholdOK eq38 checked40
private theorem ok38 : SignCertificate.Excludes 29 6 pos36 neg5 := SignCertificate.splitExcludes box177 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 29 6 pos34 neg5 := SignCertificate.splitExcludes box160 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 29 6 pos32 neg5 := SignCertificate.splitExcludes box143 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 29 6 pos30 neg5 := SignCertificate.splitExcludes box137 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 29 6 pos28 neg5 := SignCertificate.splitExcludes box130 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 29 6 pos26 neg5 := SignCertificate.splitExcludes box117 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 29 6 pos24 neg5 := SignCertificate.splitExcludes box110 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 29 6 pos22 neg5 := SignCertificate.splitExcludes box98 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 29 6 pos20 neg5 := SignCertificate.splitExcludes box90 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 29 6 pos18 neg5 := SignCertificate.splitExcludes box74 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 29 6 pos16 neg5 := SignCertificate.splitExcludes box60 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 29 6 pos14 neg5 := SignCertificate.splitExcludes box53 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 29 6 pos12 neg5 := SignCertificate.splitExcludes box46 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 29 6 pos10 neg5 := SignCertificate.splitExcludes box41 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 29 6 pos8 neg5 := SignCertificate.splitExcludes box31 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 neg5 := SignCertificate.splitExcludes box20 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos3 neg5 := SignCertificate.splitExcludes box15 (by decide) ok8 ok7
private noncomputable def box208 : List (Fin 30) := [0,8,10,16,17,24,27]
private noncomputable def pos41 := box208 :: pos5
private noncomputable def neg41 := box208 :: neg0
private noncomputable def mask41 := fullMask 1 box208 ||| mask5
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box208 ||| a) eq5
private noncomputable def box209 : List (Fin 30) := [2,6,8,11,15,22,25]
private noncomputable def pos42 := box209 :: pos5
private noncomputable def neg42 := box209 :: neg41
private noncomputable def mask42 := fullMask 1 box209 ||| mask5
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box209 ||| a) eq5
private noncomputable def box210 : List (Fin 30) := [3,4,12,16,19,28,29]
private noncomputable def box211 : List (Fin 30) := [1,4,14,19,23,27,29]
private noncomputable def box212 : List (Fin 30) := [4,8,13,14,18,20,29]
private noncomputable def leaf43 : SignCertificate.Tree 30 := .leaf [(30,box210),(210,box5),(420,box209),(120,box211),(90,box208),(30,box212)] [] 210
private theorem checked43 : leaf43.checkCount tally 6 475020 mask5 pos5 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 29 6 pos5 neg42 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf43 thresholdOK eq5 checked43
private noncomputable def box213 : List (Fin 30) := [1,4,7,14,18,22,26]
private noncomputable def pos44 := box213 :: pos42
private noncomputable def neg44 := box213 :: neg41
private noncomputable def mask44 := fullMask 1 box213 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box213 ||| a) eq42
private noncomputable def box214 : List (Fin 30) := [3,8,11,13,17,24,29]
private noncomputable def box215 : List (Fin 30) := [3,8,10,13,17,25,29]
private noncomputable def box216 : List (Fin 30) := [8,10,11,15,20,24,25]
private noncomputable def box217 : List (Fin 30) := [3,11,13,18,21,24,25]
private noncomputable def box218 : List (Fin 30) := [2,8,11,12,23,25,29]
private noncomputable def box219 : List (Fin 30) := [3,10,11,12,22,24,28]
private noncomputable def box220 : List (Fin 30) := [5,10,11,17,20,24,25]
private noncomputable def box221 : List (Fin 30) := [5,6,9,13,21,25,28]
private noncomputable def box222 : List (Fin 30) := [3,5,11,13,20,25,29]
private noncomputable def leaf45 : SignCertificate.Tree 30 := .leaf [(330,box5),(780,box213),(150,box214),(150,box215),(60,box216),(30,box217),(60,box218),(30,box219),(30,box220),(90,box208),(30,box221),(60,box222)] [] 420
private theorem checked45 : leaf45.checkCount tally 6 475020 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 29 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf45 thresholdOK eq42 checked45
private theorem ok44 : SignCertificate.Excludes 29 6 pos42 neg41 := SignCertificate.splitExcludes box213 (by decide) region8 ok45
private theorem ok42 : SignCertificate.Excludes 29 6 pos5 neg41 := SignCertificate.splitExcludes box209 (by decide) ok44 ok43
private theorem ok41 : SignCertificate.Excludes 29 6 pos5 neg0 := SignCertificate.splitExcludes box208 (by decide) region12 ok42
private theorem ok5 : SignCertificate.Excludes 29 6 pos3 neg0 := SignCertificate.splitExcludes box14 (by decide) ok41 ok6
private theorem ok3 : SignCertificate.Excludes 29 6 pos1 neg0 := SignCertificate.splitExcludes box8 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.splitExcludes box6 (by decide) ok3 ok2
private noncomputable def box223 : List (Fin 30) := [1,4,7,10,14,19,23]
private noncomputable def pos48 := box223 :: pos0
private noncomputable def neg48 := box223 :: seedNeg
private noncomputable def mask48 := fullMask 1 box223 ||| mask0
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box223 ||| a) eq0
private noncomputable def box224 : List (Fin 30) := [0,16,18,24,27,28,29]
private noncomputable def box225 : List (Fin 30) := [0,16,20,22,27,28,29]
private noncomputable def leaf49 : SignCertificate.Tree 30 := .leaf [(690,box223),(120,box224),(90,box225)] [] 210
private theorem checked49 : leaf49.checkCount tally 6 475020 mask0 pos0 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 29 6 pos0 neg48 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf49 thresholdOK eq0 checked49
private noncomputable def box226 : List (Fin 30) := [0,8,12,16,18,23,27]
private noncomputable def pos50 := box226 :: pos48
private noncomputable def neg50 := box226 :: seedNeg
private noncomputable def mask50 := fullMask 1 box226 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box226 ||| a) eq48
private noncomputable def box227 : List (Fin 30) := [3,5,7,10,14,17,21]
private noncomputable def pos51 := box227 :: pos48
private noncomputable def neg51 := box227 :: neg50
private noncomputable def mask51 := fullMask 1 box227 ||| mask48
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box227 ||| a) eq48
private noncomputable def box228 : List (Fin 30) := [2,4,14,20,24,26,28]
private noncomputable def box229 : List (Fin 30) := [2,4,9,21,25,26,29]
private noncomputable def box230 : List (Fin 30) := [1,11,13,15,24,26,28]
private noncomputable def box231 : List (Fin 30) := [2,6,11,13,20,26,29]
private noncomputable def box232 : List (Fin 30) := [1,6,13,19,21,25,29]
private noncomputable def box233 : List (Fin 30) := [2,4,11,19,23,25,29]
private noncomputable def box234 : List (Fin 30) := [1,6,11,18,22,26,29]
private noncomputable def box235 : List (Fin 30) := [2,6,10,15,22,26,28]
private noncomputable def box236 : List (Fin 30) := [1,6,13,15,25,26,29]
private noncomputable def leaf52 : SignCertificate.Tree 30 := .leaf [(1560,box226),(1350,box227),(180,box228),(240,box229),(90,box230),(30,box231),(210,box232),(330,box233),(30,box234),(270,box235),(210,box236)] [] 1050
private theorem checked52 : leaf52.checkCount tally 6 475020 mask48 pos48 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 29 6 pos48 neg51 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf52 thresholdOK eq48 checked52
private noncomputable def box237 : List (Fin 30) := [1,2,5,7,17,21,29]
private noncomputable def pos53 := box237 :: pos51
private noncomputable def neg53 := box237 :: neg50
private noncomputable def mask53 := fullMask 1 box237 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box237 ||| a) eq51
private noncomputable def box238 : List (Fin 30) := [3,10,12,14,22,25,26]
private noncomputable def box239 : List (Fin 30) := [4,8,11,14,21,25,26]
private noncomputable def box240 : List (Fin 30) := [4,9,13,14,20,23,26]
private noncomputable def box241 : List (Fin 30) := [6,9,11,16,20,24,25]
private noncomputable def box242 : List (Fin 30) := [3,6,11,14,20,24,28]
private noncomputable def box243 : List (Fin 30) := [3,6,10,15,20,24,28]
private noncomputable def box244 : List (Fin 30) := [4,10,13,15,19,22,26]
private noncomputable def box245 : List (Fin 30) := [4,6,11,13,19,25,28]
private noncomputable def box246 : List (Fin 30) := [8,9,11,15,22,23,25]
private noncomputable def box247 : List (Fin 30) := [3,8,9,14,19,25,28]
private noncomputable def leaf54 : SignCertificate.Tree 30 := .leaf [(210,box226),(210,box237),(30,box238),(30,box239),(30,box240),(30,box241),(90,box242),(60,box243),(120,box244),(30,box245),(30,box246),(30,box247)] [] 210
private theorem checked54 : leaf54.checkCount tally 6 475020 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 29 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box248 : List (Fin 30) := [1,5,9,11,15,20,25]
private noncomputable def pos55 := box248 :: pos53
private noncomputable def neg55 := box248 :: neg50
private noncomputable def mask55 := fullMask 1 box248 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box248 ||| a) eq53
private noncomputable def box249 : List (Fin 30) := [3,5,7,16,24,28,29]
private noncomputable def box250 : List (Fin 30) := [3,4,12,18,21,24,29]
private noncomputable def box251 : List (Fin 30) := [3,4,11,14,23,26,29]
private noncomputable def box252 : List (Fin 30) := [4,5,7,17,22,27,29]
private noncomputable def box253 : List (Fin 30) := [3,4,14,16,22,27,28]
private noncomputable def leaf56 : SignCertificate.Tree 30 := .leaf [(150,box249),(870,box226),(1740,box248),(390,box250),(60,box251),(240,box252),(150,box253)] [] 840
private theorem checked56 : leaf56.checkCount tally 6 475020 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 29 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box254 : List (Fin 30) := [0,7,12,15,19,25,26]
private noncomputable def pos57 := box254 :: pos55
private noncomputable def neg57 := box254 :: neg50
private noncomputable def mask57 := fullMask 1 box254 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box254 ||| a) eq55
private noncomputable def box255 : List (Fin 30) := [0,6,9,13,16,25,28]
private noncomputable def pos58 := box255 :: pos55
private noncomputable def neg58 := box255 :: neg57
private noncomputable def mask58 := fullMask 1 box255 ||| mask55
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box255 ||| a) eq55
private noncomputable def box256 : List (Fin 30) := [3,4,8,14,17,20,23]
private noncomputable def pos59 := box256 :: pos55
private noncomputable def neg59 := box256 :: neg58
private noncomputable def mask59 := fullMask 1 box256 ||| mask55
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box256 ||| a) eq55
private noncomputable def box257 : List (Fin 30) := [2,7,12,17,19,22,29]
private noncomputable def box258 : List (Fin 30) := [2,7,11,16,20,24,28]
private noncomputable def box259 : List (Fin 30) := [1,5,11,20,22,27,29]
private noncomputable def box260 : List (Fin 30) := [2,9,11,18,22,23,27]
private noncomputable def box261 : List (Fin 30) := [2,5,10,18,21,24,29]
private noncomputable def box262 : List (Fin 30) := [2,7,11,12,20,27,29]
private noncomputable def box263 : List (Fin 30) := [2,8,11,15,21,22,29]
private noncomputable def leaf60 : SignCertificate.Tree 30 := .leaf [(210,box255),(270,box256),(30,box257),(30,box258),(60,box259),(120,box254),(60,box260),(30,box226),(30,box261),(30,box262),(30,box263)] [] 210
private theorem checked60 : leaf60.checkCount tally 6 475020 mask55 pos55 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 29 6 pos55 neg59 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf60 thresholdOK eq55 checked60
private noncomputable def box264 : List (Fin 30) := [0,3,10,16,21,26,27]
private noncomputable def pos61 := box264 :: pos59
private noncomputable def neg61 := box264 :: neg58
private noncomputable def mask61 := fullMask 1 box264 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box264 ||| a) eq59
private noncomputable def box265 : List (Fin 30) := [2,4,8,14,20,22,24]
private noncomputable def pos62 := box265 :: pos59
private noncomputable def neg62 := box265 :: neg61
private noncomputable def mask62 := fullMask 1 box265 ||| mask59
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box265 ||| a) eq59
private noncomputable def box266 : List (Fin 30) := [3,7,9,12,18,27,29]
private noncomputable def box267 : List (Fin 30) := [5,7,11,17,19,23,26]
private noncomputable def box268 : List (Fin 30) := [4,7,10,15,19,21,29]
private noncomputable def box269 : List (Fin 30) := [3,5,12,16,19,23,29]
private noncomputable def box270 : List (Fin 30) := [5,10,12,17,18,19,29]
private noncomputable def leaf63 : SignCertificate.Tree 30 := .leaf [(90,box264),(270,box265),(30,box266),(240,box255),(90,box226),(30,box254),(30,box267),(90,box268),(30,box269),(30,box270)] [(30,box0)] 210
private theorem checked63 : leaf63.checkCount tally 6 475020 mask59 pos59 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 29 6 pos59 neg62 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf63 thresholdOK eq59 checked63
private noncomputable def box271 : List (Fin 30) := [4,7,8,14,15,19,20]
private noncomputable def pos64 := box271 :: pos62
private noncomputable def neg64 := box271 :: neg61
private noncomputable def mask64 : Nat := unionDigits% 30 1 1 seedMask [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [3,4,8,14,17,20,23] [2,4,8,14,20,22,24] [4,7,8,14,15,19,20]
private theorem cached64 : fullMask 1 box271 ||| mask62 = mask64 := by decide +kernel
private theorem eq64 : fullUnion 1 pos64 = mask64 := (congrArg (fun a => fullMask 1 box271 ||| a) eq62).trans cached64
private noncomputable def box272 : List (Fin 30) := [2,15,17,22,23,24,25]
private noncomputable def box273 : List (Fin 30) := [1,7,13,16,18,28,29]
private noncomputable def box274 : List (Fin 30) := [2,6,8,21,23,24,29]
private noncomputable def box275 : List (Fin 30) := [2,5,12,17,22,23,29]
private noncomputable def box276 : List (Fin 30) := [2,4,12,20,23,24,29]
private noncomputable def box277 : List (Fin 30) := [2,9,11,12,21,24,29]
private noncomputable def leaf65 : SignCertificate.Tree 30 := .leaf [(30,box272),(1350,box271),(30,box273),(1050,box264),(1020,box255),(30,box274),(360,box275),(390,box276),(240,box277)] [] 1050
private theorem checked65 : leaf65.checkCount tally 6 475020 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 29 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box278 : List (Fin 30) := [2,7,11,14,18,20,23]
private noncomputable def pos66 := box278 :: pos64
private noncomputable def neg66 := box278 :: neg61
private noncomputable def mask66 := fullMask 1 box278 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box278 ||| a) eq64
private noncomputable def box279 : List (Fin 30) := [4,5,11,14,18,24,29]
private noncomputable def box280 : List (Fin 30) := [4,5,8,12,22,28,29]
private noncomputable def box281 : List (Fin 30) := [3,5,8,15,19,28,29]
private noncomputable def box282 : List (Fin 30) := [3,5,8,20,21,24,29]
private noncomputable def leaf67 : SignCertificate.Tree 30 := .leaf [(210,box255),(210,box264),(330,box278),(60,box279),(30,box280),(30,box281),(30,box282)] [] 210
private theorem checked67 : leaf67.checkCount tally 6 475020 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 29 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box283 : List (Fin 30) := [4,6,8,12,15,20,24]
private noncomputable def pos68 := box283 :: pos66
private noncomputable def neg68 := box283 :: neg61
private noncomputable def mask68 := fullMask 1 box283 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box283 ||| a) eq66
private noncomputable def box284 : List (Fin 30) := [2,9,12,14,19,22,29]
private noncomputable def box285 : List (Fin 30) := [1,5,14,19,23,25,28]
private noncomputable def box286 : List (Fin 30) := [1,6,14,18,21,23,29]
private noncomputable def box287 : List (Fin 30) := [2,5,14,17,19,23,29]
private noncomputable def box288 : List (Fin 30) := [2,5,11,17,21,23,29]
private noncomputable def box289 : List (Fin 30) := [2,8,10,18,19,22,29]
private noncomputable def box290 : List (Fin 30) := [2,10,14,17,18,22,28]
private noncomputable def leaf69 : SignCertificate.Tree 30 := .leaf [(150,box284),(840,box264),(1080,box283),(30,box285),(30,box286),(570,box255),(270,box287),(300,box288),(210,box226),(90,box289),(30,box290)] [] 840
private theorem checked69 : leaf69.checkCount tally 6 475020 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 29 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box291 : List (Fin 30) := [2,4,7,11,14,19,28]
private noncomputable def pos70 := box291 :: pos68
private noncomputable def neg70 := box291 :: neg61
private noncomputable def mask70 := fullMask 1 box291 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box291 ||| a) eq68
private noncomputable def box292 : List (Fin 30) := [5,11,13,18,22,23,24]
private noncomputable def box293 : List (Fin 30) := [5,6,16,19,22,24,25]
private noncomputable def box294 : List (Fin 30) := [1,5,13,17,22,24,29]
private noncomputable def box295 : List (Fin 30) := [5,10,14,18,21,23,24]
private noncomputable def box296 : List (Fin 30) := [6,9,17,19,21,22,24]
private noncomputable def leaf71 : SignCertificate.Tree 30 := .leaf [(570,box291),(270,box264),(150,box226),(60,box292),(30,box293),(240,box255),(150,box254),(30,box294),(150,box295),(150,box296)] [] 420
private theorem checked71 : leaf71.checkCount tally 6 475020 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 29 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box297 : List (Fin 30) := [1,3,4,10,15,23,29]
private noncomputable def pos72 := box297 :: pos70
private noncomputable def neg72 := box297 :: neg61
private noncomputable def mask72 := fullMask 1 box297 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box297 ||| a) eq70
private noncomputable def box298 : List (Fin 30) := [2,8,11,17,21,23,27]
private noncomputable def box299 : List (Fin 30) := [5,7,14,19,20,21,26]
private noncomputable def box300 : List (Fin 30) := [5,7,12,14,19,22,27]
private noncomputable def box301 : List (Fin 30) := [7,11,12,18,21,22,24]
private noncomputable def box302 : List (Fin 30) := [2,8,14,18,20,22,27]
private noncomputable def box303 : List (Fin 30) := [4,8,11,17,20,22,26]
private noncomputable def box304 : List (Fin 30) := [5,9,11,15,19,22,26]
private noncomputable def box305 : List (Fin 30) := [5,10,11,17,19,21,26]
private noncomputable def box306 : List (Fin 30) := [2,7,11,14,21,24,28]
private noncomputable def box307 : List (Fin 30) := [5,11,14,19,20,22,24]
private noncomputable def box308 : List (Fin 30) := [2,7,13,19,22,24,26]
private noncomputable def leaf73 : SignCertificate.Tree 30 := .leaf [(30,box298),(420,box297),(180,box299),(60,box300),(210,box226),(30,box254),(390,box255),(90,box301),(120,box302),(60,box303),(30,box304),(90,box305),(30,box306),(30,box307),(30,box308)] [] 420
private theorem checked73 : leaf73.checkCount tally 6 475020 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 29 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box309 : List (Fin 30) := [1,3,8,14,17,22,27]
private noncomputable def pos74 := box309 :: pos72
private noncomputable def neg74 := box309 :: neg61
private noncomputable def mask74 := fullMask 1 box309 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box309 ||| a) eq72
private noncomputable def box310 : List (Fin 30) := [6,7,11,12,16,23,29]
private noncomputable def box311 : List (Fin 30) := [5,9,10,12,19,21,29]
private noncomputable def box312 : List (Fin 30) := [4,6,11,18,20,24,26]
private noncomputable def box313 : List (Fin 30) := [7,10,15,18,20,21,24]
private noncomputable def box314 : List (Fin 30) := [2,6,10,13,21,24,29]
private noncomputable def box315 : List (Fin 30) := [4,7,11,13,20,21,29]
private noncomputable def box316 : List (Fin 30) := [4,5,10,13,19,24,29]
private noncomputable def box317 : List (Fin 30) := [5,11,12,18,21,23,24]
private noncomputable def box318 : List (Fin 30) := [5,9,10,13,21,24,26]
private noncomputable def leaf75 : SignCertificate.Tree 30 := .leaf [(1920,box309),(450,box255),(600,box254),(60,box310),(210,box311),(360,box312),(120,box313),(180,box314),(270,box315),(60,box316),(180,box317),(90,box318)] [] 1050
private theorem checked75 : leaf75.checkCount tally 6 475020 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 29 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box319 : List (Fin 30) := [0,3,5,14,21,24,29]
private noncomputable def pos76 := box319 :: pos74
private noncomputable def neg76 := box319 :: neg61
private noncomputable def mask76 := fullMask 1 box319 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box319 ||| a) eq74
private noncomputable def box320 : List (Fin 30) := [4,9,11,15,17,20,22]
private noncomputable def pos77 := box320 :: pos74
private noncomputable def neg77 := box320 :: neg76
private noncomputable def mask77 := fullMask 1 box320 ||| mask74
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box320 ||| a) eq74
private noncomputable def box321 : List (Fin 30) := [2,7,8,18,20,26,28]
private noncomputable def box322 : List (Fin 30) := [6,7,8,19,22,23,27]
private noncomputable def box323 : List (Fin 30) := [5,7,11,13,19,23,27]
private noncomputable def box324 : List (Fin 30) := [7,8,10,12,19,22,28]
private noncomputable def leaf78 : SignCertificate.Tree 30 := .leaf [(210,box319),(180,box320),(90,box254),(180,box255),(30,box321),(120,box226),(30,box322),(30,box264),(30,box323),(30,box324)] [(30,box5)] 210
private theorem checked78 : leaf78.checkCount tally 6 475020 mask74 pos74 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 29 6 pos74 neg77 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf78 thresholdOK eq74 checked78
private noncomputable def box325 : List (Fin 30) := [2,7,10,13,18,22,26]
private noncomputable def pos79 := box325 :: pos77
private noncomputable def neg79 := box325 :: neg76
private noncomputable def mask79 := fullMask 1 box325 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box325 ||| a) eq77
private noncomputable def box326 : List (Fin 30) := [6,9,11,17,18,20,27]
private noncomputable def box327 : List (Fin 30) := [5,10,11,16,17,20,28]
private noncomputable def box328 : List (Fin 30) := [4,8,11,16,19,21,27]
private noncomputable def box329 : List (Fin 30) := [4,10,11,14,17,20,29]
private noncomputable def box330 : List (Fin 30) := [4,10,12,17,19,20,27]
private noncomputable def box331 : List (Fin 30) := [3,6,9,15,20,23,28]
private noncomputable def box332 : List (Fin 30) := [3,8,10,12,20,23,28]
private noncomputable def box333 : List (Fin 30) := [4,8,12,16,20,23,25]
private noncomputable def box334 : List (Fin 30) := [4,8,11,12,19,24,27]
private noncomputable def leaf80 : SignCertificate.Tree 30 := .leaf [(390,box319),(60,box326),(30,box327),(480,box325),(150,box226),(300,box255),(30,box328),(30,box329),(90,box330),(60,box331),(30,box332),(120,box333),(30,box334)] [] 420
private theorem checked80 : leaf80.checkCount tally 6 475020 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 29 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box335 : List (Fin 30) := [2,6,9,11,17,22,28]
private noncomputable def pos81 := box335 :: pos79
private noncomputable def neg81 := box335 :: neg76
private noncomputable def mask81 : Nat := unionDigits% 30 1 1 mask64 [2,7,11,14,18,20,23] [4,6,8,12,15,20,24] [2,4,7,11,14,19,28] [1,3,4,10,15,23,29] [1,3,8,14,17,22,27] [4,9,11,15,17,20,22] [2,7,10,13,18,22,26] [2,6,9,11,17,22,28]
private theorem cached81 : fullMask 1 box335 ||| mask79 = mask81 := by decide +kernel
private theorem eq81 : fullUnion 1 pos81 = mask81 := (congrArg (fun a => fullMask 1 box335 ||| a) eq79).trans cached81
private noncomputable def box336 : List (Fin 30) := [7,10,13,15,19,20,25]
private noncomputable def box337 : List (Fin 30) := [4,8,11,16,18,23,26]
private noncomputable def box338 : List (Fin 30) := [4,6,10,15,19,23,27]
private noncomputable def box339 : List (Fin 30) := [4,7,10,15,20,22,27]
private noncomputable def box340 : List (Fin 30) := [4,10,13,17,19,20,26]
private noncomputable def box341 : List (Fin 30) := [4,8,10,13,18,24,27]
private noncomputable def leaf82 : SignCertificate.Tree 30 := .leaf [(210,box319),(60,box336),(120,box226),(180,box335),(60,box337),(90,box254),(30,box338),(30,box339),(60,box340),(30,box341),(30,box255)] [] 210
private theorem checked82 : leaf82.checkCount tally 6 475020 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 29 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box342 : List (Fin 30) := [2,5,15,18,19,21,22]
private noncomputable def pos83 := box342 :: pos81
private noncomputable def neg83 := box342 :: neg76
private noncomputable def mask83 := fullMask 1 box342 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box342 ||| a) eq81
private noncomputable def box343 : List (Fin 30) := [4,7,10,17,20,22,26]
private noncomputable def box344 : List (Fin 30) := [4,8,10,12,20,23,27]
private noncomputable def box345 : List (Fin 30) := [4,8,11,12,19,23,27]
private noncomputable def box346 : List (Fin 30) := [3,8,10,12,20,24,27]
private noncomputable def box347 : List (Fin 30) := [4,10,12,14,17,20,28]
private noncomputable def box348 : List (Fin 30) := [2,4,11,13,17,26,29]
private noncomputable def box349 : List (Fin 30) := [3,7,10,11,17,24,29]
private noncomputable def box350 : List (Fin 30) := [1,4,11,17,20,26,28]
private noncomputable def leaf84 : SignCertificate.Tree 30 := .leaf [(510,box255),(240,box319),(120,box226),(120,box254),(30,box343),(390,box342),(60,box344),(210,box345),(30,box346),(60,box347),(30,box348),(150,box349),(30,box350)] [(180,box5)] 420
private theorem checked84 : leaf84.checkCount tally 6 475020 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 29 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box351 : List (Fin 30) := [2,6,8,12,14,18,29]
private noncomputable def pos85 := box351 :: pos83
private noncomputable def neg85 := box351 :: neg76
private noncomputable def mask85 := fullMask 1 box351 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box351 ||| a) eq83
private noncomputable def box352 : List (Fin 30) := [5,7,11,15,18,22,26]
private noncomputable def box353 : List (Fin 30) := [2,4,11,18,19,24,28]
private noncomputable def box354 : List (Fin 30) := [3,5,11,13,20,23,28]
private noncomputable def box355 : List (Fin 30) := [4,7,11,15,20,23,25]
private noncomputable def box356 : List (Fin 30) := [5,10,11,16,19,22,24]
private noncomputable def box357 : List (Fin 30) := [5,8,13,15,20,22,24]
private noncomputable def box358 : List (Fin 30) := [2,7,15,17,19,23,26]
private noncomputable def box359 : List (Fin 30) := [4,7,10,18,19,22,26]
private noncomputable def box360 : List (Fin 30) := [4,7,10,16,20,22,26]
private noncomputable def box361 : List (Fin 30) := [4,5,11,17,20,22,27]
private noncomputable def box362 : List (Fin 30) := [1,5,13,17,21,23,28]
private noncomputable def box363 : List (Fin 30) := [1,9,13,15,20,23,27]
private noncomputable def box364 : List (Fin 30) := [1,4,10,18,22,24,28]
private noncomputable def box365 : List (Fin 30) := [2,7,11,17,19,23,27]
private noncomputable def box366 : List (Fin 30) := [4,9,11,15,20,22,25]
private noncomputable def box367 : List (Fin 30) := [3,7,12,15,19,23,26]
private noncomputable def box368 : List (Fin 30) := [5,9,12,17,19,21,24]
private noncomputable def leaf86 : SignCertificate.Tree 30 := .leaf [(30,box352),(90,box226),(210,box264),(150,box319),(240,box255),(270,box351),(60,box353),(30,box354),(90,box355),(60,box356),(60,box357),(60,box358),(30,box359),(60,box360),(30,box361),(30,box362),(60,box363),(60,box364),(30,box365),(90,box366),(30,box367),(30,box368)] [] 420
private theorem checked86 : leaf86.checkCount tally 6 475020 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 29 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box369 : List (Fin 30) := [4,8,11,15,18,20,26]
private noncomputable def pos87 := box369 :: pos85
private noncomputable def neg87 := box369 :: neg76
private noncomputable def mask87 := fullMask 1 box369 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box369 ||| a) eq85
private noncomputable def box370 : List (Fin 30) := [3,10,12,15,17,22,26]
private noncomputable def box371 : List (Fin 30) := [1,7,12,13,19,23,29]
private noncomputable def box372 : List (Fin 30) := [6,11,12,15,17,21,24]
private noncomputable def box373 : List (Fin 30) := [2,6,11,18,21,23,26]
private noncomputable def box374 : List (Fin 30) := [4,8,10,14,20,22,26]
private noncomputable def box375 : List (Fin 30) := [4,8,10,13,19,23,26]
private noncomputable def box376 : List (Fin 30) := [2,8,11,18,21,23,25]
private noncomputable def box377 : List (Fin 30) := [2,9,11,16,19,22,27]
private noncomputable def box378 : List (Fin 30) := [4,7,10,12,17,23,28]
private noncomputable def box379 : List (Fin 30) := [7,9,12,17,19,21,23]
private noncomputable def box380 : List (Fin 30) := [2,6,10,17,20,23,27]
private noncomputable def box381 : List (Fin 30) := [2,7,12,18,19,22,27]
private noncomputable def box382 : List (Fin 30) := [2,7,12,16,18,23,27]
private noncomputable def box383 : List (Fin 30) := [5,7,12,13,15,23,27]
private noncomputable def box384 : List (Fin 30) := [1,10,12,15,19,23,27]
private noncomputable def box385 : List (Fin 30) := [6,7,10,12,19,23,26]
private noncomputable def box386 : List (Fin 30) := [4,8,12,15,17,22,26]
private noncomputable def leaf88 : SignCertificate.Tree 30 := .leaf [(30,box370),(30,box371),(1920,box255),(2070,box319),(30,box372),(30,box373),(30,box374),(120,box375),(1380,box369),(180,box376),(480,box377),(180,box378),(390,box379),(690,box380),(570,box381),(90,box382),(30,box383),(240,box384),(120,box385),(390,box386)] [] 2100
private theorem checked88 : leaf88.checkCount tally 6 475020 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 29 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box387 : List (Fin 30) := [1,6,10,17,19,23,26]
private noncomputable def box388 : List (Fin 30) := [1,6,10,14,19,23,27]
private noncomputable def box389 : List (Fin 30) := [1,6,10,13,18,23,28]
private noncomputable def box390 : List (Fin 30) := [1,9,11,18,21,22,24]
private noncomputable def box391 : List (Fin 30) := [2,7,9,12,17,21,29]
private noncomputable def box392 : List (Fin 30) := [3,4,5,11,17,27,28]
private noncomputable def box393 : List (Fin 30) := [3,4,5,8,21,26,28]
private noncomputable def box394 : List (Fin 30) := [1,2,5,16,21,24,29]
private noncomputable def box395 : List (Fin 30) := [0,10,14,16,20,23,25]
private noncomputable def box396 : List (Fin 30) := [8,12,14,15,18,19,20]
private noncomputable def box397 : List (Fin 30) := [0,10,14,15,17,20,29]
private noncomputable def box398 : List (Fin 30) := [0,11,14,16,19,22,26]
private noncomputable def box399 : List (Fin 30) := [3,7,9,12,13,25,27]
private noncomputable def box400 : List (Fin 30) := [5,7,8,11,13,24,27]
private noncomputable def leaf89 : SignCertificate.Tree 30 := .leaf [(60,box387),(60,box388),(30,box389),(30,box390),(120,box391),(60,box392),(120,box393),(60,box394),(150,box395),(60,box396),(30,box397),(30,box398),(60,box399),(30,box400)] [] 210
private theorem checked89 : leaf89.checkCount tally 6 475020 mask87 pos87 neg76 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 29 6 pos87 neg76 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf89 thresholdOK eq87 checked89
private theorem ok87 : SignCertificate.Excludes 29 6 pos85 neg76 := SignCertificate.splitExcludes box369 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 29 6 pos83 neg76 := SignCertificate.splitExcludes box351 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 29 6 pos81 neg76 := SignCertificate.splitExcludes box342 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 29 6 pos79 neg76 := SignCertificate.splitExcludes box335 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 29 6 pos77 neg76 := SignCertificate.splitExcludes box325 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 29 6 pos74 neg76 := SignCertificate.splitExcludes box320 (by decide) ok79 ok78
private noncomputable def box401 : List (Fin 30) := [0,10,13,15,17,22,25]
private noncomputable def pos90 := box401 :: pos76
private noncomputable def neg90 := box401 :: neg61
private noncomputable def mask90 := fullMask 1 box401 ||| mask76
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box401 ||| a) eq76
private noncomputable def box402 : List (Fin 30) := [2,4,6,11,14,24,28]
private noncomputable def pos91 := box402 :: pos76
private noncomputable def neg91 := box402 :: neg90
private noncomputable def mask91 := fullMask 1 box402 ||| mask76
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box402 ||| a) eq76
private noncomputable def box403 : List (Fin 30) := [7,8,9,17,21,22,26]
private noncomputable def box404 : List (Fin 30) := [1,5,9,16,22,26,29]
private noncomputable def box405 : List (Fin 30) := [3,5,9,17,19,23,29]
private noncomputable def box406 : List (Fin 30) := [5,7,13,16,20,21,26]
private noncomputable def box407 : List (Fin 30) := [3,7,9,18,20,21,29]
private noncomputable def box408 : List (Fin 30) := [5,8,9,16,19,20,29]
private noncomputable def leaf92 : SignCertificate.Tree 30 := .leaf [(150,box226),(150,box401),(240,box402),(30,box403),(30,box404),(60,box405),(60,box264),(30,box254),(60,box406),(60,box407),(30,box408)] [] 210
private theorem checked92 : leaf92.checkCount tally 6 475020 mask76 pos76 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 29 6 pos76 neg91 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf92 thresholdOK eq76 checked92
private noncomputable def box409 : List (Fin 30) := [1,4,10,15,19,21,26]
private noncomputable def pos93 := box409 :: pos91
private noncomputable def neg93 := box409 :: neg90
private noncomputable def mask93 : Nat := unionDigits% 30 1 1 mask64 [2,7,11,14,18,20,23] [4,6,8,12,15,20,24] [2,4,7,11,14,19,28] [1,3,4,10,15,23,29] [1,3,8,14,17,22,27] [0,3,5,14,21,24,29] [2,4,6,11,14,24,28] [1,4,10,15,19,21,26]
private theorem cached93 : fullMask 1 box409 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box409 ||| a) eq91).trans cached93
private noncomputable def box410 : List (Fin 30) := [2,8,9,14,23,24,28]
private noncomputable def box411 : List (Fin 30) := [4,7,11,18,20,24,25]
private noncomputable def box412 : List (Fin 30) := [5,7,14,17,18,23,25]
private noncomputable def box413 : List (Fin 30) := [4,6,9,14,19,24,28]
private noncomputable def box414 : List (Fin 30) := [5,7,9,13,18,23,28]
private noncomputable def box415 : List (Fin 30) := [3,7,8,12,22,24,29]
private noncomputable def box416 : List (Fin 30) := [3,7,8,14,19,24,29]
private noncomputable def box417 : List (Fin 30) := [3,7,11,13,18,24,28]
private noncomputable def box418 : List (Fin 30) := [3,5,11,14,18,24,29]
private noncomputable def box419 : List (Fin 30) := [3,8,12,14,19,22,27]
private noncomputable def box420 : List (Fin 30) := [2,8,12,14,18,24,28]
private noncomputable def box421 : List (Fin 30) := [3,6,9,13,18,24,29]
private noncomputable def box422 : List (Fin 30) := [3,6,11,14,17,23,29]
private noncomputable def box423 : List (Fin 30) := [2,7,11,14,18,23,29]
private noncomputable def leaf94 : SignCertificate.Tree 30 := .leaf [(30,box410),(30,box411),(210,box412),(120,box401),(60,box413),(60,box414),(2100,box409),(900,box255),(510,box415),(150,box416),(60,box417),(60,box418),(180,box419),(150,box420),(240,box226),(210,box421),(90,box422),(240,box423)] [] 1260
private theorem checked94 : leaf94.checkCount tally 6 475020 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 29 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box424 : List (Fin 30) := [1,2,6,8,16,27,28]
private noncomputable def pos95 := box424 :: pos93
private noncomputable def neg95 := box424 :: neg90
private noncomputable def mask95 := fullMask 1 box424 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box424 ||| a) eq93
private noncomputable def box425 : List (Fin 30) := [4,9,13,15,18,21,26]
private noncomputable def box426 : List (Fin 30) := [4,7,9,14,19,21,29]
private noncomputable def box427 : List (Fin 30) := [3,5,13,14,20,22,29]
private noncomputable def box428 : List (Fin 30) := [4,9,13,18,21,22,24]
private noncomputable def box429 : List (Fin 30) := [5,9,11,17,22,23,24]
private noncomputable def box430 : List (Fin 30) := [4,5,11,12,19,24,29]
private noncomputable def box431 : List (Fin 30) := [4,11,12,19,21,22,24]
private noncomputable def box432 : List (Fin 30) := [3,7,10,18,21,23,26]
private noncomputable def box433 : List (Fin 30) := [3,9,13,14,19,23,26]
private noncomputable def box434 : List (Fin 30) := [3,8,12,14,21,23,26]
private noncomputable def box435 : List (Fin 30) := [5,9,14,18,20,21,24]
private noncomputable def box436 : List (Fin 30) := [3,9,12,18,19,23,25]
private noncomputable def box437 : List (Fin 30) := [4,9,12,14,20,23,25]
private noncomputable def box438 : List (Fin 30) := [3,7,9,12,20,23,29]
private noncomputable def box439 : List (Fin 30) := [3,7,11,17,20,23,26]
private noncomputable def leaf96 : SignCertificate.Tree 30 := .leaf [(8190,box424),(510,box425),(510,box264),(1980,box426),(900,box427),(660,box428),(330,box429),(4440,box430),(240,box431),(900,box254),(6780,box401),(900,box432),(450,box433),(870,box434),(2520,box435),(150,box436),(360,box437),(360,box438),(4050,box439)] [] 8190
private theorem checked96 : leaf96.checkCount tally 6 475020 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 29 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box440 : List (Fin 30) := [3,5,8,11,16,20,26]
private noncomputable def pos97 := box440 :: pos95
private noncomputable def neg97 := box440 :: neg90
private noncomputable def mask97 := fullMask 1 box440 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box440 ||| a) eq95
private noncomputable def box441 : List (Fin 30) := [2,7,12,15,19,23,28]
private noncomputable def box442 : List (Fin 30) := [2,7,13,17,19,23,27]
private noncomputable def box443 : List (Fin 30) := [1,6,12,14,23,24,29]
private noncomputable def box444 : List (Fin 30) := [2,4,10,18,21,24,29]
private noncomputable def box445 : List (Fin 30) := [1,7,9,16,22,24,29]
private noncomputable def box446 : List (Fin 30) := [1,7,12,15,21,23,29]
private noncomputable def box447 : List (Fin 30) := [2,6,10,14,19,24,29]
private noncomputable def box448 : List (Fin 30) := [2,4,14,18,22,24,28]
private noncomputable def leaf98 : SignCertificate.Tree 30 := .leaf [(30,box441),(90,box442),(60,box443),(90,box264),(210,box401),(540,box440),(30,box226),(210,box255),(30,box444),(60,box445),(180,box446),(90,box447),(180,box448)] [] 420
private theorem checked98 : leaf98.checkCount tally 6 475020 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 29 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box449 : List (Fin 30) := [4,5,7,9,12,19,29]
private noncomputable def pos99 := box449 :: pos97
private noncomputable def neg99 := box449 :: neg90
private noncomputable def mask99 := fullMask 1 box449 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box449 ||| a) eq97
private noncomputable def box450 : List (Fin 30) := [1,6,13,19,22,23,28]
private noncomputable def box451 : List (Fin 30) := [3,5,8,18,22,24,28]
private noncomputable def box452 : List (Fin 30) := [2,8,12,18,20,23,26]
private noncomputable def box453 : List (Fin 30) := [2,8,14,18,21,24,25]
private noncomputable def box454 : List (Fin 30) := [2,6,11,15,20,24,28]
private noncomputable def box455 : List (Fin 30) := [3,6,13,17,20,23,26]
private noncomputable def box456 : List (Fin 30) := [2,8,11,14,19,23,28]
private noncomputable def box457 : List (Fin 30) := [1,6,14,18,23,24,27]
private noncomputable def leaf100 : SignCertificate.Tree 30 := .leaf [(150,box264),(210,box449),(150,box401),(30,box450),(30,box451),(30,box452),(60,box226),(60,box453),(90,box454),(30,box455),(30,box456),(30,box457)] [] 210
private theorem checked100 : leaf100.checkCount tally 6 475020 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 29 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box458 : List (Fin 30) := [1,3,7,12,18,22,29]
private noncomputable def pos101 := box458 :: pos99
private noncomputable def neg101 := box458 :: neg90
private noncomputable def mask101 := fullMask 1 box458 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box458 ||| a) eq99
private noncomputable def box459 : List (Fin 30) := [4,6,11,17,19,23,26]
private noncomputable def box460 : List (Fin 30) := [5,8,9,15,19,23,26]
private noncomputable def box461 : List (Fin 30) := [2,8,12,16,20,24,26]
private noncomputable def box462 : List (Fin 30) := [4,8,11,14,19,21,27]
private noncomputable def box463 : List (Fin 30) := [2,9,11,14,19,24,27]
private noncomputable def box464 : List (Fin 30) := [2,5,10,17,21,24,28]
private noncomputable def box465 : List (Fin 30) := [4,6,10,15,21,24,26]
private noncomputable def box466 : List (Fin 30) := [5,8,13,15,19,20,26]
private noncomputable def box467 : List (Fin 30) := [4,5,11,17,20,23,27]
private noncomputable def box468 : List (Fin 30) := [4,8,11,15,20,23,25]
private noncomputable def box469 : List (Fin 30) := [2,6,14,16,20,23,27]
private noncomputable def leaf102 : SignCertificate.Tree 30 := .leaf [(30,box264),(60,box401),(120,box255),(210,box458),(30,box459),(30,box460),(30,box461),(60,box462),(60,box463),(90,box464),(30,box465),(60,box466),(30,box467),(30,box468),(30,box469)] [] 210
private theorem checked102 : leaf102.checkCount tally 6 475020 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 29 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box470 : List (Fin 30) := [2,4,6,14,17,19,29]
private noncomputable def pos103 := box470 :: pos101
private noncomputable def neg103 := box470 :: neg90
private noncomputable def mask103 := fullMask 1 box470 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box470 ||| a) eq101
private noncomputable def box471 : List (Fin 30) := [3,7,9,15,21,23,27]
private noncomputable def box472 : List (Fin 30) := [5,8,11,18,20,22,24]
private noncomputable def box473 : List (Fin 30) := [3,8,12,15,18,23,26]
private noncomputable def box474 : List (Fin 30) := [5,7,10,12,23,24,26]
private noncomputable def box475 : List (Fin 30) := [5,9,12,14,20,23,24]
private noncomputable def box476 : List (Fin 30) := [3,8,10,11,21,24,28]
private noncomputable def box477 : List (Fin 30) := [3,9,11,12,20,22,28]
private noncomputable def box478 : List (Fin 30) := [3,7,11,12,21,24,27]
private noncomputable def box479 : List (Fin 30) := [1,8,12,15,21,23,28]
private noncomputable def box480 : List (Fin 30) := [3,5,11,15,20,23,28]
private noncomputable def box481 : List (Fin 30) := [5,8,9,12,20,23,27]
private noncomputable def leaf104 : SignCertificate.Tree 30 := .leaf [(60,box471),(2730,box264),(1830,box472),(3990,box470),(1590,box401),(2610,box255),(300,box473),(750,box474),(660,box475),(180,box476),(30,box477),(570,box478),(1050,box479),(120,box480),(630,box481)] [] 3990
private theorem checked104 : leaf104.checkCount tally 6 475020 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 29 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box482 : List (Fin 30) := [2,4,6,11,19,24,27]
private noncomputable def pos105 := box482 :: pos103
private noncomputable def neg105 := box482 :: neg90
private noncomputable def mask105 := fullMask 1 box482 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box482 ||| a) eq103
private noncomputable def box483 : List (Fin 30) := [3,7,8,16,18,23,29]
private noncomputable def box484 : List (Fin 30) := [5,8,13,14,20,21,25]
private noncomputable def box485 : List (Fin 30) := [5,7,9,13,18,21,29]
private noncomputable def box486 : List (Fin 30) := [1,7,9,19,21,23,29]
private noncomputable def box487 : List (Fin 30) := [3,5,9,14,21,23,29]
private noncomputable def box488 : List (Fin 30) := [3,7,9,16,19,21,29]
private noncomputable def box489 : List (Fin 30) := [4,8,12,18,19,20,26]
private noncomputable def leaf106 : SignCertificate.Tree 30 := .leaf [(30,box264),(30,box483),(30,box484),(210,box401),(30,box485),(270,box482),(30,box486),(60,box255),(90,box226),(60,box487),(30,box488),(30,box489)] [] 210
private theorem checked106 : leaf106.checkCount tally 6 475020 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 29 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box490 : List (Fin 30) := [1,6,8,12,14,23,27]
private noncomputable def pos107 := box490 :: pos105
private noncomputable def neg107 := box490 :: neg90
private noncomputable def mask107 := fullMask 1 box490 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box490 ||| a) eq105
private noncomputable def box491 : List (Fin 30) := [5,7,15,18,20,21,24]
private noncomputable def box492 : List (Fin 30) := [2,4,11,16,19,25,29]
private noncomputable def box493 : List (Fin 30) := [2,4,11,17,20,24,29]
private noncomputable def box494 : List (Fin 30) := [3,5,9,14,19,24,29]
private noncomputable def box495 : List (Fin 30) := [4,7,11,17,19,21,26]
private noncomputable def box496 : List (Fin 30) := [3,7,13,17,20,22,25]
private noncomputable def box497 : List (Fin 30) := [2,5,9,19,20,23,29]
private noncomputable def box498 : List (Fin 30) := [3,5,11,17,20,22,28]
private noncomputable def box499 : List (Fin 30) := [2,4,9,16,20,26,29]
private noncomputable def box500 : List (Fin 30) := [2,5,8,18,19,25,29]
private noncomputable def box501 : List (Fin 30) := [4,5,9,16,17,24,29]
private noncomputable def leaf108 : SignCertificate.Tree 30 := .leaf [(90,box264),(270,box490),(30,box491),(30,box492),(120,box401),(30,box493),(30,box494),(90,box495),(30,box496),(30,box497),(60,box498),(30,box499),(30,box500),(30,box501)] [] 210
private theorem checked108 : leaf108.checkCount tally 6 475020 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 29 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box502 : List (Fin 30) := [2,4,7,9,19,23,29]
private noncomputable def pos109 := box502 :: pos107
private noncomputable def neg109 := box502 :: neg90
private noncomputable def mask109 : Nat := unionDigits% 30 1 1 mask93 [1,2,6,8,16,27,28] [3,5,8,11,16,20,26] [4,5,7,9,12,19,29] [1,3,7,12,18,22,29] [2,4,6,14,17,19,29] [2,4,6,11,19,24,27] [1,6,8,12,14,23,27] [2,4,7,9,19,23,29]
private theorem cached109 : fullMask 1 box502 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box502 ||| a) eq107).trans cached109
private noncomputable def box503 : List (Fin 30) := [5,8,12,15,16,20,27]
private noncomputable def box504 : List (Fin 30) := [5,8,11,15,19,20,26]
private noncomputable def box505 : List (Fin 30) := [6,8,12,15,18,22,24]
private noncomputable def box506 : List (Fin 30) := [5,8,12,16,19,21,24]
private noncomputable def box507 : List (Fin 30) := [3,8,12,13,18,21,28]
private noncomputable def box508 : List (Fin 30) := [5,6,13,14,19,21,27]
private noncomputable def box509 : List (Fin 30) := [3,5,12,14,20,23,28]
private noncomputable def box510 : List (Fin 30) := [5,8,13,16,18,21,24]
private noncomputable def leaf110 : SignCertificate.Tree 30 := .leaf [(270,box264),(420,box502),(240,box401),(270,box255),(30,box503),(60,box504),(90,box505),(90,box506),(30,box507),(60,box508),(120,box509),(60,box510),(60,box226)] [] 420
private theorem checked110 : leaf110.checkCount tally 6 475020 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 29 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box511 : List (Fin 30) := [5,7,11,13,14,18,22]
private noncomputable def pos111 := box511 :: pos109
private noncomputable def neg111 := box511 :: neg90
private noncomputable def mask111 := fullMask 1 box511 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box511 ||| a) eq109
private noncomputable def box512 : List (Fin 30) := [2,4,12,16,20,24,29]
private noncomputable def box513 : List (Fin 30) := [2,8,12,18,20,23,25]
private noncomputable def box514 : List (Fin 30) := [2,4,8,20,24,25,28]
private noncomputable def box515 : List (Fin 30) := [2,4,8,17,22,25,29]
private noncomputable def box516 : List (Fin 30) := [2,6,8,18,20,23,29]
private noncomputable def box517 : List (Fin 30) := [1,4,11,19,22,24,29]
private noncomputable def box518 : List (Fin 30) := [2,7,9,17,20,24,27]
private noncomputable def box519 : List (Fin 30) := [2,7,8,15,20,24,29]
private noncomputable def box520 : List (Fin 30) := [2,4,11,19,21,24,28]
private noncomputable def box521 : List (Fin 30) := [2,4,10,18,20,24,29]
private noncomputable def box522 : List (Fin 30) := [4,8,9,12,20,22,28]
private noncomputable def box523 : List (Fin 30) := [3,8,9,12,20,23,28]
private noncomputable def box524 : List (Fin 30) := [4,8,9,14,19,24,26]
private noncomputable def leaf112 : SignCertificate.Tree 30 := .leaf [(390,box264),(450,box511),(90,box512),(300,box255),(60,box513),(30,box514),(30,box515),(90,box516),(150,box517),(30,box518),(30,box519),(30,box520),(30,box521),(30,box522),(30,box523),(30,box524)] [] 420
private theorem checked112 : leaf112.checkCount tally 6 475020 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 29 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box525 : List (Fin 30) := [1,3,5,12,20,26,29]
private noncomputable def pos113 := box525 :: pos111
private noncomputable def neg113 := box525 :: neg90
private noncomputable def mask113 := fullMask 1 box525 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box525 ||| a) eq111
private noncomputable def box526 : List (Fin 30) := [2,8,11,14,18,24,27]
private noncomputable def box527 : List (Fin 30) := [4,8,11,17,19,22,24]
private noncomputable def box528 : List (Fin 30) := [2,7,10,17,19,23,27]
private noncomputable def box529 : List (Fin 30) := [2,8,10,15,17,23,28]
private noncomputable def box530 : List (Fin 30) := [4,8,11,14,18,20,27]
private noncomputable def box531 : List (Fin 30) := [6,7,10,14,17,21,27]
private noncomputable def box532 : List (Fin 30) := [3,9,14,16,20,21,24]
private noncomputable def box533 : List (Fin 30) := [7,8,14,15,17,21,24]
private noncomputable def box534 : List (Fin 30) := [2,7,9,14,21,23,28]
private noncomputable def box535 : List (Fin 30) := [2,7,14,16,20,21,27]
private noncomputable def box536 : List (Fin 30) := [4,7,11,15,16,21,28]
private noncomputable def box537 : List (Fin 30) := [4,9,13,15,19,21,24]
private noncomputable def box538 : List (Fin 30) := [4,8,11,15,21,23,24]
private noncomputable def box539 : List (Fin 30) := [4,8,13,16,18,22,24]
private noncomputable def box540 : List (Fin 30) := [5,7,13,16,18,23,24]
private noncomputable def box541 : List (Fin 30) := [2,6,12,16,19,23,27]
private noncomputable def box542 : List (Fin 30) := [2,6,11,15,18,22,29]
private noncomputable def box543 : List (Fin 30) := [4,6,11,15,18,22,27]
private noncomputable def leaf114 : SignCertificate.Tree 30 := .leaf [(90,box526),(690,box255),(1020,box525),(390,box527),(480,box528),(150,box529),(390,box401),(60,box530),(210,box531),(30,box532),(30,box533),(180,box534),(90,box535),(30,box536),(150,box537),(180,box538),(150,box539),(30,box540),(30,box541),(30,box542),(90,box543)] [] 1050
private theorem checked114 : leaf114.checkCount tally 6 475020 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 29 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box544 : List (Fin 30) := [2,7,11,14,18,22,24]
private noncomputable def pos115 := box544 :: pos113
private noncomputable def neg115 := box544 :: neg90
private noncomputable def mask115 := fullMask 1 box544 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box544 ||| a) eq113
private noncomputable def box545 : List (Fin 30) := [1,5,8,17,20,26,29]
private noncomputable def box546 : List (Fin 30) := [3,5,8,17,20,23,28]
private noncomputable def box547 : List (Fin 30) := [1,6,12,15,19,23,29]
private noncomputable def box548 : List (Fin 30) := [3,4,12,15,18,23,29]
private noncomputable def box549 : List (Fin 30) := [4,5,10,14,20,23,27]
private noncomputable def box550 : List (Fin 30) := [3,8,9,12,19,21,29]
private noncomputable def box551 : List (Fin 30) := [3,5,10,15,20,21,29]
private noncomputable def box552 : List (Fin 30) := [3,8,12,15,19,21,25]
private noncomputable def box553 : List (Fin 30) := [5,8,12,13,18,20,26]
private noncomputable def leaf116 : SignCertificate.Tree 30 := .leaf [(120,box264),(30,box226),(180,box255),(210,box544),(60,box545),(30,box546),(30,box547),(60,box548),(60,box549),(30,box550),(30,box551),(30,box552),(30,box553)] [] 210
private theorem checked116 : leaf116.checkCount tally 6 475020 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 29 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box554 : List (Fin 30) := [2,3,11,14,20,23,27]
private noncomputable def pos117 := box554 :: pos115
private noncomputable def neg117 := box554 :: neg90
private noncomputable def mask117 := fullMask 1 box554 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box554 ||| a) eq115
private noncomputable def box555 : List (Fin 30) := [5,8,10,12,19,21,26]
private noncomputable def box556 : List (Fin 30) := [5,7,8,17,19,22,26]
private noncomputable def box557 : List (Fin 30) := [4,8,11,16,18,19,26]
private noncomputable def box558 : List (Fin 30) := [1,5,11,15,19,24,29]
private noncomputable def box559 : List (Fin 30) := [4,7,12,17,19,22,24]
private noncomputable def box560 : List (Fin 30) := [1,5,10,18,20,24,28]
private noncomputable def box561 : List (Fin 30) := [5,7,8,12,18,21,29]
private noncomputable def box562 : List (Fin 30) := [1,4,12,17,21,24,28]
private noncomputable def box563 : List (Fin 30) := [4,7,10,15,17,22,26]
private noncomputable def box564 : List (Fin 30) := [4,8,10,14,18,21,26]
private noncomputable def box565 : List (Fin 30) := [1,7,8,18,20,23,29]
private noncomputable def box566 : List (Fin 30) := [1,4,9,18,21,24,29]
private noncomputable def box567 : List (Fin 30) := [1,7,12,17,21,23,26]
private noncomputable def box568 : List (Fin 30) := [1,8,11,15,19,21,29]
private noncomputable def box569 : List (Fin 30) := [4,6,10,16,18,22,26]
private noncomputable def box570 : List (Fin 30) := [1,8,10,15,19,23,28]
private noncomputable def box571 : List (Fin 30) := [2,6,8,15,18,24,29]
private noncomputable def leaf118 : SignCertificate.Tree 30 := .leaf [(90,box264),(180,box401),(660,box255),(750,box554),(90,box555),(210,box556),(30,box557),(270,box558),(150,box559),(60,box560),(210,box561),(90,box562),(210,box563),(90,box564),(30,box565),(180,box566),(30,box567),(60,box568),(90,box569),(30,box570),(90,box571)] [] 840
private theorem checked118 : leaf118.checkCount tally 6 475020 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 29 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box572 : List (Fin 30) := [2,5,8,18,20,23,27]
private noncomputable def pos119 := box572 :: pos117
private noncomputable def neg119 := box572 :: neg90
private noncomputable def mask119 := fullMask 1 box572 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box572 ||| a) eq117
private noncomputable def box573 : List (Fin 30) := [1,7,9,13,20,23,29]
private noncomputable def box574 : List (Fin 30) := [3,7,11,12,17,21,28]
private noncomputable def box575 : List (Fin 30) := [4,6,10,14,20,23,25]
private noncomputable def box576 : List (Fin 30) := [3,6,10,14,20,23,26]
private noncomputable def box577 : List (Fin 30) := [3,6,9,14,20,24,26]
private noncomputable def box578 : List (Fin 30) := [1,4,12,16,19,24,29]
private noncomputable def box579 : List (Fin 30) := [1,4,8,18,21,24,29]
private noncomputable def box580 : List (Fin 30) := [1,5,11,14,21,23,29]
private noncomputable def box581 : List (Fin 30) := [1,7,12,14,17,24,28]
private noncomputable def box582 : List (Fin 30) := [1,6,11,15,19,22,29]
private noncomputable def box583 : List (Fin 30) := [3,7,11,15,18,21,26]
private noncomputable def box584 : List (Fin 30) := [4,7,10,11,19,24,26]
private noncomputable def box585 : List (Fin 30) := [4,7,10,12,19,22,26]
private noncomputable def box586 : List (Fin 30) := [4,7,12,15,19,22,24]
private noncomputable def box587 : List (Fin 30) := [2,5,12,15,19,24,27]
private noncomputable def box588 : List (Fin 30) := [3,6,12,14,17,22,27]
private noncomputable def box589 : List (Fin 30) := [3,5,11,14,15,23,29]
private noncomputable def box590 : List (Fin 30) := [2,4,12,15,17,24,29]
private noncomputable def box591 : List (Fin 30) := [4,9,11,14,19,21,24]
private noncomputable def box592 : List (Fin 30) := [2,5,10,14,20,22,29]
private noncomputable def box593 : List (Fin 30) := [3,7,11,14,20,21,26]
private noncomputable def box594 : List (Fin 30) := [1,7,9,14,19,23,29]
private noncomputable def box595 : List (Fin 30) := [3,8,10,14,17,22,26]
private noncomputable def leaf120 : SignCertificate.Tree 30 := .leaf [(5130,box401),(4200,box264),(13140,box572),(120,box573),(2700,box574),(120,box575),(870,box576),(630,box577),(3360,box578),(2940,box579),(960,box580),(13650,box255),(2550,box581),(3240,box582),(2820,box583),(900,box584),(4230,box585),(1500,box586),(1170,box587),(390,box588),(2040,box589),(3000,box590),(2850,box591),(1590,box592),(2430,box593),(1650,box594),(2820,box595)] [] 18900
private theorem checked120 : leaf120.checkCount tally 6 475020 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 29 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box596 : List (Fin 30) := [1,5,14,17,19,23,25]
private noncomputable def box597 : List (Fin 30) := [1,5,14,16,18,22,27]
private noncomputable def box598 : List (Fin 30) := [1,5,13,17,19,24,25]
private noncomputable def box599 : List (Fin 30) := [1,5,13,16,18,21,28]
private noncomputable def box600 : List (Fin 30) := [2,5,15,18,19,21,24]
private noncomputable def box601 : List (Fin 30) := [7,8,10,11,15,16,27]
private noncomputable def box602 : List (Fin 30) := [7,9,10,12,13,16,27]
private noncomputable def box603 : List (Fin 30) := [4,7,10,12,14,16,29]
private noncomputable def box604 : List (Fin 30) := [0,6,9,13,17,27,28]
private noncomputable def box605 : List (Fin 30) := [0,6,9,14,19,25,28]
private noncomputable def box606 : List (Fin 30) := [0,6,9,15,22,23,28]
private noncomputable def box607 : List (Fin 30) := [0,6,9,18,21,24,27]
private noncomputable def box608 : List (Fin 30) := [0,6,10,15,17,25,28]
private noncomputable def box609 : List (Fin 30) := [2,3,10,20,22,23,27]
private noncomputable def box610 : List (Fin 30) := [2,3,12,13,21,22,29]
private noncomputable def box611 : List (Fin 30) := [5,6,8,11,17,22,26]
private noncomputable def box612 : List (Fin 30) := [3,6,8,10,20,25,26]
private noncomputable def box613 : List (Fin 30) := [4,6,8,10,18,24,26]
private noncomputable def leaf121 : SignCertificate.Tree 30 := .leaf [(810,box596),(60,box597),(390,box598),(420,box599),(210,box600),(180,box601),(30,box602),(990,box603),(180,box604),(870,box605),(30,box606),(390,box607),(210,box608),(840,box609),(660,box610),(90,box611),(150,box612),(690,box613)] [] 1680
private theorem checked121 : leaf121.checkCount tally 6 475020 mask119 pos119 neg90 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 29 6 pos119 neg90 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf121 thresholdOK eq119 checked121
private theorem ok119 : SignCertificate.Excludes 29 6 pos117 neg90 := SignCertificate.splitExcludes box572 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 29 6 pos115 neg90 := SignCertificate.splitExcludes box554 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 29 6 pos113 neg90 := SignCertificate.splitExcludes box544 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 29 6 pos111 neg90 := SignCertificate.splitExcludes box525 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 29 6 pos109 neg90 := SignCertificate.splitExcludes box511 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 29 6 pos107 neg90 := SignCertificate.splitExcludes box502 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 29 6 pos105 neg90 := SignCertificate.splitExcludes box490 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 29 6 pos103 neg90 := SignCertificate.splitExcludes box482 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 29 6 pos101 neg90 := SignCertificate.splitExcludes box470 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 29 6 pos99 neg90 := SignCertificate.splitExcludes box458 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 29 6 pos97 neg90 := SignCertificate.splitExcludes box449 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 29 6 pos95 neg90 := SignCertificate.splitExcludes box440 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 29 6 pos93 neg90 := SignCertificate.splitExcludes box424 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 29 6 pos91 neg90 := SignCertificate.splitExcludes box409 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 29 6 pos76 neg90 := SignCertificate.splitExcludes box402 (by decide) ok93 ok92
private noncomputable def box614 : List (Fin 30) := [4,7,11,13,15,19,23]
private noncomputable def pos122 := box614 :: pos90
private noncomputable def neg122 := box614 :: neg61
private noncomputable def mask122 : Nat := unionDigits% 30 1 1 mask64 [2,7,11,14,18,20,23] [4,6,8,12,15,20,24] [2,4,7,11,14,19,28] [1,3,4,10,15,23,29] [1,3,8,14,17,22,27] [0,3,5,14,21,24,29] [0,10,13,15,17,22,25] [4,7,11,13,15,19,23]
private theorem cached122 : fullMask 1 box614 ||| mask90 = mask122 := by decide +kernel
private theorem eq122 : fullUnion 1 pos122 = mask122 := (congrArg (fun a => fullMask 1 box614 ||| a) eq90).trans cached122
private noncomputable def box615 : List (Fin 30) := [2,7,12,15,18,22,29]
private noncomputable def box616 : List (Fin 30) := [2,5,9,18,22,24,28]
private noncomputable def box617 : List (Fin 30) := [2,5,8,17,21,24,29]
private noncomputable def box618 : List (Fin 30) := [1,5,12,16,22,24,29]
private noncomputable def box619 : List (Fin 30) := [2,6,12,17,18,22,29]
private noncomputable def box620 : List (Fin 30) := [2,7,10,12,18,25,29]
private noncomputable def leaf123 : SignCertificate.Tree 30 := .leaf [(30,box615),(210,box264),(270,box614),(180,box255),(30,box616),(90,box617),(30,box618),(30,box619),(30,box620)] [] 210
private theorem checked123 : leaf123.checkCount tally 6 475020 mask90 pos90 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 29 6 pos90 neg122 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf123 thresholdOK eq90 checked123
private noncomputable def box621 : List (Fin 30) := [3,4,11,15,20,21,22]
private noncomputable def pos124 := box621 :: pos122
private noncomputable def neg124 := box621 :: neg61
private noncomputable def mask124 := fullMask 1 box621 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box621 ||| a) eq122
private noncomputable def box622 : List (Fin 30) := [4,7,8,12,18,24,29]
private noncomputable def box623 : List (Fin 30) := [2,5,8,14,19,26,29]
private noncomputable def box624 : List (Fin 30) := [2,6,10,14,18,24,29]
private noncomputable def box625 : List (Fin 30) := [2,7,10,13,19,23,29]
private noncomputable def box626 : List (Fin 30) := [2,8,10,12,23,24,28]
private noncomputable def box627 : List (Fin 30) := [5,7,10,14,19,22,27]
private noncomputable def box628 : List (Fin 30) := [5,7,9,14,19,23,27]
private noncomputable def leaf125 : SignCertificate.Tree 30 := .leaf [(180,box264),(690,box621),(600,box255),(360,box226),(30,box622),(210,box623),(330,box624),(60,box625),(150,box254),(30,box626),(60,box627),(30,box628)] [(30,box401)] 630
private theorem checked125 : leaf125.checkCount tally 6 475020 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 29 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box629 : List (Fin 30) := [2,5,6,11,13,20,29]
private noncomputable def pos126 := box629 :: pos124
private noncomputable def neg126 := box629 :: neg61
private noncomputable def mask126 := fullMask 1 box629 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box629 ||| a) eq124
private noncomputable def box630 : List (Fin 30) := [4,8,14,16,19,22,25]
private noncomputable def box631 : List (Fin 30) := [3,8,10,15,22,23,26]
private noncomputable def box632 : List (Fin 30) := [4,10,15,17,19,23,24]
private noncomputable def box633 : List (Fin 30) := [3,4,9,18,23,24,28]
private noncomputable def box634 : List (Fin 30) := [4,9,15,18,21,22,24]
private noncomputable def box635 : List (Fin 30) := [3,8,10,14,18,22,28]
private noncomputable def box636 : List (Fin 30) := [4,10,14,17,21,22,24]
private noncomputable def box637 : List (Fin 30) := [3,6,8,14,21,24,28]
private noncomputable def leaf127 : SignCertificate.Tree 30 := .leaf [(300,box264),(60,box630),(30,box631),(270,box255),(630,box629),(60,box632),(390,box226),(150,box633),(210,box634),(300,box254),(90,box635),(150,box636),(60,box637)] [] 630
private theorem checked127 : leaf127.checkCount tally 6 475020 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 29 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box638 : List (Fin 30) := [2,5,10,12,15,20,26]
private noncomputable def pos128 := box638 :: pos126
private noncomputable def neg128 := box638 :: neg61
private noncomputable def mask128 := fullMask 1 box638 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box638 ||| a) eq126
private noncomputable def box639 : List (Fin 30) := [1,7,9,18,21,23,29]
private noncomputable def box640 : List (Fin 30) := [1,4,9,19,22,25,29]
private noncomputable def box641 : List (Fin 30) := [2,4,8,20,22,24,29]
private noncomputable def box642 : List (Fin 30) := [3,6,8,16,19,24,28]
private noncomputable def box643 : List (Fin 30) := [1,8,11,17,19,24,28]
private noncomputable def box644 : List (Fin 30) := [1,4,12,19,21,24,29]
private noncomputable def box645 : List (Fin 30) := [4,7,11,18,20,23,25]
private noncomputable def leaf129 : SignCertificate.Tree 30 := .leaf [(330,box638),(60,box639),(30,box640),(90,box226),(120,box255),(30,box641),(60,box642),(30,box643),(90,box644),(60,box645)] [] 210
private theorem checked129 : leaf129.checkCount tally 6 475020 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 29 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box646 : List (Fin 30) := [2,4,10,12,18,22,25]
private noncomputable def pos130 := box646 :: pos128
private noncomputable def neg130 := box646 :: neg61
private noncomputable def mask130 := fullMask 1 box646 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box646 ||| a) eq128
private noncomputable def box647 : List (Fin 30) := [1,8,13,15,17,24,29]
private noncomputable def box648 : List (Fin 30) := [3,7,9,15,19,21,29]
private noncomputable def box649 : List (Fin 30) := [1,7,8,18,21,24,29]
private noncomputable def box650 : List (Fin 30) := [1,6,9,17,20,24,29]
private noncomputable def box651 : List (Fin 30) := [1,5,9,20,21,24,29]
private noncomputable def box652 : List (Fin 30) := [3,8,11,14,19,21,28]
private noncomputable def box653 : List (Fin 30) := [1,7,11,17,20,24,28]
private noncomputable def box654 : List (Fin 30) := [3,6,14,15,17,21,29]
private noncomputable def box655 : List (Fin 30) := [3,6,7,17,20,23,29]
private noncomputable def leaf131 : SignCertificate.Tree 30 := .leaf [(30,box264),(2460,box646),(300,box647),(420,box226),(1020,box255),(120,box648),(570,box649),(300,box650),(30,box651),(450,box142),(180,box652),(270,box653),(90,box654),(60,box655)] [] 1470
private theorem checked131 : leaf131.checkCount tally 6 475020 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 29 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box656 : List (Fin 30) := [1,5,8,11,17,21,28]
private noncomputable def pos132 := box656 :: pos130
private noncomputable def neg132 := box656 :: neg61
private noncomputable def mask132 := fullMask 1 box656 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box656 ||| a) eq130
private noncomputable def box657 : List (Fin 30) := [3,7,14,16,20,24,25]
private noncomputable def box658 : List (Fin 30) := [3,12,14,15,18,24,25]
private noncomputable def box659 : List (Fin 30) := [4,11,13,14,18,20,27]
private noncomputable def box660 : List (Fin 30) := [4,9,14,17,19,23,24]
private noncomputable def box661 : List (Fin 30) := [4,10,14,17,19,22,24]
private noncomputable def box662 : List (Fin 30) := [4,12,14,16,19,22,24]
private noncomputable def box663 : List (Fin 30) := [4,9,13,18,20,22,24]
private noncomputable def box664 : List (Fin 30) := [2,4,13,19,23,24,27]
private noncomputable def box665 : List (Fin 30) := [2,4,9,15,20,25,29]
private noncomputable def box666 : List (Fin 30) := [3,6,10,15,20,23,27]
private noncomputable def box667 : List (Fin 30) := [3,7,10,14,20,23,27]
private noncomputable def box668 : List (Fin 30) := [4,6,10,14,20,23,27]
private noncomputable def box669 : List (Fin 30) := [4,7,13,15,16,23,27]
private noncomputable def box670 : List (Fin 30) := [3,4,10,16,20,23,29]
private noncomputable def leaf133 : SignCertificate.Tree 30 := .leaf [(420,box264),(1890,box656),(150,box657),(60,box658),(690,box254),(30,box659),(30,box660),(60,box661),(390,box662),(30,box663),(60,box664),(150,box665),(120,box666),(180,box667),(150,box668),(30,box669),(120,box670)] [(60,box5)] 1050
private theorem checked133 : leaf133.checkCount tally 6 475020 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 29 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box671 : List (Fin 30) := [1,2,4,11,19,26,29]
private noncomputable def pos134 := box671 :: pos132
private noncomputable def neg134 := box671 :: neg61
private noncomputable def mask134 := fullMask 1 box671 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box671 ||| a) eq132
private noncomputable def box672 : List (Fin 30) := [5,8,13,16,20,22,24]
private noncomputable def box673 : List (Fin 30) := [5,9,12,17,18,23,24]
private noncomputable def box674 : List (Fin 30) := [5,9,12,15,20,23,24]
private noncomputable def box675 : List (Fin 30) := [7,10,12,15,20,21,24]
private noncomputable def box676 : List (Fin 30) := [3,7,10,15,21,22,27]
private noncomputable def box677 : List (Fin 30) := [3,7,10,14,17,23,28]
private noncomputable def box678 : List (Fin 30) := [3,8,10,14,18,23,27]
private noncomputable def box679 : List (Fin 30) := [6,12,14,15,18,21,24]
private noncomputable def box680 : List (Fin 30) := [3,7,12,15,18,21,28]
private noncomputable def box681 : List (Fin 30) := [5,6,14,17,20,22,25]
private noncomputable def box682 : List (Fin 30) := [5,7,13,17,20,21,25]
private noncomputable def leaf135 : SignCertificate.Tree 30 := .leaf [(210,box671),(60,box226),(150,box255),(90,box672),(30,box673),(30,box674),(30,box675),(90,box676),(30,box677),(60,box678),(30,box679),(30,box680),(30,box681),(30,box682)] [] 210
private theorem checked135 : leaf135.checkCount tally 6 475020 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 29 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box683 : List (Fin 30) := [2,4,5,12,19,21,29]
private noncomputable def pos136 := box683 :: pos134
private noncomputable def neg136 := box683 :: neg61
private noncomputable def mask136 := fullMask 1 box683 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box683 ||| a) eq134
private noncomputable def box684 : List (Fin 30) := [6,7,10,17,18,24,25]
private noncomputable def box685 : List (Fin 30) := [7,9,13,14,18,23,24]
private noncomputable def box686 : List (Fin 30) := [7,10,13,15,18,21,24]
private noncomputable def box687 : List (Fin 30) := [3,10,14,17,21,22,24]
private noncomputable def box688 : List (Fin 30) := [1,8,11,16,20,23,28]
private noncomputable def box689 : List (Fin 30) := [3,6,11,15,20,24,26]
private noncomputable def box690 : List (Fin 30) := [3,8,10,15,20,23,26]
private noncomputable def box691 : List (Fin 30) := [5,8,11,16,21,23,24]
private noncomputable def box692 : List (Fin 30) := [7,9,11,15,20,22,24]
private noncomputable def box693 : List (Fin 30) := [3,10,11,14,21,22,26]
private noncomputable def box694 : List (Fin 30) := [6,8,11,13,18,22,26]
private noncomputable def leaf137 : SignCertificate.Tree 30 := .leaf [(510,box264),(1890,box683),(60,box684),(1830,box255),(90,box685),(60,box686),(90,box687),(60,box688),(1380,box226),(840,box689),(300,box690),(60,box691),(690,box692),(150,box693),(90,box694)] [] 1890
private theorem checked137 : leaf137.checkCount tally 6 475020 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 29 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box695 : List (Fin 30) := [1,3,7,17,20,23,27]
private noncomputable def pos138 := box695 :: pos136
private noncomputable def neg138 := box695 :: neg61
private noncomputable def mask138 : Nat := unionDigits% 30 1 1 mask122 [3,4,11,15,20,21,22] [2,5,6,11,13,20,29] [2,5,10,12,15,20,26] [2,4,10,12,18,22,25] [1,5,8,11,17,21,28] [1,2,4,11,19,26,29] [2,4,5,12,19,21,29] [1,3,7,17,20,23,27]
private theorem cached138 : fullMask 1 box695 ||| mask136 = mask138 := by decide +kernel
private theorem eq138 : fullUnion 1 pos138 = mask138 := (congrArg (fun a => fullMask 1 box695 ||| a) eq136).trans cached138
private noncomputable def box696 : List (Fin 30) := [3,6,9,13,19,22,29]
private noncomputable def box697 : List (Fin 30) := [2,9,10,18,19,24,26]
private noncomputable def box698 : List (Fin 30) := [2,8,11,15,19,22,28]
private noncomputable def box699 : List (Fin 30) := [2,5,10,12,22,24,29]
private noncomputable def box700 : List (Fin 30) := [4,6,11,15,18,21,28]
private noncomputable def box701 : List (Fin 30) := [4,8,11,16,18,21,26]
private noncomputable def box702 : List (Fin 30) := [4,9,11,15,18,21,26]
private noncomputable def box703 : List (Fin 30) := [4,5,11,14,18,22,29]
private noncomputable def box704 : List (Fin 30) := [2,5,11,13,19,24,29]
private noncomputable def box705 : List (Fin 30) := [5,10,12,14,21,22,24]
private noncomputable def box706 : List (Fin 30) := [4,8,12,14,18,22,26]
private noncomputable def box707 : List (Fin 30) := [4,8,14,17,19,22,24]
private noncomputable def box708 : List (Fin 30) := [4,10,12,14,19,22,25]
private noncomputable def box709 : List (Fin 30) := [5,8,10,14,18,22,26]
private noncomputable def box710 : List (Fin 30) := [6,10,12,15,19,21,24]
private noncomputable def box711 : List (Fin 30) := [2,8,10,15,19,21,29]
private noncomputable def leaf139 : SignCertificate.Tree 30 := .leaf [(120,box264),(60,box696),(5250,box695),(30,box697),(60,box698),(900,box699),(450,box254),(4680,box255),(390,box700),(450,box701),(1500,box702),(30,box703),(2820,box704),(1230,box705),(2430,box706),(150,box707),(120,box708),(270,box709),(120,box710),(1440,box711)] [] 5250
private theorem checked139 : leaf139.checkCount tally 6 475020 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 29 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box712 : List (Fin 30) := [2,4,7,14,17,23,27]
private noncomputable def pos140 := box712 :: pos138
private noncomputable def neg140 := box712 :: neg61
private noncomputable def mask140 := fullMask 1 box712 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box712 ||| a) eq138
private noncomputable def box713 : List (Fin 30) := [3,8,11,12,18,22,28]
private noncomputable def box714 : List (Fin 30) := [2,9,11,18,20,22,26]
private noncomputable def box715 : List (Fin 30) := [1,7,10,13,20,24,29]
private noncomputable def box716 : List (Fin 30) := [1,5,11,19,20,23,29]
private noncomputable def box717 : List (Fin 30) := [3,6,12,18,19,22,26]
private noncomputable def box718 : List (Fin 30) := [3,9,12,15,18,21,26]
private noncomputable def box719 : List (Fin 30) := [5,8,11,12,20,22,26]
private noncomputable def box720 : List (Fin 30) := [1,9,10,15,21,22,29]
private noncomputable def box721 : List (Fin 30) := [3,5,9,14,20,22,29]
private noncomputable def box722 : List (Fin 30) := [5,8,12,17,19,21,24]
private noncomputable def box723 : List (Fin 30) := [5,9,10,18,20,22,24]
private noncomputable def box724 : List (Fin 30) := [3,8,12,16,20,22,25]
private noncomputable def box725 : List (Fin 30) := [3,5,10,15,18,22,29]
private noncomputable def box726 : List (Fin 30) := [1,5,10,15,21,24,29]
private noncomputable def box727 : List (Fin 30) := [3,8,11,15,19,22,26]
private noncomputable def box728 : List (Fin 30) := [3,10,12,17,19,21,25]
private noncomputable def box729 : List (Fin 30) := [1,9,11,18,20,22,28]
private noncomputable def box730 : List (Fin 30) := [1,11,12,17,20,24,26]
private noncomputable def box731 : List (Fin 30) := [4,10,11,17,20,22,24]
private noncomputable def box732 : List (Fin 30) := [1,8,12,18,19,21,29]
private noncomputable def leaf141 : SignCertificate.Tree 30 := .leaf [(240,box264),(240,box713),(2940,box255),(3120,box712),(240,box714),(180,box254),(420,box715),(870,box716),(420,box717),(690,box718),(240,box719),(30,box720),(240,box721),(660,box722),(60,box723),(180,box724),(120,box725),(1170,box726),(1170,box727),(60,box728),(180,box729),(180,box730),(240,box731),(510,box732)] [] 3360
private theorem checked141 : leaf141.checkCount tally 6 475020 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 29 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box733 : List (Fin 30) := [1,5,15,17,19,21,24]
private noncomputable def pos142 := box733 :: pos140
private noncomputable def neg142 := box733 :: neg61
private noncomputable def mask142 := fullMask 1 box733 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box733 ||| a) eq140
private noncomputable def box734 : List (Fin 30) := [2,5,10,14,20,23,29]
private noncomputable def box735 : List (Fin 30) := [4,8,11,13,18,22,26]
private noncomputable def box736 : List (Fin 30) := [4,7,8,12,20,23,28]
private noncomputable def box737 : List (Fin 30) := [2,7,11,12,18,23,29]
private noncomputable def box738 : List (Fin 30) := [2,8,11,14,19,23,27]
private noncomputable def box739 : List (Fin 30) := [4,5,10,12,20,22,29]
private noncomputable def box740 : List (Fin 30) := [3,5,8,12,18,25,29]
private noncomputable def box741 : List (Fin 30) := [2,4,8,15,20,26,29]
private noncomputable def box742 : List (Fin 30) := [2,8,12,14,20,22,27]
private noncomputable def box743 : List (Fin 30) := [4,7,12,14,18,22,26]
private noncomputable def box744 : List (Fin 30) := [3,7,10,12,20,22,28]
private noncomputable def box745 : List (Fin 30) := [3,7,10,14,18,20,29]
private noncomputable def box746 : List (Fin 30) := [3,4,11,14,18,24,29]
private noncomputable def box747 : List (Fin 30) := [3,4,10,15,20,23,29]
private noncomputable def leaf143 : SignCertificate.Tree 30 := .leaf [(30,box734),(90,box735),(420,box255),(420,box733),(210,box264),(60,box736),(150,box737),(150,box738),(90,box739),(30,box740),(30,box741),(60,box742),(90,box743),(90,box744),(30,box745),(30,box746),(30,box747)] [(60,box401),(150,box5)] 420
private theorem checked143 : leaf143.checkCount tally 6 475020 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 29 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box748 : List (Fin 30) := [5,8,10,14,17,19,22]
private noncomputable def pos144 := box748 :: pos142
private noncomputable def neg144 := box748 :: neg61
private noncomputable def mask144 := fullMask 1 box748 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box748 ||| a) eq142
private noncomputable def box749 : List (Fin 30) := [2,7,11,13,19,24,27]
private noncomputable def box750 : List (Fin 30) := [2,4,7,18,23,24,29]
private noncomputable def box751 : List (Fin 30) := [2,4,11,15,20,23,29]
private noncomputable def box752 : List (Fin 30) := [2,3,12,15,21,24,29]
private noncomputable def box753 : List (Fin 30) := [1,6,12,13,22,24,28]
private noncomputable def box754 : List (Fin 30) := [1,6,12,15,21,23,28]
private noncomputable def box755 : List (Fin 30) := [1,9,12,15,20,23,27]
private noncomputable def box756 : List (Fin 30) := [4,7,12,14,15,23,27]
private noncomputable def box757 : List (Fin 30) := [4,7,8,12,19,24,27]
private noncomputable def box758 : List (Fin 30) := [4,7,12,16,20,23,24]
private noncomputable def box759 : List (Fin 30) := [3,7,9,12,19,24,27]
private noncomputable def box760 : List (Fin 30) := [1,5,12,14,19,24,29]
private noncomputable def box761 : List (Fin 30) := [1,4,14,15,20,24,29]
private noncomputable def box762 : List (Fin 30) := [1,7,12,18,21,24,26]
private noncomputable def box763 : List (Fin 30) := [4,7,13,15,21,23,24]
private noncomputable def box764 : List (Fin 30) := [2,7,11,15,20,24,26]
private noncomputable def box765 : List (Fin 30) := [3,5,7,15,18,24,29]
private noncomputable def box766 : List (Fin 30) := [3,4,7,15,22,24,29]
private noncomputable def box767 : List (Fin 30) := [3,7,11,13,20,23,26]
private noncomputable def leaf145 : SignCertificate.Tree 30 := .leaf [(300,box254),(2010,box255),(180,box749),(1650,box264),(2160,box748),(690,box750),(1140,box751),(180,box752),(60,box753),(240,box754),(30,box755),(30,box756),(150,box757),(120,box758),(270,box759),(60,box760),(60,box761),(210,box762),(30,box763),(120,box764),(90,box765),(90,box766),(30,box767)] [] 2310
private theorem checked145 : leaf145.checkCount tally 6 475020 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 29 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box768 : List (Fin 30) := [4,6,8,13,18,19,27]
private noncomputable def pos146 := box768 :: pos144
private noncomputable def neg146 := box768 :: neg61
private noncomputable def mask146 := fullMask 1 box768 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box768 ||| a) eq144
private noncomputable def box769 : List (Fin 30) := [2,7,8,14,17,23,29]
private noncomputable def box770 : List (Fin 30) := [5,9,11,16,18,21,24]
private noncomputable def box771 : List (Fin 30) := [1,4,10,15,20,24,29]
private noncomputable def box772 : List (Fin 30) := [2,5,11,15,19,23,28]
private noncomputable def box773 : List (Fin 30) := [2,5,11,14,20,23,28]
private noncomputable def box774 : List (Fin 30) := [3,5,11,17,21,24,25]
private noncomputable def box775 : List (Fin 30) := [3,7,11,14,18,22,26]
private noncomputable def box776 : List (Fin 30) := [2,10,12,15,20,22,25]
private noncomputable def box777 : List (Fin 30) := [2,5,12,15,17,22,29]
private noncomputable def box778 : List (Fin 30) := [2,7,12,17,20,23,25]
private noncomputable def box779 : List (Fin 30) := [1,5,10,14,19,24,29]
private noncomputable def box780 : List (Fin 30) := [1,5,9,15,21,23,29]
private noncomputable def box781 : List (Fin 30) := [5,8,12,14,19,22,24]
private noncomputable def box782 : List (Fin 30) := [4,9,11,16,18,22,24]
private noncomputable def box783 : List (Fin 30) := [3,7,9,12,17,22,28]
private noncomputable def box784 : List (Fin 30) := [1,7,11,15,17,24,28]
private noncomputable def box785 : List (Fin 30) := [1,7,11,14,19,23,28]
private noncomputable def box786 : List (Fin 30) := [1,8,11,14,21,22,28]
private noncomputable def box787 : List (Fin 30) := [3,8,12,15,17,21,26]
private noncomputable def box788 : List (Fin 30) := [4,9,12,15,19,21,24]
private noncomputable def box789 : List (Fin 30) := [2,5,11,17,21,24,26]
private noncomputable def box790 : List (Fin 30) := [2,8,12,14,20,22,26]
private noncomputable def box791 : List (Fin 30) := [2,8,11,15,20,22,26]
private noncomputable def leaf147 : SignCertificate.Tree 30 := .leaf [(510,box769),(60,box770),(4200,box255),(3210,box771),(4200,box768),(3390,box264),(1020,box772),(480,box773),(930,box774),(2820,box775),(60,box776),(990,box777),(3210,box778),(1740,box779),(1950,box780),(540,box781),(510,box782),(1200,box783),(810,box226),(240,box784),(420,box785),(840,box786),(60,box787),(480,box788),(690,box789),(1050,box790),(390,box791)] [] 8400
private theorem checked147 : leaf147.checkCount tally 6 475020 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 29 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box792 : List (Fin 30) := [1,9,12,18,20,22,25]
private noncomputable def box793 : List (Fin 30) := [2,4,8,15,19,23,29]
private noncomputable def box794 : List (Fin 30) := [2,10,16,17,18,21,24]
private noncomputable def box795 : List (Fin 30) := [4,5,8,12,14,24,29]
private noncomputable def box796 : List (Fin 30) := [3,5,8,11,14,25,29]
private noncomputable def box797 : List (Fin 30) := [3,4,6,13,21,26,28]
private noncomputable def box798 : List (Fin 30) := [4,7,12,14,15,21,27]
private noncomputable def box799 : List (Fin 30) := [1,7,10,15,19,23,27]
private noncomputable def box800 : List (Fin 30) := [3,5,7,13,20,22,29]
private noncomputable def box801 : List (Fin 30) := [5,6,11,16,19,22,24]
private noncomputable def box802 : List (Fin 30) := [5,7,10,11,19,22,26]
private noncomputable def box803 : List (Fin 30) := [4,5,11,17,20,21,26]
private noncomputable def box804 : List (Fin 30) := [4,5,10,16,19,22,26]
private noncomputable def box805 : List (Fin 30) := [2,9,13,15,18,20,26]
private noncomputable def box806 : List (Fin 30) := [2,7,9,14,17,24,27]
private noncomputable def box807 : List (Fin 30) := [3,6,11,14,18,20,28]
private noncomputable def box808 : List (Fin 30) := [2,6,11,13,18,20,29]
private noncomputable def box809 : List (Fin 30) := [2,7,11,14,17,24,26]
private noncomputable def box810 : List (Fin 30) := [1,5,10,14,19,24,28]
private noncomputable def box811 : List (Fin 30) := [1,3,10,13,22,24,29]
private noncomputable def box812 : List (Fin 30) := [1,3,12,16,21,24,28]
private noncomputable def leaf148 : SignCertificate.Tree 30 := .leaf [(4140,box792),(4980,box793),(660,box794),(1110,box795),(1290,box796),(810,box797),(1680,box798),(3600,box799),(2730,box226),(2250,box800),(1890,box801),(720,box802),(1020,box803),(1530,box804),(870,box805),(420,box806),(1830,box807),(900,box808),(3480,box809),(5700,box255),(1320,box810),(2700,box264),(600,box811),(1470,box812)] [] 11130
private theorem checked148 : leaf148.checkCount tally 6 475020 mask146 pos146 neg61 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 29 6 pos146 neg61 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf148 thresholdOK eq146 checked148
private theorem ok146 : SignCertificate.Excludes 29 6 pos144 neg61 := SignCertificate.splitExcludes box768 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 29 6 pos142 neg61 := SignCertificate.splitExcludes box748 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 29 6 pos140 neg61 := SignCertificate.splitExcludes box733 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 29 6 pos138 neg61 := SignCertificate.splitExcludes box712 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 29 6 pos136 neg61 := SignCertificate.splitExcludes box695 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 29 6 pos134 neg61 := SignCertificate.splitExcludes box683 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 29 6 pos132 neg61 := SignCertificate.splitExcludes box671 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 29 6 pos130 neg61 := SignCertificate.splitExcludes box656 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 29 6 pos128 neg61 := SignCertificate.splitExcludes box646 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 29 6 pos126 neg61 := SignCertificate.splitExcludes box638 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 29 6 pos124 neg61 := SignCertificate.splitExcludes box629 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 29 6 pos122 neg61 := SignCertificate.splitExcludes box621 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 29 6 pos90 neg61 := SignCertificate.splitExcludes box614 (by decide) ok124 ok123
private theorem ok90 : SignCertificate.Excludes 29 6 pos76 neg61 := SignCertificate.splitExcludes box401 (by decide) ok122 ok91
private theorem ok76 : SignCertificate.Excludes 29 6 pos74 neg61 := SignCertificate.splitExcludes box319 (by decide) ok90 ok77
private theorem ok74 : SignCertificate.Excludes 29 6 pos72 neg61 := SignCertificate.splitExcludes box309 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 29 6 pos70 neg61 := SignCertificate.splitExcludes box297 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 29 6 pos68 neg61 := SignCertificate.splitExcludes box291 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 29 6 pos66 neg61 := SignCertificate.splitExcludes box283 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 29 6 pos64 neg61 := SignCertificate.splitExcludes box278 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 29 6 pos62 neg61 := SignCertificate.splitExcludes box271 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 29 6 pos59 neg61 := SignCertificate.splitExcludes box265 (by decide) ok64 ok63
private theorem ok61 : SignCertificate.Excludes 29 6 pos59 neg58 := SignCertificate.splitExcludes box264 (by decide) region13 ok62
private theorem ok59 : SignCertificate.Excludes 29 6 pos55 neg58 := SignCertificate.splitExcludes box256 (by decide) ok61 ok60
private noncomputable def box813 : List (Fin 30) := [1,3,6,11,16,23,28]
private noncomputable def pos150 := box813 :: pos58
private noncomputable def neg150 := box813 :: neg57
private noncomputable def mask150 := fullMask 1 box813 ||| mask58
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box813 ||| a) eq58
private noncomputable def box814 : List (Fin 30) := [5,8,10,18,19,21,27]
private noncomputable def box815 : List (Fin 30) := [2,8,10,17,20,22,29]
private noncomputable def box816 : List (Fin 30) := [2,8,12,14,20,22,29]
private noncomputable def box817 : List (Fin 30) := [5,11,14,18,20,22,24]
private noncomputable def box818 : List (Fin 30) := [5,8,9,17,20,22,27]
private noncomputable def box819 : List (Fin 30) := [5,9,13,15,20,22,25]
private noncomputable def box820 : List (Fin 30) := [4,9,13,14,20,22,26]
private noncomputable def leaf151 : SignCertificate.Tree 30 := .leaf [(180,box254),(360,box813),(120,box814),(30,box815),(30,box816),(30,box226),(30,box817),(30,box818),(30,box819),(60,box820)] [] 210
private theorem checked151 : leaf151.checkCount tally 6 475020 mask58 pos58 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 29 6 pos58 neg150 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf151 thresholdOK eq58 checked151
private noncomputable def box821 : List (Fin 30) := [3,4,6,10,15,21,25]
private noncomputable def pos152 := box821 :: pos150
private noncomputable def neg152 := box821 :: neg57
private noncomputable def mask152 : Nat := unionDigits% 30 1 1 seedMask [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [0,6,9,13,16,25,28] [1,3,6,11,16,23,28] [3,4,6,10,15,21,25]
private theorem cached152 : fullMask 1 box821 ||| mask150 = mask152 := by decide +kernel
private theorem eq152 : fullUnion 1 pos152 = mask152 := (congrArg (fun a => fullMask 1 box821 ||| a) eq150).trans cached152
private noncomputable def box822 : List (Fin 30) := [1,7,12,14,21,28,29]
private noncomputable def box823 : List (Fin 30) := [2,9,11,14,20,24,28]
private noncomputable def box824 : List (Fin 30) := [2,5,11,14,20,26,29]
private noncomputable def box825 : List (Fin 30) := [1,6,14,18,22,24,29]
private noncomputable def box826 : List (Fin 30) := [2,7,11,17,19,22,29]
private noncomputable def box827 : List (Fin 30) := [2,7,9,19,22,24,28]
private noncomputable def leaf153 : SignCertificate.Tree 30 := .leaf [(30,box254),(270,box821),(30,box822),(30,box823),(330,box226),(90,box824),(30,box284),(30,box825),(30,box826),(30,box827)] [] 210
private theorem checked153 : leaf153.checkCount tally 6 475020 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 29 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box828 : List (Fin 30) := [2,4,6,11,14,20,28]
private noncomputable def pos154 := box828 :: pos152
private noncomputable def neg154 := box828 :: neg57
private noncomputable def mask154 := fullMask 1 box828 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box828 ||| a) eq152
private noncomputable def box829 : List (Fin 30) := [5,10,15,16,21,22,24]
private noncomputable def box830 : List (Fin 30) := [1,8,10,18,23,24,29]
private noncomputable def box831 : List (Fin 30) := [1,5,14,18,22,25,29]
private noncomputable def box832 : List (Fin 30) := [5,8,10,17,21,24,25]
private noncomputable def box833 : List (Fin 30) := [3,9,10,17,21,22,27]
private noncomputable def box834 : List (Fin 30) := [3,9,10,19,21,23,26]
private noncomputable def leaf155 : SignCertificate.Tree 30 := .leaf [(150,box254),(330,box828),(30,box829),(60,box830),(180,box226),(30,box831),(30,box832),(30,box833),(60,box834)] [] 210
private theorem checked155 : leaf155.checkCount tally 6 475020 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 29 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box835 : List (Fin 30) := [2,4,8,10,18,21,23]
private noncomputable def pos156 := box835 :: pos154
private noncomputable def neg156 := box835 :: neg57
private noncomputable def mask156 := fullMask 1 box835 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box835 ||| a) eq154
private noncomputable def box836 : List (Fin 30) := [5,6,12,14,17,24,28]
private noncomputable def box837 : List (Fin 30) := [1,6,12,14,23,27,29]
private noncomputable def box838 : List (Fin 30) := [1,6,11,16,22,26,29]
private noncomputable def box839 : List (Fin 30) := [1,6,13,15,20,28,29]
private noncomputable def box840 : List (Fin 30) := [3,9,12,14,16,26,28]
private noncomputable def box841 : List (Fin 30) := [3,6,9,14,17,28,29]
private noncomputable def box842 : List (Fin 30) := [3,11,14,16,17,22,27]
private noncomputable def box843 : List (Fin 30) := [1,5,11,17,22,27,29]
private noncomputable def leaf157 : SignCertificate.Tree 30 := .leaf [(420,box254),(90,box226),(600,box835),(120,box836),(30,box837),(30,box838),(150,box839),(60,box840),(90,box841),(90,box842),(120,box843)] [] 420
private theorem checked157 : leaf157.checkCount tally 6 475020 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 29 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf157 thresholdOK eq154 checked157
private theorem ok156 : SignCertificate.Excludes 29 6 pos154 neg57 := SignCertificate.splitExcludes box835 (by decide) region18 ok157
private theorem ok154 : SignCertificate.Excludes 29 6 pos152 neg57 := SignCertificate.splitExcludes box828 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 29 6 pos150 neg57 := SignCertificate.splitExcludes box821 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 29 6 pos58 neg57 := SignCertificate.splitExcludes box813 (by decide) ok152 ok151
private theorem ok58 : SignCertificate.Excludes 29 6 pos55 neg57 := SignCertificate.splitExcludes box255 (by decide) ok150 ok59
private noncomputable def box844 : List (Fin 30) := [3,4,7,10,14,20,25]
private noncomputable def pos159 := box844 :: pos57
private noncomputable def neg159 := box844 :: neg50
private noncomputable def mask159 := fullMask 1 box844 ||| mask57
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box844 ||| a) eq57
private noncomputable def box845 : List (Fin 30) := [2,6,9,17,21,26,28]
private noncomputable def box846 : List (Fin 30) := [1,6,14,19,21,24,29]
private noncomputable def box847 : List (Fin 30) := [2,6,11,13,19,26,29]
private noncomputable def box848 : List (Fin 30) := [2,6,12,17,21,22,29]
private noncomputable def box849 : List (Fin 30) := [1,5,11,20,22,26,29]
private noncomputable def box850 : List (Fin 30) := [2,5,11,15,21,24,29]
private noncomputable def box851 : List (Fin 30) := [2,6,10,15,22,25,28]
private noncomputable def box852 : List (Fin 30) := [1,6,15,18,22,26,28]
private noncomputable def leaf160 : SignCertificate.Tree 30 := .leaf [(30,box845),(330,box226),(270,box844),(30,box846),(30,box847),(60,box848),(30,box849),(60,box850),(30,box851),(30,box852)] [] 210
private theorem checked160 : leaf160.checkCount tally 6 475020 mask57 pos57 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 29 6 pos57 neg159 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf160 thresholdOK eq57 checked160
private noncomputable def box853 : List (Fin 30) := [1,4,6,10,15,22,28]
private noncomputable def pos161 := box853 :: pos159
private noncomputable def neg161 := box853 :: neg50
private noncomputable def mask161 : Nat := unionDigits% 30 1 1 seedMask [0,5,12,16,19,21,28] [1,4,7,10,14,19,23] [3,5,7,10,14,17,21] [1,2,5,7,17,21,29] [1,5,9,11,15,20,25] [0,7,12,15,19,25,26] [3,4,7,10,14,20,25] [1,4,6,10,15,22,28]
private theorem cached161 : fullMask 1 box853 ||| mask159 = mask161 := by decide +kernel
private theorem eq161 : fullUnion 1 pos161 = mask161 := (congrArg (fun a => fullMask 1 box853 ||| a) eq159).trans cached161
private noncomputable def box854 : List (Fin 30) := [3,9,12,14,21,25,26]
private noncomputable def box855 : List (Fin 30) := [8,14,16,17,19,20,25]
private noncomputable def box856 : List (Fin 30) := [3,11,16,18,20,21,26]
private noncomputable def leaf162 : SignCertificate.Tree 30 := .leaf [(210,box226),(150,box854),(420,box853),(60,box855),(60,box856)] [] 210
private theorem checked162 : leaf162.checkCount tally 6 475020 mask159 pos159 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 29 6 pos159 neg161 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf162 thresholdOK eq159 checked162
private noncomputable def box857 : List (Fin 30) := [1,4,7,14,17,21,26]
private noncomputable def pos163 := box857 :: pos161
private noncomputable def neg163 := box857 :: neg50
private noncomputable def mask163 := fullMask 1 box857 ||| mask161
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box857 ||| a) eq161
private noncomputable def box858 : List (Fin 30) := [2,6,9,13,23,25,29]
private noncomputable def box859 : List (Fin 30) := [3,9,13,18,20,24,25]
private noncomputable def box860 : List (Fin 30) := [5,8,10,11,18,24,29]
private noncomputable def box861 : List (Fin 30) := [3,9,10,11,20,25,29]
private noncomputable def box862 : List (Fin 30) := [6,10,11,14,20,24,25]
private noncomputable def box863 : List (Fin 30) := [3,6,11,13,21,24,28]
private noncomputable def box864 : List (Fin 30) := [3,6,9,13,19,25,29]
private noncomputable def box865 : List (Fin 30) := [3,6,11,13,17,25,29]
private noncomputable def leaf164 : SignCertificate.Tree 30 := .leaf [(30,box858),(210,box226),(390,box857),(30,box859),(30,box860),(30,box861),(30,box862),(60,box863),(30,box864),(60,box865)] [] 210
private theorem checked164 : leaf164.checkCount tally 6 475020 mask161 pos161 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 29 6 pos161 neg163 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf164 thresholdOK eq161 checked164
private noncomputable def box866 : List (Fin 30) := [0,6,10,14,20,24,28]
private noncomputable def pos165 := box866 :: pos163
private noncomputable def neg165 := box866 :: neg50
private noncomputable def mask165 := fullMask 1 box866 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box866 ||| a) eq163
private noncomputable def box867 : List (Fin 30) := [1,2,5,10,19,24,28]
private noncomputable def pos166 := box867 :: pos163
private noncomputable def neg166 := box867 :: neg165
private noncomputable def mask166 := fullMask 1 box867 ||| mask163
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box867 ||| a) eq163
private noncomputable def box868 : List (Fin 30) := [7,9,13,14,20,22,25]
private noncomputable def box869 : List (Fin 30) := [7,9,12,17,19,21,25]
private noncomputable def box870 : List (Fin 30) := [7,9,11,15,17,21,27]
private noncomputable def box871 : List (Fin 30) := [6,9,15,16,17,21,26]
private noncomputable def box872 : List (Fin 30) := [4,8,9,14,18,22,29]
private noncomputable def box873 : List (Fin 30) := [4,6,9,14,21,22,29]
private noncomputable def box874 : List (Fin 30) := [4,9,12,15,19,22,26]
private noncomputable def box875 : List (Fin 30) := [6,7,12,15,20,22,26]
private noncomputable def box876 : List (Fin 30) := [4,7,12,14,17,21,29]
private noncomputable def box877 : List (Fin 30) := [6,7,11,14,21,23,26]
private noncomputable def box878 : List (Fin 30) := [4,11,13,15,21,22,25]
private noncomputable def box879 : List (Fin 30) := [4,8,13,17,18,22,26]
private noncomputable def box880 : List (Fin 30) := [6,9,12,15,17,22,26]
private noncomputable def leaf167 : SignCertificate.Tree 30 := .leaf [(60,box868),(180,box869),(2910,box867),(120,box866),(120,box870),(1770,box226),(120,box871),(30,box872),(60,box873),(600,box874),(30,box875),(660,box876),(330,box877),(300,box878),(90,box879),(720,box880)] [] 1890
private theorem checked167 : leaf167.checkCount tally 6 475020 mask163 pos163 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 29 6 pos163 neg166 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf167 thresholdOK eq163 checked167
private noncomputable def box881 : List (Fin 30) := [2,4,8,12,16,21,26]
private noncomputable def pos168 := box881 :: pos166
private noncomputable def neg168 := box881 :: neg165
private noncomputable def mask168 := fullMask 1 box881 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box881 ||| a) eq166
private noncomputable def box882 : List (Fin 30) := [6,7,16,17,18,24,25]
private noncomputable def leaf169 : SignCertificate.Tree 30 := .leaf [(150,box866),(210,box881),(60,box226),(30,box882)] [] 105
private theorem checked169 : leaf169.checkCount tally 6 475020 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 29 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box883 : List (Fin 30) := [3,5,7,11,15,21,25]
private noncomputable def pos170 := box883 :: pos168
private noncomputable def neg170 := box883 :: neg165
private noncomputable def mask170 := fullMask 1 box883 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box883 ||| a) eq168
private noncomputable def box884 : List (Fin 30) := [2,10,15,16,18,22,28]
private noncomputable def box885 : List (Fin 30) := [2,4,9,18,22,26,29]
private noncomputable def box886 : List (Fin 30) := [2,4,12,16,20,26,29]
private noncomputable def box887 : List (Fin 30) := [2,10,13,14,18,22,29]
private noncomputable def leaf171 : SignCertificate.Tree 30 := .leaf [(30,box884),(300,box866),(540,box883),(180,box885),(540,box226),(120,box886),(90,box887)] [] 420
private theorem checked171 : leaf171.checkCount tally 6 475020 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 29 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf171 thresholdOK eq168 checked171
private theorem ok170 : SignCertificate.Excludes 29 6 pos168 neg165 := SignCertificate.splitExcludes box883 (by decide) region20 ok171
private theorem ok168 : SignCertificate.Excludes 29 6 pos166 neg165 := SignCertificate.splitExcludes box881 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 29 6 pos163 neg165 := SignCertificate.splitExcludes box867 (by decide) ok168 ok167
private theorem ok165 : SignCertificate.Excludes 29 6 pos163 neg50 := SignCertificate.splitExcludes box866 (by decide) region23 ok166
private theorem ok163 : SignCertificate.Excludes 29 6 pos161 neg50 := SignCertificate.splitExcludes box857 (by decide) ok165 ok164
private theorem ok161 : SignCertificate.Excludes 29 6 pos159 neg50 := SignCertificate.splitExcludes box853 (by decide) ok163 ok162
private theorem ok159 : SignCertificate.Excludes 29 6 pos57 neg50 := SignCertificate.splitExcludes box844 (by decide) ok161 ok160
private theorem ok57 : SignCertificate.Excludes 29 6 pos55 neg50 := SignCertificate.splitExcludes box254 (by decide) ok159 ok58
private theorem ok55 : SignCertificate.Excludes 29 6 pos53 neg50 := SignCertificate.splitExcludes box248 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 29 6 pos51 neg50 := SignCertificate.splitExcludes box237 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 29 6 pos48 neg50 := SignCertificate.splitExcludes box227 (by decide) ok53 ok52
private theorem ok50 : SignCertificate.Excludes 29 6 pos48 seedNeg := SignCertificate.splitExcludes box226 (by decide) region32 ok51
private theorem ok48 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box223 (by decide) ok50 ok49
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box5 (by decide) ok48 ok1

theorem region33 : SignCertificate.Excludes 29 6 [[0,4,11,16,20,24,26],[0,6,9,12,17,20,24],[1,4,7,10,14,17,20],[0,3,8,13,19,22,25],[0,4,7,12,16,21,27]] [] := ok0

end MMSConjecture.N30K7
