import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N31K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 31) := [1,3,7,9,15,20,30]
private noncomputable def box1 : List (Fin 31) := [1,6,8,15,19,22,26]
private noncomputable def box2 : List (Fin 31) := [1,3,8,11,19,24,27]
private noncomputable def box3 : List (Fin 31) := [1,6,10,15,18,21,23]
private noncomputable def box4 : List (Fin 31) := [3,4,8,10,19,21,26]
private noncomputable def box5 : List (Fin 31) := [0,3,6,10,15,23,29]
private noncomputable def box6 : List (Fin 31) := [0,4,7,15,18,23,26]
private noncomputable def box7 : List (Fin 31) := [1,4,7,11,14,18,21]
private noncomputable def box8 : List (Fin 31) := [0,6,8,12,16,20,27]
private noncomputable def seedPos : List (List (Fin 31)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8]
private noncomputable def box9 : List (Fin 31) := [0,5,12,14,17,25,28]
private noncomputable def seedNeg : List (List (Fin 31)) := [box9]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 31 1 1 zeroMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [3,4,8,10,19,21,26] [1,6,10,15,18,21,23] [1,3,8,11,19,24,27] [1,6,8,15,19,22,26] [1,3,7,9,15,20,30]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 30 6 ≤ 593775 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1314788 5
private noncomputable def box10 : List (Fin 31) := [0,3,9,12,22,26,29]
private noncomputable def pos0 := box10 :: seedPos
private noncomputable def neg0 := box10 :: seedNeg
private noncomputable def mask0 := fullMask 1 box10 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box10 ||| a) seedEq
private noncomputable def box11 : List (Fin 31) := [4,7,10,15,18,20,24]
private noncomputable def pos1 := box11 :: seedPos
private noncomputable def neg1 := box11 :: neg0
private noncomputable def mask1 := fullMask 1 box11 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 31) := [2,10,11,18,21,25,28]
private noncomputable def box13 : List (Fin 31) := [2,8,11,17,21,27,28]
private noncomputable def box14 : List (Fin 31) := [2,6,13,18,21,23,30]
private noncomputable def box15 : List (Fin 31) := [2,7,12,16,21,23,30]
private noncomputable def box16 : List (Fin 31) := [2,7,8,19,23,26,30]
private noncomputable def leaf2 : SignCertificate.Tree 31 := .leaf [(899,box10),(930,box11),(31,box12),(62,box13),(558,box9),(217,box14),(62,box15),(124,box16)] [] 651
private theorem checked2 : leaf2.checkCount tally 6 593775 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 30 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box17 : List (Fin 31) := [1,4,10,13,17,23,27]
private noncomputable def pos3 := box17 :: pos1
private noncomputable def neg3 := box17 :: neg0
private noncomputable def mask3 := fullMask 1 box17 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box17 ||| a) eq1
private noncomputable def box18 : List (Fin 31) := [5,7,9,18,21,22,30]
private noncomputable def box19 : List (Fin 31) := [7,8,13,16,20,25,26]
private noncomputable def box20 : List (Fin 31) := [3,8,12,17,20,21,30]
private noncomputable def box21 : List (Fin 31) := [3,7,9,18,21,24,29]
private noncomputable def box22 : List (Fin 31) := [4,7,8,15,20,25,30]
private noncomputable def box23 : List (Fin 31) := [2,7,15,16,21,22,30]
private noncomputable def box24 : List (Fin 31) := [4,8,11,16,20,21,30]
private noncomputable def box25 : List (Fin 31) := [6,9,15,18,21,22,26]
private noncomputable def leaf4 : SignCertificate.Tree 31 := .leaf [(124,box10),(93,box9),(403,box17),(31,box18),(62,box19),(62,box20),(31,box21),(62,box22),(31,box23),(31,box24),(31,box25)] [] 217
private theorem checked4 : leaf4.checkCount tally 6 593775 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 30 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box26 : List (Fin 31) := [1,2,6,10,18,24,30]
private noncomputable def pos5 := box26 :: pos3
private noncomputable def neg5 := box26 :: neg0
private noncomputable def mask5 := fullMask 1 box26 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box26 ||| a) eq3
private noncomputable def box27 : List (Fin 31) := [6,11,14,15,21,23,26]
private noncomputable def box28 : List (Fin 31) := [5,11,14,15,21,22,27]
private noncomputable def box29 : List (Fin 31) := [7,10,15,16,20,21,27]
private noncomputable def box30 : List (Fin 31) := [6,8,11,17,21,23,27]
private noncomputable def box31 : List (Fin 31) := [4,8,13,18,20,23,27]
private noncomputable def box32 : List (Fin 31) := [4,8,16,19,21,22,27]
private noncomputable def box33 : List (Fin 31) := [6,9,14,16,20,23,26]
private noncomputable def box34 : List (Fin 31) := [5,9,11,17,19,21,29]
private noncomputable def box35 : List (Fin 31) := [7,9,13,15,20,21,28]
private noncomputable def box36 : List (Fin 31) := [4,8,11,16,20,22,29]
private noncomputable def box37 : List (Fin 31) := [4,8,11,15,19,23,29]
private noncomputable def box38 : List (Fin 31) := [4,7,11,18,21,25,27]
private noncomputable def box39 : List (Fin 31) := [7,8,14,18,19,22,27]
private noncomputable def box40 : List (Fin 31) := [6,9,13,16,21,23,26]
private noncomputable def leaf6 : SignCertificate.Tree 31 := .leaf [(465,box10),(806,box9),(868,box26),(62,box27),(31,box28),(248,box29),(31,box30),(248,box31),(155,box32),(155,box33),(31,box34),(62,box35),(155,box36),(217,box37),(93,box38),(62,box39),(155,box40)] [] 868
private theorem checked6 : leaf6.checkCount tally 6 593775 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 30 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box41 : List (Fin 31) := [1,7,13,15,16,19,25]
private noncomputable def pos7 := box41 :: pos5
private noncomputable def neg7 := box41 :: neg0
private noncomputable def mask7 := fullMask 1 box41 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box41 ||| a) eq5
private noncomputable def box42 : List (Fin 31) := [2,5,8,15,23,28,30]
private noncomputable def box43 : List (Fin 31) := [2,5,8,17,22,27,30]
private noncomputable def box44 : List (Fin 31) := [3,5,8,18,23,27,29]
private noncomputable def box45 : List (Fin 31) := [2,5,10,18,23,24,30]
private noncomputable def box46 : List (Fin 31) := [3,7,8,22,24,27,28]
private noncomputable def box47 : List (Fin 31) := [5,8,11,14,19,24,28]
private noncomputable def box48 : List (Fin 31) := [5,6,11,18,22,23,28]
private noncomputable def box49 : List (Fin 31) := [4,6,11,17,21,24,28]
private noncomputable def box50 : List (Fin 31) := [5,8,10,17,20,23,28]
private noncomputable def box51 : List (Fin 31) := [5,7,10,11,20,27,30]
private noncomputable def box52 : List (Fin 31) := [5,6,10,14,21,23,30]
private noncomputable def leaf8 : SignCertificate.Tree 31 := .leaf [(124,box42),(93,box43),(124,box44),(3224,box10),(3844,box41),(527,box45),(31,box46),(124,box47),(62,box48),(1922,box49),(341,box50),(496,box51),(620,box52)] [] 2604
private theorem checked8 : leaf8.checkCount tally 6 593775 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 30 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box53 : List (Fin 31) := [2,8,11,16,19,20,24]
private noncomputable def pos9 := box53 :: pos7
private noncomputable def neg9 := box53 :: neg0
private noncomputable def mask9 := fullMask 1 box53 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box53 ||| a) eq7
private noncomputable def box54 : List (Fin 31) := [4,5,7,17,21,27,30]
private noncomputable def box55 : List (Fin 31) := [3,7,10,15,20,23,30]
private noncomputable def box56 : List (Fin 31) := [5,7,14,17,20,23,27]
private noncomputable def box57 : List (Fin 31) := [6,7,10,18,23,24,27]
private noncomputable def box58 : List (Fin 31) := [4,6,10,14,17,27,30]
private noncomputable def box59 : List (Fin 31) := [3,6,9,18,21,23,30]
private noncomputable def leaf10 : SignCertificate.Tree 31 := .leaf [(31,box54),(217,box9),(217,box53),(217,box10),(93,box55),(62,box56),(31,box57),(62,box58),(31,box59)] [] 217
private theorem checked10 : leaf10.checkCount tally 6 593775 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 30 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box60 : List (Fin 31) := [4,6,10,15,20,21,24]
private noncomputable def pos11 := box60 :: pos9
private noncomputable def neg11 := box60 :: neg0
private noncomputable def mask11 := fullMask 1 box60 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box60 ||| a) eq9
private noncomputable def box61 : List (Fin 31) := [2,7,11,18,19,23,30]
private noncomputable def box62 : List (Fin 31) := [6,8,13,16,19,23,27]
private noncomputable def box63 : List (Fin 31) := [5,7,11,18,19,26,27]
private noncomputable def box64 : List (Fin 31) := [2,7,8,16,20,26,30]
private noncomputable def box65 : List (Fin 31) := [2,8,9,15,18,27,30]
private noncomputable def leaf12 : SignCertificate.Tree 31 := .leaf [(217,box10),(217,box60),(217,box9),(124,box61),(62,box62),(31,box63),(31,box64),(62,box65)] [] 217
private theorem checked12 : leaf12.checkCount tally 6 593775 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 30 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box66 : List (Fin 31) := [1,3,10,13,16,19,29]
private noncomputable def pos13 := box66 :: pos11
private noncomputable def neg13 := box66 :: neg0
private noncomputable def mask13 := fullMask 1 box66 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box66 ||| a) eq11
private noncomputable def box67 : List (Fin 31) := [5,7,11,19,22,23,27]
private noncomputable def box68 : List (Fin 31) := [4,7,11,19,21,24,27]
private noncomputable def box69 : List (Fin 31) := [7,8,14,15,21,24,26]
private noncomputable def box70 : List (Fin 31) := [7,8,9,20,22,24,27]
private noncomputable def box71 : List (Fin 31) := [5,8,9,18,21,23,28]
private noncomputable def box72 : List (Fin 31) := [4,7,14,19,23,24,26]
private noncomputable def box73 : List (Fin 31) := [5,9,11,17,22,24,26]
private noncomputable def box74 : List (Fin 31) := [2,6,8,17,21,25,30]
private noncomputable def box75 : List (Fin 31) := [2,6,15,18,23,26,27]
private noncomputable def box76 : List (Fin 31) := [5,8,9,15,22,24,28]
private noncomputable def leaf14 : SignCertificate.Tree 31 := .leaf [(62,box10),(310,box66),(155,box9),(62,box67),(31,box68),(31,box69),(62,box70),(31,box71),(31,box72),(31,box73),(62,box74),(62,box75),(31,box76)] [] 217
private theorem checked14 : leaf14.checkCount tally 6 593775 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 30 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box77 : List (Fin 31) := [1,4,9,13,20,24,26]
private noncomputable def pos15 := box77 :: pos13
private noncomputable def neg15 := box77 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 31 1 1 seedMask [4,7,10,15,18,20,24] [1,4,10,13,17,23,27] [1,2,6,10,18,24,30] [1,7,13,15,16,19,25] [2,8,11,16,19,20,24] [4,6,10,15,20,21,24] [1,3,10,13,16,19,29] [1,4,9,13,20,24,26]
private theorem cached15 : fullMask 1 box77 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box77 ||| a) eq13).trans cached15
private noncomputable def box78 : List (Fin 31) := [2,8,13,17,19,23,29]
private noncomputable def box79 : List (Fin 31) := [6,8,11,14,18,21,30]
private noncomputable def box80 : List (Fin 31) := [3,7,11,18,21,22,29]
private noncomputable def box81 : List (Fin 31) := [3,7,8,16,18,26,30]
private noncomputable def box82 : List (Fin 31) := [3,6,13,16,19,22,30]
private noncomputable def box83 : List (Fin 31) := [3,8,11,14,18,23,30]
private noncomputable def box84 : List (Fin 31) := [5,7,11,16,19,22,29]
private noncomputable def box85 : List (Fin 31) := [2,6,10,18,21,23,30]
private noncomputable def box86 : List (Fin 31) := [6,8,11,16,18,23,28]
private noncomputable def leaf16 : SignCertificate.Tree 31 := .leaf [(62,box78),(310,box77),(155,box9),(31,box79),(31,box80),(31,box81),(62,box82),(31,box83),(62,box84),(62,box10),(62,box85),(62,box86)] [] 217
private theorem checked16 : leaf16.checkCount tally 6 593775 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 30 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box87 : List (Fin 31) := [2,4,7,11,16,21,30]
private noncomputable def pos17 := box87 :: pos15
private noncomputable def neg17 := box87 :: neg0
private noncomputable def mask17 := fullMask 1 box87 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box87 ||| a) eq15
private noncomputable def box88 : List (Fin 31) := [3,9,15,18,19,23,27]
private noncomputable def box89 : List (Fin 31) := [1,6,14,19,23,24,29]
private noncomputable def box90 : List (Fin 31) := [5,8,10,18,20,24,27]
private noncomputable def box91 : List (Fin 31) := [6,9,10,18,20,23,27]
private noncomputable def box92 : List (Fin 31) := [8,14,15,20,22,23,24]
private noncomputable def box93 : List (Fin 31) := [6,8,12,17,20,24,26]
private noncomputable def box94 : List (Fin 31) := [6,11,13,18,19,22,26]
private noncomputable def leaf18 : SignCertificate.Tree 31 := .leaf [(155,box10),(217,box87),(217,box9),(62,box88),(62,box89),(93,box90),(62,box91),(31,box92),(31,box93),(31,box94)] [] 217
private theorem checked18 : leaf18.checkCount tally 6 593775 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 30 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box95 : List (Fin 31) := [1,6,10,16,19,23,26]
private noncomputable def pos19 := box95 :: pos17
private noncomputable def neg19 := box95 :: neg0
private noncomputable def mask19 := fullMask 1 box95 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box95 ||| a) eq17
private noncomputable def box96 : List (Fin 31) := [4,8,11,15,20,21,30]
private noncomputable def box97 : List (Fin 31) := [4,8,11,14,18,22,30]
private noncomputable def box98 : List (Fin 31) := [3,9,11,15,18,22,30]
private noncomputable def box99 : List (Fin 31) := [4,7,9,15,20,24,29]
private noncomputable def box100 : List (Fin 31) := [3,7,8,16,20,24,30]
private noncomputable def box101 : List (Fin 31) := [3,7,8,15,21,24,30]
private noncomputable def box102 : List (Fin 31) := [4,9,12,13,21,22,29]
private noncomputable def box103 : List (Fin 31) := [4,8,11,16,18,22,29]
private noncomputable def leaf20 : SignCertificate.Tree 31 := .leaf [(434,box9),(620,box95),(248,box10),(186,box96),(62,box97),(31,box98),(93,box99),(93,box100),(62,box101),(62,box102),(31,box103)] [] 434
private theorem checked20 : leaf20.checkCount tally 6 593775 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 30 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box104 : List (Fin 31) := [2,4,7,10,15,24,29]
private noncomputable def pos21 := box104 :: pos19
private noncomputable def neg21 := box104 :: neg0
private noncomputable def mask21 := fullMask 1 box104 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box104 ||| a) eq19
private noncomputable def box105 : List (Fin 31) := [1,6,9,16,21,27,30]
private noncomputable def box106 : List (Fin 31) := [6,10,15,18,19,21,26]
private noncomputable def box107 : List (Fin 31) := [6,9,16,18,20,21,26]
private noncomputable def box108 : List (Fin 31) := [6,10,11,16,19,22,27]
private noncomputable def box109 : List (Fin 31) := [5,7,11,19,20,23,27]
private noncomputable def box110 : List (Fin 31) := [3,8,13,18,20,23,27]
private noncomputable def box111 : List (Fin 31) := [3,11,14,18,20,23,26]
private noncomputable def box112 : List (Fin 31) := [1,8,16,18,21,22,30]
private noncomputable def box113 : List (Fin 31) := [1,8,13,16,21,23,30]
private noncomputable def leaf22 : SignCertificate.Tree 31 := .leaf [(31,box105),(589,box10),(1085,box104),(310,box106),(124,box107),(1085,box9),(93,box108),(527,box109),(434,box110),(62,box111),(403,box112),(62,box113)] [] 1085
private theorem checked22 : leaf22.checkCount tally 6 593775 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 30 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box114 : List (Fin 31) := [6,8,11,15,16,19,23]
private noncomputable def pos23 := box114 :: pos21
private noncomputable def neg23 := box114 :: neg0
private noncomputable def mask23 := fullMask 1 box114 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box114 ||| a) eq21
private noncomputable def box115 : List (Fin 31) := [2,5,7,18,21,27,30]
private noncomputable def box116 : List (Fin 31) := [2,4,10,17,22,25,30]
private noncomputable def box117 : List (Fin 31) := [3,4,10,17,23,24,30]
private noncomputable def box118 : List (Fin 31) := [2,7,14,19,21,24,27]
private noncomputable def box119 : List (Fin 31) := [4,7,9,18,20,24,28]
private noncomputable def box120 : List (Fin 31) := [1,4,10,20,21,27,30]
private noncomputable def leaf24 : SignCertificate.Tree 31 := .leaf [(217,box10),(248,box114),(186,box9),(62,box115),(31,box116),(31,box117),(62,box118),(31,box119),(93,box120)] [] 217
private theorem checked24 : leaf24.checkCount tally 6 593775 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 30 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box121 : List (Fin 31) := [2,7,8,11,15,21,30]
private noncomputable def pos25 := box121 :: pos23
private noncomputable def neg25 := box121 :: neg0
private noncomputable def mask25 := fullMask 1 box121 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box121 ||| a) eq23
private noncomputable def box122 : List (Fin 31) := [9,10,16,19,20,23,24]
private noncomputable def box123 : List (Fin 31) := [6,10,16,20,22,23,24]
private noncomputable def box124 : List (Fin 31) := [4,6,15,17,19,24,27]
private noncomputable def box125 : List (Fin 31) := [4,9,10,16,20,24,27]
private noncomputable def box126 : List (Fin 31) := [4,6,14,18,20,23,27]
private noncomputable def leaf26 : SignCertificate.Tree 31 := .leaf [(217,box10),(217,box121),(62,box122),(31,box123),(217,box9),(93,box124),(31,box125),(93,box126)] [] 217
private theorem checked26 : leaf26.checkCount tally 6 593775 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 30 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box127 : List (Fin 31) := [1,3,8,15,19,22,30]
private noncomputable def pos27 := box127 :: pos25
private noncomputable def neg27 := box127 :: neg0
private noncomputable def mask27 := fullMask 1 box127 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box127 ||| a) eq25
private noncomputable def box128 : List (Fin 31) := [2,6,10,13,24,25,29]
private noncomputable def box129 : List (Fin 31) := [2,6,9,17,20,25,29]
private noncomputable def box130 : List (Fin 31) := [4,7,13,15,20,23,27]
private noncomputable def box131 : List (Fin 31) := [2,9,11,18,21,24,27]
private noncomputable def box132 : List (Fin 31) := [6,7,11,13,20,23,28]
private noncomputable def box133 : List (Fin 31) := [5,6,13,17,21,24,26]
private noncomputable def box134 : List (Fin 31) := [6,10,13,16,20,21,26]
private noncomputable def box135 : List (Fin 31) := [2,7,10,13,20,26,29]
private noncomputable def box136 : List (Fin 31) := [4,7,11,14,18,23,29]
private noncomputable def box137 : List (Fin 31) := [5,9,11,16,18,23,27]
private noncomputable def box138 : List (Fin 31) := [4,7,11,16,21,23,27]
private noncomputable def box139 : List (Fin 31) := [4,7,10,14,18,24,29]
private noncomputable def box140 : List (Fin 31) := [4,7,10,18,20,24,27]
private noncomputable def box141 : List (Fin 31) := [5,7,11,13,17,24,29]
private noncomputable def box142 : List (Fin 31) := [2,6,11,16,23,24,28]
private noncomputable def box143 : List (Fin 31) := [5,6,9,16,18,24,29]
private noncomputable def leaf28 : SignCertificate.Tree 31 := .leaf [(62,box128),(155,box129),(434,box10),(31,box130),(1085,box9),(1302,box127),(403,box131),(62,box132),(93,box133),(465,box134),(310,box135),(31,box136),(248,box137),(341,box138),(186,box139),(279,box140),(62,box141),(155,box142),(62,box143)] [] 1302
private theorem checked28 : leaf28.checkCount tally 6 593775 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 30 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box144 : List (Fin 31) := [4,7,8,15,18,21,27]
private noncomputable def pos29 := box144 :: pos27
private noncomputable def neg29 := box144 :: neg0
private noncomputable def mask29 := fullMask 1 box144 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box144 ||| a) eq27
private noncomputable def box145 : List (Fin 31) := [6,10,11,16,22,23,25]
private noncomputable def box146 : List (Fin 31) := [2,5,10,18,21,23,30]
private noncomputable def box147 : List (Fin 31) := [2,7,10,17,19,23,30]
private noncomputable def box148 : List (Fin 31) := [2,7,10,18,20,23,29]
private noncomputable def box149 : List (Fin 31) := [6,10,15,18,20,22,24]
private noncomputable def box150 : List (Fin 31) := [2,6,11,16,22,24,28]
private noncomputable def box151 : List (Fin 31) := [2,6,11,14,20,24,30]
private noncomputable def box152 : List (Fin 31) := [1,9,11,16,19,24,30]
private noncomputable def box153 : List (Fin 31) := [1,10,12,16,19,23,30]
private noncomputable def box154 : List (Fin 31) := [1,10,13,18,20,23,28]
private noncomputable def box155 : List (Fin 31) := [3,6,11,15,19,23,29]
private noncomputable def box156 : List (Fin 31) := [3,6,10,13,19,24,30]
private noncomputable def box157 : List (Fin 31) := [2,10,13,17,22,23,26]
private noncomputable def box158 : List (Fin 31) := [5,9,11,15,20,23,26]
private noncomputable def box159 : List (Fin 31) := [6,9,13,16,19,23,25]
private noncomputable def box160 : List (Fin 31) := [2,9,11,18,22,23,27]
private noncomputable def box161 : List (Fin 31) := [3,9,10,19,20,23,27]
private noncomputable def box162 : List (Fin 31) := [4,10,13,18,19,23,25]
private noncomputable def leaf30 : SignCertificate.Tree 31 := .leaf [(93,box145),(1767,box10),(1705,box9),(124,box146),(341,box147),(62,box148),(1829,box144),(403,box149),(93,box150),(1178,box151),(248,box152),(31,box153),(155,box154),(124,box155),(31,box156),(62,box157),(124,box158),(31,box159),(93,box160),(31,box161),(124,box162)] [] 1953
private theorem checked30 : leaf30.checkCount tally 6 593775 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 30 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box163 : List (Fin 31) := [2,6,9,15,19,24,27]
private noncomputable def pos31 := box163 :: pos29
private noncomputable def neg31 := box163 :: neg0
private noncomputable def mask31 : Nat := unionDigits% 31 1 1 mask15 [2,4,7,11,16,21,30] [1,6,10,16,19,23,26] [2,4,7,10,15,24,29] [6,8,11,15,16,19,23] [2,7,8,11,15,21,30] [1,3,8,15,19,22,30] [4,7,8,15,18,21,27] [2,6,9,15,19,24,27]
private theorem cached31 : fullMask 1 box163 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box163 ||| a) eq29).trans cached31
private noncomputable def box164 : List (Fin 31) := [3,6,8,13,20,26,29]
private noncomputable def box165 : List (Fin 31) := [4,8,11,15,20,23,27]
private noncomputable def box166 : List (Fin 31) := [4,7,8,16,21,23,29]
private noncomputable def box167 : List (Fin 31) := [3,7,11,13,19,22,30]
private noncomputable def box168 : List (Fin 31) := [6,8,11,16,18,21,28]
private noncomputable def box169 : List (Fin 31) := [1,4,11,16,21,25,30]
private noncomputable def box170 : List (Fin 31) := [4,7,11,17,20,24,26]
private noncomputable def box171 : List (Fin 31) := [5,8,11,16,20,23,26]
private noncomputable def box172 : List (Fin 31) := [2,8,10,18,20,23,28]
private noncomputable def box173 : List (Fin 31) := [4,5,11,17,20,23,28]
private noncomputable def box174 : List (Fin 31) := [1,8,10,16,21,23,30]
private noncomputable def box175 : List (Fin 31) := [4,5,8,18,20,23,30]
private noncomputable def box176 : List (Fin 31) := [3,7,11,17,18,22,29]
private noncomputable def box177 : List (Fin 31) := [3,7,13,18,20,23,26]
private noncomputable def box178 : List (Fin 31) := [4,6,11,15,20,21,30]
private noncomputable def box179 : List (Fin 31) := [4,8,12,18,20,22,26]
private noncomputable def box180 : List (Fin 31) := [4,7,11,13,18,23,29]
private noncomputable def box181 : List (Fin 31) := [4,8,11,14,17,22,29]
private noncomputable def box182 : List (Fin 31) := [6,8,11,13,19,21,29]
private noncomputable def leaf32 : SignCertificate.Tree 31 := .leaf [(124,box164),(2170,box9),(1240,box10),(93,box165),(2294,box163),(124,box166),(93,box167),(31,box168),(217,box169),(93,box170),(31,box171),(93,box172),(93,box173),(1147,box174),(93,box175),(434,box176),(496,box177),(837,box178),(403,box179),(217,box180),(217,box181),(31,box182)] [] 2387
private theorem checked32 : leaf32.checkCount tally 6 593775 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 30 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box183 : List (Fin 31) := [2,7,15,18,20,23,24]
private noncomputable def pos33 := box183 :: pos31
private noncomputable def neg33 := box183 :: neg0
private noncomputable def mask33 := fullMask 1 box183 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box183 ||| a) eq31
private noncomputable def box184 : List (Fin 31) := [6,10,11,16,19,21,26]
private noncomputable def box185 : List (Fin 31) := [4,7,11,17,19,21,28]
private noncomputable def box186 : List (Fin 31) := [3,6,11,15,19,21,30]
private noncomputable def box187 : List (Fin 31) := [1,4,9,16,21,26,29]
private noncomputable def box188 : List (Fin 31) := [5,8,11,16,18,22,27]
private noncomputable def box189 : List (Fin 31) := [4,7,10,16,20,24,27]
private noncomputable def box190 : List (Fin 31) := [1,6,8,15,20,27,29]
private noncomputable def box191 : List (Fin 31) := [2,8,10,13,19,23,30]
private noncomputable def box192 : List (Fin 31) := [1,6,10,16,21,23,30]
private noncomputable def box193 : List (Fin 31) := [4,8,11,14,19,24,27]
private noncomputable def box194 : List (Fin 31) := [2,4,9,13,18,27,30]
private noncomputable def box195 : List (Fin 31) := [4,6,8,10,21,25,30]
private noncomputable def leaf34 : SignCertificate.Tree 31 := .leaf [(186,box9),(124,box183),(155,box10),(31,box184),(31,box185),(62,box186),(31,box187),(62,box188),(62,box189),(31,box190),(62,box191),(31,box192),(31,box193),(31,box194),(31,box195)] [] 217
private theorem checked34 : leaf34.checkCount tally 6 593775 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 30 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box196 : List (Fin 31) := [1,7,16,19,23,24,25]
private noncomputable def box197 : List (Fin 31) := [1,7,14,17,20,25,26]
private noncomputable def box198 : List (Fin 31) := [1,7,13,17,21,24,26]
private noncomputable def box199 : List (Fin 31) := [1,7,13,15,22,23,27]
private noncomputable def box200 : List (Fin 31) := [1,7,13,14,15,24,30]
private noncomputable def box201 : List (Fin 31) := [2,3,6,17,22,26,28]
private noncomputable def box202 : List (Fin 31) := [2,8,14,17,21,23,25]
private noncomputable def box203 : List (Fin 31) := [5,6,9,12,19,20,30]
private noncomputable def box204 : List (Fin 31) := [6,9,11,12,19,20,27]
private noncomputable def box205 : List (Fin 31) := [8,10,12,18,20,21,22]
private noncomputable def box206 : List (Fin 31) := [0,5,12,16,22,24,28]
private noncomputable def box207 : List (Fin 31) := [0,5,12,20,22,23,28]
private noncomputable def box208 : List (Fin 31) := [0,5,13,17,21,26,27]
private noncomputable def box209 : List (Fin 31) := [0,5,14,15,23,24,28]
private noncomputable def box210 : List (Fin 31) := [2,4,8,10,19,26,30]
private noncomputable def box211 : List (Fin 31) := [3,4,6,10,20,26,30]
private noncomputable def box212 : List (Fin 31) := [3,8,10,14,16,25,27]
private noncomputable def box213 : List (Fin 31) := [3,4,8,10,19,27,29]
private noncomputable def box214 : List (Fin 31) := [6,9,11,15,18,23,24]
private noncomputable def box215 : List (Fin 31) := [4,6,11,16,18,19,29]
private noncomputable def box216 : List (Fin 31) := [2,6,11,16,18,21,29]
private noncomputable def leaf35 : SignCertificate.Tree 31 := .leaf [(558,box196),(372,box197),(31,box198),(2046,box199),(465,box200),(279,box201),(527,box202),(496,box203),(310,box204),(124,box205),(1984,box9),(217,box206),(806,box207),(279,box208),(186,box209),(1147,box210),(1364,box211),(31,box212),(806,box213),(682,box214),(155,box215),(2511,box216)] [] 3472
private theorem checked35 : leaf35.checkCount tally 6 593775 mask33 pos33 neg0 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 30 6 pos33 neg0 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf35 thresholdOK eq33 checked35
private theorem ok33 : SignCertificate.Excludes 30 6 pos31 neg0 := SignCertificate.splitExcludes box183 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 30 6 pos29 neg0 := SignCertificate.splitExcludes box163 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 30 6 pos27 neg0 := SignCertificate.splitExcludes box144 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 30 6 pos25 neg0 := SignCertificate.splitExcludes box127 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 30 6 pos23 neg0 := SignCertificate.splitExcludes box121 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 30 6 pos21 neg0 := SignCertificate.splitExcludes box114 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 30 6 pos19 neg0 := SignCertificate.splitExcludes box104 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 30 6 pos17 neg0 := SignCertificate.splitExcludes box95 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 30 6 pos15 neg0 := SignCertificate.splitExcludes box87 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 30 6 pos13 neg0 := SignCertificate.splitExcludes box77 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 30 6 pos11 neg0 := SignCertificate.splitExcludes box66 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 30 6 pos9 neg0 := SignCertificate.splitExcludes box60 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 30 6 pos7 neg0 := SignCertificate.splitExcludes box53 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 30 6 pos5 neg0 := SignCertificate.splitExcludes box41 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 30 6 pos3 neg0 := SignCertificate.splitExcludes box26 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 30 6 pos1 neg0 := SignCertificate.splitExcludes box17 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 30 6 seedPos neg0 := SignCertificate.splitExcludes box11 (by decide) ok3 ok2
private noncomputable def box217 : List (Fin 31) := [1,4,7,16,20,22,27]
private noncomputable def pos36 := box217 :: pos0
private noncomputable def neg36 := box217 :: seedNeg
private noncomputable def mask36 := fullMask 1 box217 ||| mask0
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box217 ||| a) eq0
private noncomputable def box218 : List (Fin 31) := [3,8,11,13,19,24,30]
private noncomputable def box219 : List (Fin 31) := [2,8,10,15,19,26,30]
private noncomputable def box220 : List (Fin 31) := [8,10,11,15,21,24,26]
private noncomputable def box221 : List (Fin 31) := [8,10,13,15,19,23,26]
private noncomputable def box222 : List (Fin 31) := [3,8,10,13,21,26,29]
private noncomputable def box223 : List (Fin 31) := [3,7,10,15,19,24,30]
private noncomputable def box224 : List (Fin 31) := [3,6,11,15,18,25,30]
private noncomputable def leaf37 : SignCertificate.Tree 31 := .leaf [(248,box9),(372,box217),(124,box218),(31,box219),(62,box220),(31,box221),(31,box222),(31,box223),(31,box224)] [] 217
private theorem checked37 : leaf37.checkCount tally 6 593775 mask0 pos0 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 30 6 pos0 neg36 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf37 thresholdOK eq0 checked37
private noncomputable def box225 : List (Fin 31) := [3,7,9,10,16,21,24]
private noncomputable def pos38 := box225 :: pos36
private noncomputable def neg38 := box225 :: seedNeg
private noncomputable def mask38 := fullMask 1 box225 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box225 ||| a) eq36
private noncomputable def box226 : List (Fin 31) := [2,6,8,20,22,27,30]
private noncomputable def box227 : List (Fin 31) := [1,8,18,21,22,23,30]
private noncomputable def box228 : List (Fin 31) := [2,4,12,17,22,27,30]
private noncomputable def box229 : List (Fin 31) := [2,4,15,19,22,25,30]
private noncomputable def box230 : List (Fin 31) := [2,7,15,18,20,23,29]
private noncomputable def box231 : List (Fin 31) := [2,8,11,18,19,23,30]
private noncomputable def leaf39 : SignCertificate.Tree 31 := .leaf [(31,box226),(403,box9),(31,box227),(310,box225),(31,box228),(93,box229),(31,box230),(31,box231)] [] 217
private theorem checked39 : leaf39.checkCount tally 6 593775 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 30 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box232 : List (Fin 31) := [3,6,9,13,16,20,23]
private noncomputable def pos40 := box232 :: pos38
private noncomputable def neg40 := box232 :: seedNeg
private noncomputable def mask40 := fullMask 1 box232 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box232 ||| a) eq38
private noncomputable def box233 : List (Fin 31) := [1,7,11,18,24,27,29]
private noncomputable def box234 : List (Fin 31) := [1,7,11,22,24,26,29]
private noncomputable def box235 : List (Fin 31) := [2,4,10,21,24,26,30]
private noncomputable def box236 : List (Fin 31) := [2,4,11,17,22,27,30]
private noncomputable def box237 : List (Fin 31) := [2,8,10,16,20,26,29]
private noncomputable def box238 : List (Fin 31) := [2,7,8,17,22,27,30]
private noncomputable def box239 : List (Fin 31) := [1,7,11,16,21,27,30]
private noncomputable def box240 : List (Fin 31) := [1,8,10,16,22,27,30]
private noncomputable def leaf41 : SignCertificate.Tree 31 := .leaf [(310,box232),(31,box233),(62,box234),(279,box9),(31,box235),(93,box236),(62,box237),(31,box238),(31,box239),(31,box240)] [] 217
private theorem checked41 : leaf41.checkCount tally 6 593775 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 30 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box241 : List (Fin 31) := [2,4,9,15,19,22,24]
private noncomputable def pos42 := box241 :: pos40
private noncomputable def neg42 := box241 :: seedNeg
private noncomputable def mask42 := fullMask 1 box241 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box241 ||| a) eq40
private noncomputable def box242 : List (Fin 31) := [1,7,11,19,21,25,30]
private noncomputable def box243 : List (Fin 31) := [3,8,10,13,18,26,30]
private noncomputable def box244 : List (Fin 31) := [6,8,10,11,21,25,30]
private noncomputable def box245 : List (Fin 31) := [3,7,8,13,22,29,30]
private noncomputable def box246 : List (Fin 31) := [5,7,11,13,21,23,29]
private noncomputable def leaf43 : SignCertificate.Tree 31 := .leaf [(372,box241),(93,box242),(341,box9),(31,box243),(62,box244),(31,box245),(31,box246)] [] 217
private theorem checked43 : leaf43.checkCount tally 6 593775 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 30 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box247 : List (Fin 31) := [1,2,7,10,18,24,30]
private noncomputable def pos44 := box247 :: pos42
private noncomputable def neg44 := box247 :: seedNeg
private noncomputable def mask44 := fullMask 1 box247 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box247 ||| a) eq42
private noncomputable def box248 : List (Fin 31) := [6,9,12,18,21,22,26]
private noncomputable def box249 : List (Fin 31) := [4,8,13,16,20,23,27]
private noncomputable def box250 : List (Fin 31) := [4,8,11,18,21,23,27]
private noncomputable def box251 : List (Fin 31) := [3,9,11,16,20,22,29]
private noncomputable def box252 : List (Fin 31) := [3,9,13,15,19,22,29]
private noncomputable def box253 : List (Fin 31) := [3,6,11,15,19,26,29]
private noncomputable def box254 : List (Fin 31) := [6,9,14,16,21,22,26]
private noncomputable def box255 : List (Fin 31) := [3,6,9,18,22,25,29]
private noncomputable def leaf45 : SignCertificate.Tree 31 := .leaf [(217,box247),(217,box9),(31,box248),(124,box249),(93,box250),(31,box251),(62,box252),(93,box253),(62,box254),(31,box255)] [] 217
private theorem checked45 : leaf45.checkCount tally 6 593775 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 30 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box256 : List (Fin 31) := [1,4,11,13,18,21,26]
private noncomputable def pos46 := box256 :: pos44
private noncomputable def neg46 := box256 :: seedNeg
private noncomputable def mask46 := fullMask 1 box256 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box256 ||| a) eq44
private noncomputable def box257 : List (Fin 31) := [2,7,10,19,22,24,29]
private noncomputable def box258 : List (Fin 31) := [3,8,9,16,19,24,30]
private noncomputable def box259 : List (Fin 31) := [3,8,10,14,20,23,30]
private noncomputable def box260 : List (Fin 31) := [3,7,9,14,22,27,29]
private noncomputable def box261 : List (Fin 31) := [3,6,9,16,22,26,29]
private noncomputable def box262 : List (Fin 31) := [6,7,9,20,22,26,27]
private noncomputable def box263 : List (Fin 31) := [5,8,9,18,19,23,29]
private noncomputable def box264 : List (Fin 31) := [6,8,10,17,21,23,27]
private noncomputable def box265 : List (Fin 31) := [5,7,8,15,21,24,30]
private noncomputable def box266 : List (Fin 31) := [3,6,8,16,20,27,30]
private noncomputable def box267 : List (Fin 31) := [2,7,9,15,23,25,30]
private noncomputable def box268 : List (Fin 31) := [2,8,10,16,22,23,30]
private noncomputable def box269 : List (Fin 31) := [6,7,10,16,20,23,28]
private noncomputable def leaf47 : SignCertificate.Tree 31 := .leaf [(868,box9),(1116,box256),(434,box257),(403,box258),(155,box259),(62,box260),(155,box261),(62,box262),(62,box263),(62,box264),(31,box265),(93,box266),(124,box267),(62,box268),(155,box269)] [] 868
private theorem checked47 : leaf47.checkCount tally 6 593775 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 30 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box270 : List (Fin 31) := [0,8,11,18,20,22,27]
private noncomputable def pos48 := box270 :: pos46
private noncomputable def neg48 := box270 :: seedNeg
private noncomputable def mask48 : Nat := unionDigits% 31 1 1 seedMask [0,3,9,12,22,26,29] [1,4,7,16,20,22,27] [3,7,9,10,16,21,24] [3,6,9,13,16,20,23] [2,4,9,15,19,22,24] [1,2,7,10,18,24,30] [1,4,11,13,18,21,26] [0,8,11,18,20,22,27]
private theorem cached48 : fullMask 1 box270 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box270 ||| a) eq46).trans cached48
private noncomputable def box271 : List (Fin 31) := [2,4,7,10,19,24,30]
private noncomputable def pos49 := box271 :: pos46
private noncomputable def neg49 := box271 :: neg48
private noncomputable def mask49 : Nat := unionDigits% 31 1 1 seedMask [0,3,9,12,22,26,29] [1,4,7,16,20,22,27] [3,7,9,10,16,21,24] [3,6,9,13,16,20,23] [2,4,9,15,19,22,24] [1,2,7,10,18,24,30] [1,4,11,13,18,21,26] [2,4,7,10,19,24,30]
private theorem cached49 : fullMask 1 box271 ||| mask46 = mask49 := by decide +kernel
private theorem eq49 : fullUnion 1 pos49 = mask49 := (congrArg (fun a => fullMask 1 box271 ||| a) eq46).trans cached49
private noncomputable def box272 : List (Fin 31) := [3,9,13,16,21,23,27]
private noncomputable def box273 : List (Fin 31) := [6,10,11,16,21,23,26]
private noncomputable def box274 : List (Fin 31) := [5,8,13,16,21,23,26]
private noncomputable def box275 : List (Fin 31) := [3,6,12,16,21,23,29]
private noncomputable def box276 : List (Fin 31) := [3,6,9,15,23,26,29]
private noncomputable def box277 : List (Fin 31) := [3,9,11,15,19,23,29]
private noncomputable def box278 : List (Fin 31) := [3,8,9,15,21,25,29]
private noncomputable def box279 : List (Fin 31) := [6,11,13,15,21,22,26]
private noncomputable def box280 : List (Fin 31) := [3,7,13,16,20,22,29]
private noncomputable def leaf50 : SignCertificate.Tree 31 := .leaf [(434,box271),(558,box9),(124,box272),(310,box270),(31,box273),(124,box274),(62,box275),(62,box276),(31,box277),(62,box278),(31,box279),(93,box280)] [] 434
private theorem checked50 : leaf50.checkCount tally 6 593775 mask46 pos46 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 30 6 pos46 neg49 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf50 thresholdOK eq46 checked50
private noncomputable def box281 : List (Fin 31) := [3,7,10,13,15,21,24]
private noncomputable def pos51 := box281 :: pos49
private noncomputable def neg51 := box281 :: neg48
private noncomputable def mask51 := fullMask 1 box281 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box281 ||| a) eq49
private noncomputable def box282 : List (Fin 31) := [3,4,8,20,23,28,30]
private noncomputable def box283 : List (Fin 31) := [2,4,10,19,22,27,30]
private noncomputable def box284 : List (Fin 31) := [2,4,14,18,23,26,29]
private noncomputable def box285 : List (Fin 31) := [1,6,9,18,22,29,30]
private noncomputable def box286 : List (Fin 31) := [2,6,9,15,22,26,30]
private noncomputable def box287 : List (Fin 31) := [4,6,9,16,19,26,29]
private noncomputable def box288 : List (Fin 31) := [2,6,9,17,19,28,30]
private noncomputable def leaf52 : SignCertificate.Tree 31 := .leaf [(217,box9),(217,box281),(31,box282),(31,box283),(62,box284),(31,box285),(93,box286),(186,box270),(62,box287),(31,box288)] [] 217
private theorem checked52 : leaf52.checkCount tally 6 593775 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 30 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box289 : List (Fin 31) := [2,6,9,10,15,23,29]
private noncomputable def pos53 := box289 :: pos51
private noncomputable def neg53 := box289 :: neg48
private noncomputable def mask53 := fullMask 1 box289 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box289 ||| a) eq51
private noncomputable def box290 : List (Fin 31) := [3,4,13,18,21,24,30]
private noncomputable def box291 : List (Fin 31) := [3,7,14,19,22,24,26]
private noncomputable def box292 : List (Fin 31) := [4,7,13,18,20,24,26]
private noncomputable def box293 : List (Fin 31) := [2,4,14,16,21,26,30]
private noncomputable def box294 : List (Fin 31) := [3,7,8,14,20,27,30]
private noncomputable def leaf54 : SignCertificate.Tree 31 := .leaf [(248,box9),(248,box289),(186,box270),(62,box290),(31,box291),(93,box292),(62,box293),(31,box294)] [] 217
private theorem checked54 : leaf54.checkCount tally 6 593775 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 30 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box295 : List (Fin 31) := [1,8,11,13,18,20,23]
private noncomputable def pos55 := box295 :: pos53
private noncomputable def neg55 := box295 :: neg48
private noncomputable def mask55 := fullMask 1 box295 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box295 ||| a) eq53
private noncomputable def box296 : List (Fin 31) := [4,5,7,19,22,26,30]
private noncomputable def box297 : List (Fin 31) := [2,6,7,19,24,27,30]
private noncomputable def box298 : List (Fin 31) := [3,4,10,16,21,27,30]
private noncomputable def box299 : List (Fin 31) := [4,7,10,16,21,25,27]
private noncomputable def box300 : List (Fin 31) := [3,4,10,17,23,27,29]
private noncomputable def box301 : List (Fin 31) := [2,4,10,19,22,26,30]
private noncomputable def box302 : List (Fin 31) := [2,7,9,16,22,26,29]
private noncomputable def box303 : List (Fin 31) := [3,7,9,14,21,24,30]
private noncomputable def box304 : List (Fin 31) := [3,6,9,16,21,26,29]
private noncomputable def box305 : List (Fin 31) := [2,7,10,15,20,27,29]
private noncomputable def box306 : List (Fin 31) := [4,6,10,15,20,24,29]
private noncomputable def leaf56 : SignCertificate.Tree 31 := .leaf [(31,box296),(279,box295),(217,box9),(62,box297),(62,box298),(31,box299),(31,box300),(31,box301),(31,box302),(31,box303),(93,box304),(31,box305),(31,box306)] [] 217
private theorem checked56 : leaf56.checkCount tally 6 593775 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 30 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box307 : List (Fin 31) := [2,3,6,13,16,25,30]
private noncomputable def pos57 := box307 :: pos55
private noncomputable def neg57 := box307 :: neg48
private noncomputable def mask57 := fullMask 1 box307 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box307 ||| a) eq55
private noncomputable def box308 : List (Fin 31) := [2,8,13,17,21,24,27]
private noncomputable def box309 : List (Fin 31) := [5,6,7,18,20,26,30]
private noncomputable def box310 : List (Fin 31) := [1,6,12,18,22,24,30]
private noncomputable def box311 : List (Fin 31) := [4,7,10,16,19,24,28]
private noncomputable def box312 : List (Fin 31) := [4,8,9,15,21,24,28]
private noncomputable def box313 : List (Fin 31) := [7,10,13,17,21,23,24]
private noncomputable def box314 : List (Fin 31) := [5,7,14,15,20,24,26]
private noncomputable def box315 : List (Fin 31) := [5,11,14,18,21,23,24]
private noncomputable def box316 : List (Fin 31) := [4,9,12,17,21,22,26]
private noncomputable def box317 : List (Fin 31) := [3,7,10,16,21,23,29]
private noncomputable def box318 : List (Fin 31) := [5,9,10,18,21,23,26]
private noncomputable def box319 : List (Fin 31) := [4,7,9,15,22,23,29]
private noncomputable def box320 : List (Fin 31) := [4,7,10,15,18,24,29]
private noncomputable def box321 : List (Fin 31) := [4,7,10,14,20,23,29]
private noncomputable def leaf58 : SignCertificate.Tree 31 := .leaf [(124,box308),(62,box309),(62,box310),(93,box311),(6138,box270),(3782,box9),(4867,box307),(992,box312),(806,box313),(186,box314),(62,box315),(186,box316),(124,box317),(899,box318),(651,box319),(2666,box320),(403,box321)] [] 4991
private theorem checked58 : leaf58.checkCount tally 6 593775 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 30 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box322 : List (Fin 31) := [6,7,9,10,13,18,23]
private noncomputable def pos59 := box322 :: pos57
private noncomputable def neg59 := box322 :: neg48
private noncomputable def mask59 := fullMask 1 box322 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box322 ||| a) eq57
private noncomputable def box323 : List (Fin 31) := [2,8,11,15,20,24,29]
private noncomputable def box324 : List (Fin 31) := [2,3,15,19,21,27,30]
private noncomputable def box325 : List (Fin 31) := [2,3,11,20,23,27,30]
private noncomputable def box326 : List (Fin 31) := [3,4,15,18,21,24,29]
private noncomputable def box327 : List (Fin 31) := [1,4,16,20,23,26,29]
private noncomputable def box328 : List (Fin 31) := [3,7,8,15,21,25,30]
private noncomputable def box329 : List (Fin 31) := [3,4,10,16,22,26,30]
private noncomputable def box330 : List (Fin 31) := [2,4,13,16,22,25,30]
private noncomputable def box331 : List (Fin 31) := [2,3,14,21,23,28,29]
private noncomputable def leaf60 : SignCertificate.Tree 31 := .leaf [(31,box323),(217,box322),(217,box9),(124,box270),(62,box324),(31,box325),(31,box326),(93,box327),(31,box328),(31,box329),(62,box330),(31,box331)] [] 217
private theorem checked60 : leaf60.checkCount tally 6 593775 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 30 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box332 : List (Fin 31) := [3,6,8,10,19,21,27]
private noncomputable def pos61 := box332 :: pos59
private noncomputable def neg61 := box332 :: neg48
private noncomputable def mask61 := fullMask 1 box332 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box332 ||| a) eq59
private noncomputable def box333 : List (Fin 31) := [1,7,12,16,21,24,30]
private noncomputable def box334 : List (Fin 31) := [2,4,9,19,23,26,30]
private noncomputable def box335 : List (Fin 31) := [1,9,13,16,20,23,30]
private noncomputable def box336 : List (Fin 31) := [2,11,14,16,22,24,26]
private noncomputable def box337 : List (Fin 31) := [2,4,13,18,22,24,30]
private noncomputable def leaf62 : SignCertificate.Tree 31 := .leaf [(310,box332),(310,box9),(31,box333),(31,box334),(62,box335),(93,box336),(31,box270),(93,box337)] [] 217
private theorem checked62 : leaf62.checkCount tally 6 593775 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 30 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box338 : List (Fin 31) := [1,6,8,11,15,21,30]
private noncomputable def pos63 := box338 :: pos61
private noncomputable def neg63 := box338 :: neg48
private noncomputable def mask63 := fullMask 1 box338 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box338 ||| a) eq61
private noncomputable def box339 : List (Fin 31) := [3,8,13,18,20,23,26]
private noncomputable def box340 : List (Fin 31) := [3,9,10,18,20,24,27]
private noncomputable def box341 : List (Fin 31) := [2,7,15,17,20,24,27]
private noncomputable def box342 : List (Fin 31) := [4,7,13,16,20,22,27]
private noncomputable def box343 : List (Fin 31) := [3,4,10,17,23,26,29]
private noncomputable def box344 : List (Fin 31) := [2,7,9,19,22,24,29]
private noncomputable def box345 : List (Fin 31) := [4,7,12,16,18,24,27]
private noncomputable def box346 : List (Fin 31) := [2,7,10,16,21,24,29]
private noncomputable def box347 : List (Fin 31) := [2,9,15,19,21,23,26]
private noncomputable def leaf64 : SignCertificate.Tree 31 := .leaf [(217,box338),(217,box9),(62,box339),(31,box340),(31,box341),(31,box342),(124,box343),(62,box270),(31,box344),(62,box345),(62,box346),(31,box347)] [] 217
private theorem checked64 : leaf64.checkCount tally 6 593775 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 30 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box348 : List (Fin 31) := [1,2,11,16,20,24,26]
private noncomputable def pos65 := box348 :: pos63
private noncomputable def neg65 := box348 :: neg48
private noncomputable def mask65 : Nat := unionDigits% 31 1 1 mask49 [3,7,10,13,15,21,24] [2,6,9,10,15,23,29] [1,8,11,13,18,20,23] [2,3,6,13,16,25,30] [6,7,9,10,13,18,23] [3,6,8,10,19,21,27] [1,6,8,11,15,21,30] [1,2,11,16,20,24,26]
private theorem cached65 : fullMask 1 box348 ||| mask63 = mask65 := by decide +kernel
private theorem eq65 : fullUnion 1 pos65 = mask65 := (congrArg (fun a => fullMask 1 box348 ||| a) eq63).trans cached65
private noncomputable def box349 : List (Fin 31) := [4,7,10,15,18,22,30]
private noncomputable def box350 : List (Fin 31) := [4,7,9,17,19,23,29]
private noncomputable def box351 : List (Fin 31) := [3,7,9,13,19,27,30]
private noncomputable def box352 : List (Fin 31) := [7,8,10,14,20,23,27]
private noncomputable def box353 : List (Fin 31) := [5,8,9,18,21,23,27]
private noncomputable def box354 : List (Fin 31) := [3,6,10,18,23,25,27]
private noncomputable def box355 : List (Fin 31) := [3,8,10,15,19,22,30]
private noncomputable def box356 : List (Fin 31) := [3,6,8,19,22,27,28]
private noncomputable def box357 : List (Fin 31) := [6,7,8,13,20,27,29]
private noncomputable def box358 : List (Fin 31) := [5,7,10,13,20,23,29]
private noncomputable def box359 : List (Fin 31) := [5,8,10,13,18,23,29]
private noncomputable def box360 : List (Fin 31) := [4,6,8,17,22,23,30]
private noncomputable def box361 : List (Fin 31) := [3,6,9,17,21,23,30]
private noncomputable def box362 : List (Fin 31) := [3,7,13,18,21,22,27]
private noncomputable def box363 : List (Fin 31) := [4,6,9,13,20,27,29]
private noncomputable def box364 : List (Fin 31) := [3,8,12,15,21,23,27]
private noncomputable def box365 : List (Fin 31) := [5,7,13,15,18,23,27]
private noncomputable def box366 : List (Fin 31) := [4,7,9,15,21,23,29]
private noncomputable def leaf66 : SignCertificate.Tree 31 := .leaf [(93,box270),(3689,box348),(744,box349),(1240,box350),(3596,box9),(217,box351),(93,box352),(248,box353),(93,box354),(2139,box355),(93,box356),(279,box357),(465,box358),(155,box359),(155,box360),(434,box361),(279,box362),(1519,box363),(434,box364),(341,box365),(31,box366)] [] 3689
private theorem checked66 : leaf66.checkCount tally 6 593775 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 30 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box367 : List (Fin 31) := [3,4,9,13,19,24,26]
private noncomputable def pos67 := box367 :: pos65
private noncomputable def neg67 := box367 :: neg48
private noncomputable def mask67 := fullMask 1 box367 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box367 ||| a) eq65
private noncomputable def box368 : List (Fin 31) := [2,6,8,16,23,28,29]
private noncomputable def box369 : List (Fin 31) := [1,7,10,16,23,26,29]
private noncomputable def box370 : List (Fin 31) := [2,7,11,16,19,23,30]
private noncomputable def box371 : List (Fin 31) := [6,8,10,15,16,23,29]
private noncomputable def box372 : List (Fin 31) := [6,7,10,15,20,21,29]
private noncomputable def box373 : List (Fin 31) := [5,7,10,15,18,21,30]
private noncomputable def box374 : List (Fin 31) := [2,6,10,16,21,25,29]
private noncomputable def box375 : List (Fin 31) := [2,6,10,17,22,23,30]
private noncomputable def box376 : List (Fin 31) := [2,6,14,16,20,22,30]
private noncomputable def box377 : List (Fin 31) := [2,6,13,15,20,23,30]
private noncomputable def box378 : List (Fin 31) := [1,7,10,14,21,27,30]
private noncomputable def leaf68 : SignCertificate.Tree 31 := .leaf [(31,box368),(31,box369),(217,box9),(217,box367),(62,box370),(155,box270),(31,box371),(31,box372),(31,box373),(31,box374),(31,box375),(31,box376),(31,box377),(31,box378)] [] 217
private theorem checked68 : leaf68.checkCount tally 6 593775 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 30 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box379 : List (Fin 31) := [2,4,9,13,18,23,29]
private noncomputable def pos69 := box379 :: pos67
private noncomputable def neg69 := box379 :: neg48
private noncomputable def mask69 := fullMask 1 box379 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box379 ||| a) eq67
private noncomputable def box380 : List (Fin 31) := [4,7,15,16,21,22,26]
private noncomputable def box381 : List (Fin 31) := [1,7,10,16,20,26,30]
private noncomputable def box382 : List (Fin 31) := [6,7,11,14,16,22,30]
private noncomputable def box383 : List (Fin 31) := [3,7,11,15,19,24,28]
private noncomputable def box384 : List (Fin 31) := [3,7,11,17,20,24,27]
private noncomputable def box385 : List (Fin 31) := [3,7,12,17,22,24,26]
private noncomputable def box386 : List (Fin 31) := [3,6,11,15,24,26,27]
private noncomputable def box387 : List (Fin 31) := [3,6,8,15,21,25,30]
private noncomputable def box388 : List (Fin 31) := [6,8,10,15,21,24,26]
private noncomputable def box389 : List (Fin 31) := [6,7,12,15,19,24,26]
private noncomputable def box390 : List (Fin 31) := [3,6,15,16,20,24,27]
private noncomputable def box391 : List (Fin 31) := [3,6,10,16,21,22,30]
private noncomputable def leaf70 : SignCertificate.Tree 31 := .leaf [(279,box270),(496,box379),(372,box9),(31,box380),(217,box381),(31,box382),(62,box383),(31,box384),(31,box385),(31,box386),(62,box387),(93,box388),(31,box389),(93,box390),(62,box391)] [] 434
private theorem checked70 : leaf70.checkCount tally 6 593775 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 30 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box392 : List (Fin 31) := [4,7,9,15,16,19,24]
private noncomputable def pos71 := box392 :: pos69
private noncomputable def neg71 := box392 :: neg48
private noncomputable def mask71 := fullMask 1 box392 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box392 ||| a) eq69
private noncomputable def box393 : List (Fin 31) := [2,7,10,14,21,24,30]
private noncomputable def box394 : List (Fin 31) := [2,7,10,13,21,25,30]
private noncomputable def box395 : List (Fin 31) := [2,3,13,20,23,26,29]
private noncomputable def box396 : List (Fin 31) := [2,3,9,18,23,29,30]
private noncomputable def box397 : List (Fin 31) := [2,3,10,20,22,27,30]
private noncomputable def box398 : List (Fin 31) := [2,6,10,13,23,28,29]
private noncomputable def box399 : List (Fin 31) := [3,6,11,13,20,26,29]
private noncomputable def box400 : List (Fin 31) := [2,6,10,19,20,23,30]
private noncomputable def box401 : List (Fin 31) := [1,6,10,17,22,26,29]
private noncomputable def box402 : List (Fin 31) := [1,6,10,16,21,26,30]
private noncomputable def box403 : List (Fin 31) := [4,6,8,13,20,26,30]
private noncomputable def box404 : List (Fin 31) := [3,6,8,12,22,28,30]
private noncomputable def box405 : List (Fin 31) := [3,6,12,13,22,23,30]
private noncomputable def leaf72 : SignCertificate.Tree 31 := .leaf [(31,box393),(62,box394),(434,box9),(310,box270),(403,box392),(93,box395),(31,box396),(124,box397),(31,box398),(124,box399),(62,box400),(93,box401),(31,box402),(31,box403),(31,box404),(31,box405)] [] 434
private theorem checked72 : leaf72.checkCount tally 6 593775 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 30 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box406 : List (Fin 31) := [1,4,6,10,19,27,30]
private noncomputable def pos73 := box406 :: pos71
private noncomputable def neg73 := box406 :: neg48
private noncomputable def mask73 := fullMask 1 box406 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box406 ||| a) eq71
private noncomputable def box407 : List (Fin 31) := [3,8,9,18,21,22,29]
private noncomputable def box408 : List (Fin 31) := [3,9,13,16,18,24,26]
private noncomputable def box409 : List (Fin 31) := [2,7,11,16,20,23,29]
private noncomputable def box410 : List (Fin 31) := [7,9,13,16,19,22,24]
private noncomputable def box411 : List (Fin 31) := [2,8,13,15,21,22,28]
private noncomputable def box412 : List (Fin 31) := [7,9,14,15,19,23,24]
private noncomputable def box413 : List (Fin 31) := [3,7,13,15,22,24,26]
private noncomputable def box414 : List (Fin 31) := [3,8,11,18,21,23,26]
private noncomputable def box415 : List (Fin 31) := [2,9,15,17,21,22,26]
private noncomputable def box416 : List (Fin 31) := [2,8,10,15,20,24,29]
private noncomputable def leaf74 : SignCertificate.Tree 31 := .leaf [(217,box406),(31,box407),(217,box9),(62,box408),(93,box409),(62,box410),(62,box411),(31,box412),(31,box413),(93,box414),(31,box415),(31,box416)] [] 217
private theorem checked74 : leaf74.checkCount tally 6 593775 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 30 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box417 : List (Fin 31) := [1,4,7,16,21,23,30]
private noncomputable def pos75 := box417 :: pos73
private noncomputable def neg75 := box417 :: neg48
private noncomputable def mask75 := fullMask 1 box417 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box417 ||| a) eq73
private noncomputable def box418 : List (Fin 31) := [2,6,10,19,22,25,27]
private noncomputable def box419 : List (Fin 31) := [2,6,10,16,20,27,28]
private noncomputable def box420 : List (Fin 31) := [3,7,10,15,19,25,28]
private noncomputable def box421 : List (Fin 31) := [6,8,9,14,17,23,29]
private noncomputable def box422 : List (Fin 31) := [6,9,10,13,21,24,26]
private noncomputable def box423 : List (Fin 31) := [3,6,10,15,19,24,29]
private noncomputable def box424 : List (Fin 31) := [3,8,13,16,18,24,26]
private noncomputable def box425 : List (Fin 31) := [3,9,13,15,20,22,26]
private noncomputable def box426 : List (Fin 31) := [3,9,13,16,19,22,26]
private noncomputable def box427 : List (Fin 31) := [3,8,9,13,20,25,29]
private noncomputable def box428 : List (Fin 31) := [2,8,11,13,19,26,29]
private noncomputable def box429 : List (Fin 31) := [2,9,11,13,18,26,29]
private noncomputable def box430 : List (Fin 31) := [2,8,12,15,19,25,27]
private noncomputable def box431 : List (Fin 31) := [2,8,9,13,19,27,30]
private noncomputable def box432 : List (Fin 31) := [4,9,10,13,19,26,27]
private noncomputable def box433 : List (Fin 31) := [6,7,9,15,20,24,27]
private noncomputable def box434 : List (Fin 31) := [5,8,11,15,18,23,26]
private noncomputable def leaf76 : SignCertificate.Tree 31 := .leaf [(279,box418),(31,box419),(155,box420),(186,box421),(7285,box417),(5456,box270),(7843,box9),(1612,box422),(5208,box423),(620,box424),(1581,box425),(93,box426),(372,box427),(620,box428),(1643,box429),(186,box430),(744,box431),(744,box432),(589,box433),(310,box434)] [] 8029
private theorem checked76 : leaf76.checkCount tally 6 593775 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 30 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box435 : List (Fin 31) := [1,2,9,19,21,24,30]
private noncomputable def pos77 := box435 :: pos75
private noncomputable def neg77 := box435 :: neg48
private noncomputable def mask77 := fullMask 1 box435 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box435 ||| a) eq75
private noncomputable def box436 : List (Fin 31) := [2,5,11,15,18,26,30]
private noncomputable def box437 : List (Fin 31) := [3,6,10,15,20,24,28]
private noncomputable def box438 : List (Fin 31) := [4,7,11,13,17,24,28]
private noncomputable def box439 : List (Fin 31) := [3,7,10,13,17,24,30]
private noncomputable def box440 : List (Fin 31) := [3,7,11,16,22,23,26]
private noncomputable def box441 : List (Fin 31) := [4,7,11,15,19,22,27]
private noncomputable def box442 : List (Fin 31) := [5,8,10,13,16,21,30]
private noncomputable def box443 : List (Fin 31) := [4,9,11,13,16,22,29]
private noncomputable def box444 : List (Fin 31) := [6,8,10,13,16,22,29]
private noncomputable def box445 : List (Fin 31) := [4,8,10,13,21,23,27]
private noncomputable def box446 : List (Fin 31) := [3,7,13,15,18,23,27]
private noncomputable def box447 : List (Fin 31) := [4,8,13,16,18,22,25]
private noncomputable def box448 : List (Fin 31) := [3,8,12,16,18,23,26]
private noncomputable def box449 : List (Fin 31) := [3,8,13,16,18,21,27]
private noncomputable def box450 : List (Fin 31) := [4,6,10,13,20,23,29]
private noncomputable def box451 : List (Fin 31) := [4,6,11,14,17,23,29]
private noncomputable def box452 : List (Fin 31) := [4,6,11,16,18,21,29]
private noncomputable def box453 : List (Fin 31) := [4,6,10,16,18,26,27]
private noncomputable def box454 : List (Fin 31) := [3,7,10,15,16,26,29]
private noncomputable def box455 : List (Fin 31) := [3,7,8,14,20,26,29]
private noncomputable def box456 : List (Fin 31) := [5,8,11,13,16,25,27]
private noncomputable def box457 : List (Fin 31) := [5,8,11,15,18,22,26]
private noncomputable def leaf78 : SignCertificate.Tree 31 := .leaf [(2945,box436),(1457,box135),(7068,box437),(12834,box270),(1364,box438),(310,box439),(55924,box435),(51894,box9),(10571,box440),(13330,box441),(1147,box442),(4402,box443),(12338,box444),(2449,box445),(15097,box446),(1488,box447),(8432,box448),(651,box449),(17019,box450),(6758,box451),(155,box452),(13361,box453),(5177,box454),(13020,box455),(2604,box456),(5363,box457)] [] 60326
private theorem checked78 : leaf78.checkCount tally 6 593775 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 30 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box458 : List (Fin 31) := [2,8,12,13,18,21,26]
private noncomputable def pos79 := box458 :: pos77
private noncomputable def neg79 := box458 :: neg48
private noncomputable def mask79 := fullMask 1 box458 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box458 ||| a) eq77
private noncomputable def box459 : List (Fin 31) := [2,4,9,15,23,26,30]
private noncomputable def box460 : List (Fin 31) := [3,7,9,13,19,23,30]
private noncomputable def box461 : List (Fin 31) := [2,6,10,16,21,24,28]
private noncomputable def box462 : List (Fin 31) := [1,7,11,16,21,23,29]
private noncomputable def box463 : List (Fin 31) := [3,6,10,15,21,24,27]
private noncomputable def box464 : List (Fin 31) := [1,6,10,16,20,26,29]
private noncomputable def box465 : List (Fin 31) := [4,6,9,15,20,22,29]
private noncomputable def box466 : List (Fin 31) := [4,7,10,15,19,22,27]
private noncomputable def box467 : List (Fin 31) := [4,7,9,15,19,24,27]
private noncomputable def box468 : List (Fin 31) := [4,6,9,16,19,22,29]
private noncomputable def box469 : List (Fin 31) := [1,4,10,16,24,26,30]
private noncomputable def box470 : List (Fin 31) := [3,7,8,14,19,24,30]
private noncomputable def box471 : List (Fin 31) := [3,7,9,15,19,23,29]
private noncomputable def box472 : List (Fin 31) := [3,5,7,17,21,25,30]
private noncomputable def box473 : List (Fin 31) := [2,4,11,16,22,24,30]
private noncomputable def box474 : List (Fin 31) := [1,6,10,20,21,24,29]
private noncomputable def box475 : List (Fin 31) := [3,6,10,18,20,23,27]
private noncomputable def box476 : List (Fin 31) := [4,7,10,11,19,23,30]
private noncomputable def leaf80 : SignCertificate.Tree 31 := .leaf [(403,box459),(930,box270),(1860,box9),(372,box460),(93,box461),(217,box462),(837,box458),(527,box463),(620,box464),(31,box465),(62,box466),(248,box467),(310,box468),(93,box469),(186,box470),(589,box471),(93,box472),(620,box473),(186,box474),(186,box475),(186,box476)] [] 1953
private theorem checked80 : leaf80.checkCount tally 6 593775 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 30 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box477 : List (Fin 31) := [2,3,12,18,20,25,29]
private noncomputable def box478 : List (Fin 31) := [4,5,9,10,21,26,30]
private noncomputable def box479 : List (Fin 31) := [3,7,12,16,19,22,26]
private noncomputable def box480 : List (Fin 31) := [3,7,12,15,18,24,26]
private noncomputable def box481 : List (Fin 31) := [3,6,12,15,19,24,26]
private noncomputable def box482 : List (Fin 31) := [2,9,11,17,20,21,27]
private noncomputable def box483 : List (Fin 31) := [2,5,11,17,20,24,27]
private noncomputable def box484 : List (Fin 31) := [2,7,10,16,19,24,27]
private noncomputable def box485 : List (Fin 31) := [1,4,11,17,23,25,28]
private noncomputable def box486 : List (Fin 31) := [1,6,9,15,22,25,29]
private noncomputable def box487 : List (Fin 31) := [1,9,11,16,18,22,29]
private noncomputable def box488 : List (Fin 31) := [1,7,11,15,19,22,30]
private noncomputable def box489 : List (Fin 31) := [1,4,9,18,23,25,30]
private noncomputable def box490 : List (Fin 31) := [1,4,11,16,22,25,29]
private noncomputable def box491 : List (Fin 31) := [2,5,8,20,21,24,29]
private noncomputable def box492 : List (Fin 31) := [4,6,8,17,20,21,29]
private noncomputable def box493 : List (Fin 31) := [2,6,9,14,21,23,30]
private noncomputable def box494 : List (Fin 31) := [3,6,8,13,21,24,29]
private noncomputable def box495 : List (Fin 31) := [3,6,8,14,22,23,29]
private noncomputable def box496 : List (Fin 31) := [3,9,11,13,16,20,30]
private noncomputable def box497 : List (Fin 31) := [4,7,10,13,20,21,28]
private noncomputable def box498 : List (Fin 31) := [4,8,10,13,16,21,29]
private noncomputable def box499 : List (Fin 31) := [3,4,13,16,19,21,30]
private noncomputable def leaf81 : SignCertificate.Tree 31 := .leaf [(1333,box477),(992,box478),(651,box479),(992,box480),(2263,box481),(248,box482),(1178,box483),(3968,box484),(682,box485),(1767,box486),(527,box487),(1984,box488),(3720,box270),(2542,box489),(6913,box9),(93,box490),(31,box491),(93,box492),(2356,box493),(682,box494),(1953,box495),(682,box496),(1519,box497),(2635,box498),(558,box499)] [] 9114
private theorem checked81 : leaf81.checkCount tally 6 593775 mask79 pos79 neg48 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 30 6 pos79 neg48 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf81 thresholdOK eq79 checked81
private theorem ok79 : SignCertificate.Excludes 30 6 pos77 neg48 := SignCertificate.splitExcludes box458 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 30 6 pos75 neg48 := SignCertificate.splitExcludes box435 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 30 6 pos73 neg48 := SignCertificate.splitExcludes box417 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 30 6 pos71 neg48 := SignCertificate.splitExcludes box406 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 30 6 pos69 neg48 := SignCertificate.splitExcludes box392 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 30 6 pos67 neg48 := SignCertificate.splitExcludes box379 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 30 6 pos65 neg48 := SignCertificate.splitExcludes box367 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 30 6 pos63 neg48 := SignCertificate.splitExcludes box348 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 30 6 pos61 neg48 := SignCertificate.splitExcludes box338 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 30 6 pos59 neg48 := SignCertificate.splitExcludes box332 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 30 6 pos57 neg48 := SignCertificate.splitExcludes box322 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 30 6 pos55 neg48 := SignCertificate.splitExcludes box307 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 30 6 pos53 neg48 := SignCertificate.splitExcludes box295 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 30 6 pos51 neg48 := SignCertificate.splitExcludes box289 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 30 6 pos49 neg48 := SignCertificate.splitExcludes box281 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 30 6 pos46 neg48 := SignCertificate.splitExcludes box271 (by decide) ok51 ok50
private noncomputable def box500 : List (Fin 31) := [0,3,10,17,19,23,30]
private noncomputable def pos82 := box500 :: pos48
private noncomputable def neg82 := box500 :: seedNeg
private noncomputable def mask82 := fullMask 1 box500 ||| mask48
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box500 ||| a) eq48
private noncomputable def box501 : List (Fin 31) := [4,6,7,11,13,20,29]
private noncomputable def pos83 := box501 :: pos48
private noncomputable def neg83 := box501 :: neg82
private noncomputable def mask83 := fullMask 1 box501 ||| mask48
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box501 ||| a) eq48
private noncomputable def box502 : List (Fin 31) := [2,9,15,16,21,25,27]
private noncomputable def box503 : List (Fin 31) := [2,7,16,21,22,24,27]
private noncomputable def box504 : List (Fin 31) := [2,8,9,15,23,26,29]
private noncomputable def box505 : List (Fin 31) := [6,8,9,15,22,26,27]
private noncomputable def box506 : List (Fin 31) := [7,9,13,15,21,22,26]
private noncomputable def box507 : List (Fin 31) := [8,9,11,15,21,23,26]
private noncomputable def box508 : List (Fin 31) := [4,9,14,16,20,23,26]
private noncomputable def leaf84 : SignCertificate.Tree 31 := .leaf [(217,box500),(186,box501),(217,box9),(62,box502),(124,box503),(31,box504),(31,box505),(31,box506),(31,box507),(31,box508)] [] 217
private theorem checked84 : leaf84.checkCount tally 6 593775 mask48 pos48 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 30 6 pos48 neg83 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf84 thresholdOK eq48 checked84
private noncomputable def box509 : List (Fin 31) := [2,7,9,11,16,22,29]
private noncomputable def pos85 := box509 :: pos83
private noncomputable def neg85 := box509 :: neg82
private noncomputable def mask85 := fullMask 1 box509 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box509 ||| a) eq83
private noncomputable def box510 : List (Fin 31) := [4,7,13,16,21,25,26]
private noncomputable def box511 : List (Fin 31) := [5,6,13,14,21,26,27]
private noncomputable def box512 : List (Fin 31) := [4,6,15,20,21,24,26]
private noncomputable def box513 : List (Fin 31) := [4,8,9,20,21,25,27]
private noncomputable def box514 : List (Fin 31) := [2,8,13,19,21,24,27]
private noncomputable def box515 : List (Fin 31) := [5,8,11,13,20,26,27]
private noncomputable def box516 : List (Fin 31) := [6,8,10,13,21,26,27]
private noncomputable def box517 : List (Fin 31) := [4,6,13,17,20,24,27]
private noncomputable def box518 : List (Fin 31) := [5,8,12,15,19,23,27]
private noncomputable def box519 : List (Fin 31) := [6,8,12,15,19,24,26]
private noncomputable def box520 : List (Fin 31) := [4,8,13,15,18,24,27]
private noncomputable def box521 : List (Fin 31) := [3,8,13,15,21,24,27]
private noncomputable def box522 : List (Fin 31) := [5,6,8,14,22,26,29]
private noncomputable def box523 : List (Fin 31) := [1,6,8,19,24,27,30]
private noncomputable def leaf86 : SignCertificate.Tree 31 := .leaf [(837,box500),(93,box510),(62,box511),(868,box9),(775,box509),(279,box512),(93,box513),(93,box514),(93,box515),(31,box516),(62,box517),(31,box518),(31,box519),(341,box520),(31,box521),(93,box522),(31,box523)] [] 868
private theorem checked86 : leaf86.checkCount tally 6 593775 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 30 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box524 : List (Fin 31) := [4,7,10,13,19,22,24]
private noncomputable def pos87 := box524 :: pos85
private noncomputable def neg87 := box524 :: neg82
private noncomputable def mask87 := fullMask 1 box524 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box524 ||| a) eq85
private noncomputable def box525 : List (Fin 31) := [2,7,9,16,21,26,29]
private noncomputable def box526 : List (Fin 31) := [2,6,9,16,21,27,29]
private noncomputable def box527 : List (Fin 31) := [6,8,9,15,20,26,27]
private noncomputable def box528 : List (Fin 31) := [3,7,11,16,20,26,27]
private noncomputable def box529 : List (Fin 31) := [2,7,8,15,21,26,30]
private noncomputable def box530 : List (Fin 31) := [3,9,11,16,22,23,27]
private noncomputable def leaf88 : SignCertificate.Tree 31 := .leaf [(155,box500),(217,box524),(31,box525),(124,box526),(279,box9),(31,box527),(31,box528),(62,box529),(31,box530)] [] 217
private theorem checked88 : leaf88.checkCount tally 6 593775 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 30 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box531 : List (Fin 31) := [1,4,6,13,20,26,28]
private noncomputable def pos89 := box531 :: pos87
private noncomputable def neg89 := box531 :: neg82
private noncomputable def mask89 := fullMask 1 box531 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box531 ||| a) eq87
private noncomputable def box532 : List (Fin 31) := [2,7,11,15,20,24,29]
private noncomputable def box533 : List (Fin 31) := [5,9,11,16,21,24,25]
private noncomputable def box534 : List (Fin 31) := [5,8,11,14,18,22,29]
private noncomputable def box535 : List (Fin 31) := [2,7,14,16,21,24,27]
private noncomputable def box536 : List (Fin 31) := [2,7,13,16,22,24,27]
private noncomputable def box537 : List (Fin 31) := [2,8,12,15,21,25,27]
private noncomputable def box538 : List (Fin 31) := [7,9,14,16,18,22,25]
private noncomputable def box539 : List (Fin 31) := [7,9,11,12,21,24,27]
private noncomputable def box540 : List (Fin 31) := [2,8,9,16,22,24,29]
private noncomputable def box541 : List (Fin 31) := [6,8,11,15,18,23,27]
private noncomputable def box542 : List (Fin 31) := [3,9,11,16,21,23,27]
private noncomputable def box543 : List (Fin 31) := [7,9,12,15,18,22,26]
private noncomputable def box544 : List (Fin 31) := [6,9,12,15,18,21,27]
private noncomputable def box545 : List (Fin 31) := [3,8,12,15,19,24,27]
private noncomputable def box546 : List (Fin 31) := [3,9,12,16,18,24,27]
private noncomputable def box547 : List (Fin 31) := [3,7,12,14,18,22,30]
private noncomputable def box548 : List (Fin 31) := [5,10,11,15,19,22,27]
private noncomputable def box549 : List (Fin 31) := [2,5,9,16,21,24,30]
private noncomputable def box550 : List (Fin 31) := [6,8,10,15,16,22,30]
private noncomputable def box551 : List (Fin 31) := [4,8,12,14,16,22,30]
private noncomputable def leaf90 : SignCertificate.Tree 31 := .leaf [(1178,box532),(5921,box531),(4836,box500),(992,box533),(1302,box534),(589,box535),(155,box536),(1271,box537),(1457,box538),(465,box539),(1395,box540),(2356,box9),(992,box541),(248,box542),(155,box543),(682,box544),(620,box545),(155,box546),(217,box547),(899,box548),(527,box549),(341,box550),(155,box551)] [] 6076
private theorem checked90 : leaf90.checkCount tally 6 593775 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 30 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box552 : List (Fin 31) := [4,7,8,15,19,22,27]
private noncomputable def pos91 := box552 :: pos89
private noncomputable def neg91 := box552 :: neg82
private noncomputable def mask91 := fullMask 1 box552 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box552 ||| a) eq89
private noncomputable def box553 : List (Fin 31) := [2,6,10,16,21,24,29]
private noncomputable def box554 : List (Fin 31) := [2,9,13,16,21,24,26]
private noncomputable def box555 : List (Fin 31) := [2,8,9,16,21,24,29]
private noncomputable def box556 : List (Fin 31) := [6,9,11,13,21,24,26]
private noncomputable def box557 : List (Fin 31) := [4,8,11,13,16,23,30]
private noncomputable def box558 : List (Fin 31) := [1,5,11,16,24,26,29]
private noncomputable def box559 : List (Fin 31) := [2,8,11,13,20,25,29]
private noncomputable def box560 : List (Fin 31) := [6,9,11,15,16,24,27]
private noncomputable def box561 : List (Fin 31) := [3,6,9,13,21,26,29]
private noncomputable def box562 : List (Fin 31) := [2,7,10,13,18,26,30]
private noncomputable def box563 : List (Fin 31) := [2,6,11,16,22,23,29]
private noncomputable def leaf92 : SignCertificate.Tree 31 := .leaf [(372,box500),(155,box553),(93,box554),(465,box9),(31,box555),(403,box552),(93,box556),(31,box557),(31,box558),(93,box559),(31,box560),(62,box561),(31,box562),(31,box563)] [] 434
private theorem checked92 : leaf92.checkCount tally 6 593775 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 30 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box564 : List (Fin 31) := [7,9,11,15,16,20,22]
private noncomputable def pos93 := box564 :: pos91
private noncomputable def neg93 := box564 :: neg82
private noncomputable def mask93 := fullMask 1 box564 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box564 ||| a) eq91
private noncomputable def box565 : List (Fin 31) := [4,8,9,16,20,26,27]
private noncomputable def box566 : List (Fin 31) := [3,4,9,16,20,27,29]
private noncomputable def box567 : List (Fin 31) := [4,6,8,15,22,24,29]
private noncomputable def box568 : List (Fin 31) := [2,7,8,15,21,26,29]
private noncomputable def box569 : List (Fin 31) := [2,7,13,15,21,24,27]
private noncomputable def box570 : List (Fin 31) := [2,6,8,11,22,27,30]
private noncomputable def box571 : List (Fin 31) := [2,5,8,13,20,27,30]
private noncomputable def box572 : List (Fin 31) := [1,6,9,17,21,26,29]
private noncomputable def box573 : List (Fin 31) := [1,7,13,16,22,26,27]
private noncomputable def box574 : List (Fin 31) := [4,8,10,13,22,25,27]
private noncomputable def box575 : List (Fin 31) := [2,5,10,13,23,26,29]
private noncomputable def box576 : List (Fin 31) := [5,7,9,13,24,26,27]
private noncomputable def box577 : List (Fin 31) := [3,6,9,13,20,26,29]
private noncomputable def box578 : List (Fin 31) := [4,6,8,13,21,26,29]
private noncomputable def box579 : List (Fin 31) := [2,8,11,16,21,24,27]
private noncomputable def box580 : List (Fin 31) := [2,6,11,17,23,24,27]
private noncomputable def box581 : List (Fin 31) := [2,4,8,19,22,26,29]
private noncomputable def box582 : List (Fin 31) := [2,4,9,16,21,24,30]
private noncomputable def box583 : List (Fin 31) := [2,4,11,16,22,24,29]
private noncomputable def leaf94 : SignCertificate.Tree 31 := .leaf [(3658,box500),(4123,box9),(2356,box564),(403,box565),(279,box566),(341,box567),(155,box568),(1271,box569),(124,box570),(186,box571),(434,box572),(31,box573),(341,box574),(124,box575),(310,box576),(186,box577),(1674,box578),(434,box579),(744,box580),(465,box581),(155,box582),(465,box583)] [] 4123
private theorem checked94 : leaf94.checkCount tally 6 593775 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 30 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box584 : List (Fin 31) := [3,5,7,13,21,27,29]
private noncomputable def box585 : List (Fin 31) := [1,4,13,19,22,26,27]
private noncomputable def box586 : List (Fin 31) := [2,5,9,10,21,27,30]
private noncomputable def box587 : List (Fin 31) := [2,7,9,11,17,27,30]
private noncomputable def box588 : List (Fin 31) := [2,6,9,19,22,24,27]
private noncomputable def box589 : List (Fin 31) := [4,8,11,13,19,24,27]
private noncomputable def box590 : List (Fin 31) := [2,4,11,15,20,24,29]
private noncomputable def box591 : List (Fin 31) := [4,8,11,18,20,22,26]
private noncomputable def box592 : List (Fin 31) := [4,8,12,15,20,22,26]
private noncomputable def box593 : List (Fin 31) := [4,7,11,15,22,23,26]
private noncomputable def box594 : List (Fin 31) := [1,7,13,16,18,21,30]
private noncomputable def box595 : List (Fin 31) := [3,6,9,13,16,24,30]
private noncomputable def box596 : List (Fin 31) := [2,8,10,16,20,24,27]
private noncomputable def box597 : List (Fin 31) := [2,8,10,13,21,23,29]
private noncomputable def box598 : List (Fin 31) := [2,6,10,15,20,23,29]
private noncomputable def box599 : List (Fin 31) := [2,7,10,15,21,23,28]
private noncomputable def box600 : List (Fin 31) := [3,7,9,16,21,24,27]
private noncomputable def box601 : List (Fin 31) := [1,6,8,16,21,26,29]
private noncomputable def box602 : List (Fin 31) := [1,7,9,16,20,25,29]
private noncomputable def box603 : List (Fin 31) := [2,4,9,16,20,26,29]
private noncomputable def box604 : List (Fin 31) := [6,9,11,15,18,22,26]
private noncomputable def box605 : List (Fin 31) := [2,7,11,14,17,22,30]
private noncomputable def box606 : List (Fin 31) := [2,8,11,15,19,22,29]
private noncomputable def leaf95 : SignCertificate.Tree 31 := .leaf [(1426,box584),(1581,box585),(496,box586),(341,box587),(6665,box500),(1891,box588),(11749,box9),(4402,box589),(1705,box590),(1767,box591),(2976,box592),(589,box593),(2108,box594),(2139,box595),(93,box596),(961,box597),(3534,box598),(1922,box599),(3441,box600),(3317,box601),(1922,box602),(651,box603),(2790,box604),(1922,box605),(155,box606)] [] 13671
private theorem checked95 : leaf95.checkCount tally 6 593775 mask93 pos93 neg82 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 30 6 pos93 neg82 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 30 6 pos91 neg82 := SignCertificate.splitExcludes box564 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 30 6 pos89 neg82 := SignCertificate.splitExcludes box552 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 30 6 pos87 neg82 := SignCertificate.splitExcludes box531 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 30 6 pos85 neg82 := SignCertificate.splitExcludes box524 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 30 6 pos83 neg82 := SignCertificate.splitExcludes box509 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 30 6 pos48 neg82 := SignCertificate.splitExcludes box501 (by decide) ok85 ok84
private noncomputable def box607 : List (Fin 31) := [1,4,8,11,16,20,30]
private noncomputable def pos96 := box607 :: pos82
private noncomputable def neg96 := box607 :: seedNeg
private noncomputable def mask96 := fullMask 1 box607 ||| mask82
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box607 ||| a) eq82
private noncomputable def box608 : List (Fin 31) := [4,6,12,20,22,23,27]
private noncomputable def box609 : List (Fin 31) := [6,7,11,21,22,23,26]
private noncomputable def box610 : List (Fin 31) := [6,7,15,17,19,23,26]
private noncomputable def box611 : List (Fin 31) := [3,6,10,18,21,23,29]
private noncomputable def box612 : List (Fin 31) := [3,6,13,17,21,25,27]
private noncomputable def box613 : List (Fin 31) := [3,7,10,18,23,25,27]
private noncomputable def box614 : List (Fin 31) := [2,7,10,14,21,26,29]
private noncomputable def box615 : List (Fin 31) := [7,10,12,15,19,22,26]
private noncomputable def box616 : List (Fin 31) := [5,10,13,15,20,22,26]
private noncomputable def box617 : List (Fin 31) := [6,9,10,15,21,25,26]
private noncomputable def box618 : List (Fin 31) := [2,9,13,17,22,24,27]
private noncomputable def box619 : List (Fin 31) := [2,10,15,18,23,24,26]
private noncomputable def box620 : List (Fin 31) := [3,9,14,18,21,23,26]
private noncomputable def box621 : List (Fin 31) := [3,7,9,15,21,24,29]
private noncomputable def leaf97 : SignCertificate.Tree 31 := .leaf [(4278,box9),(3906,box607),(217,box608),(62,box609),(899,box610),(1612,box611),(155,box612),(899,box613),(775,box614),(124,box615),(341,box616),(31,box617),(2635,box618),(124,box619),(93,box620),(1147,box621)] [] 3906
private theorem checked97 : leaf97.checkCount tally 6 593775 mask82 pos82 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 30 6 pos82 neg96 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf97 thresholdOK eq82 checked97
private noncomputable def box622 : List (Fin 31) := [0,3,12,17,21,24,29]
private noncomputable def pos98 := box622 :: pos96
private noncomputable def neg98 := box622 :: seedNeg
private noncomputable def mask98 := fullMask 1 box622 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box622 ||| a) eq96
private noncomputable def box623 : List (Fin 31) := [2,6,8,10,16,20,30]
private noncomputable def pos99 := box623 :: pos96
private noncomputable def neg99 := box623 :: neg98
private noncomputable def mask99 := fullMask 1 box623 ||| mask96
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box623 ||| a) eq96
private noncomputable def box624 : List (Fin 31) := [4,9,12,16,20,23,26]
private noncomputable def box625 : List (Fin 31) := [5,8,11,15,20,25,26]
private noncomputable def box626 : List (Fin 31) := [4,7,11,17,21,23,27]
private noncomputable def box627 : List (Fin 31) := [3,8,11,14,23,26,27]
private noncomputable def box628 : List (Fin 31) := [7,8,9,15,22,24,27]
private noncomputable def box629 : List (Fin 31) := [4,9,11,14,18,26,27]
private noncomputable def leaf100 : SignCertificate.Tree 31 := .leaf [(186,box622),(248,box9),(217,box623),(62,box624),(31,box625),(124,box626),(31,box627),(31,box628),(31,box629)] [] 217
private theorem checked100 : leaf100.checkCount tally 6 593775 mask96 pos96 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 30 6 pos96 neg99 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf100 thresholdOK eq96 checked100
private noncomputable def box630 : List (Fin 31) := [4,9,10,11,16,21,23]
private noncomputable def pos101 := box630 :: pos99
private noncomputable def neg101 := box630 :: neg98
private noncomputable def mask101 := fullMask 1 box630 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box630 ||| a) eq99
private noncomputable def box631 : List (Fin 31) := [2,8,13,16,20,26,27]
private noncomputable def box632 : List (Fin 31) := [2,6,8,15,21,27,30]
private noncomputable def box633 : List (Fin 31) := [2,7,8,18,20,26,30]
private noncomputable def box634 : List (Fin 31) := [2,6,7,18,22,27,30]
private noncomputable def box635 : List (Fin 31) := [3,7,14,15,20,24,27]
private noncomputable def box636 : List (Fin 31) := [3,6,8,19,20,26,29]
private noncomputable def leaf102 : SignCertificate.Tree 31 := .leaf [(31,box631),(279,box9),(217,box630),(31,box523),(124,box622),(31,box632),(93,box633),(62,box634),(62,box635),(31,box636)] [] 217
private theorem checked102 : leaf102.checkCount tally 6 593775 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 30 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box637 : List (Fin 31) := [1,4,8,16,19,21,29]
private noncomputable def pos103 := box637 :: pos101
private noncomputable def neg103 := box637 :: neg98
private noncomputable def mask103 := fullMask 1 box637 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box637 ||| a) eq101
private noncomputable def box638 : List (Fin 31) := [3,7,10,19,21,24,27]
private noncomputable def box639 : List (Fin 31) := [3,8,11,15,19,26,27]
private noncomputable def box640 : List (Fin 31) := [2,7,10,13,23,24,30]
private noncomputable def box641 : List (Fin 31) := [7,9,11,15,18,23,26]
private noncomputable def box642 : List (Fin 31) := [2,6,10,13,20,26,30]
private noncomputable def box643 : List (Fin 31) := [3,6,11,18,22,24,27]
private noncomputable def box644 : List (Fin 31) := [3,9,13,14,21,23,27]
private noncomputable def box645 : List (Fin 31) := [2,7,10,14,20,24,30]
private noncomputable def leaf104 : SignCertificate.Tree 31 := .leaf [(248,box637),(217,box9),(31,box638),(31,box639),(62,box640),(93,box641),(93,box642),(93,box643),(62,box644),(31,box645)] [] 217
private theorem checked104 : leaf104.checkCount tally 6 593775 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 30 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box646 : List (Fin 31) := [3,6,10,11,19,20,26]
private noncomputable def pos105 := box646 :: pos103
private noncomputable def neg105 := box646 :: neg98
private noncomputable def mask105 := fullMask 1 box646 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box646 ||| a) eq103
private noncomputable def box647 : List (Fin 31) := [4,8,12,14,16,23,29]
private noncomputable def box648 : List (Fin 31) := [1,7,9,15,22,27,30]
private noncomputable def box649 : List (Fin 31) := [2,7,9,14,23,24,30]
private noncomputable def box650 : List (Fin 31) := [2,8,13,18,21,23,27]
private noncomputable def box651 : List (Fin 31) := [2,8,13,16,18,22,30]
private noncomputable def box652 : List (Fin 31) := [3,8,9,16,20,23,29]
private noncomputable def box653 : List (Fin 31) := [2,7,8,16,22,27,29]
private noncomputable def leaf106 : SignCertificate.Tree 31 := .leaf [(124,box622),(31,box647),(248,box646),(93,box648),(93,box649),(217,box9),(62,box650),(31,box651),(31,box652),(31,box653)] [] 217
private theorem checked106 : leaf106.checkCount tally 6 593775 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 30 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box654 : List (Fin 31) := [1,7,11,15,18,22,26]
private noncomputable def pos107 := box654 :: pos105
private noncomputable def neg107 := box654 :: neg98
private noncomputable def mask107 := fullMask 1 box654 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box654 ||| a) eq105
private noncomputable def box655 : List (Fin 31) := [2,5,10,15,20,25,30]
private noncomputable def box656 : List (Fin 31) := [3,6,9,20,21,24,28]
private noncomputable def box657 : List (Fin 31) := [4,6,9,13,22,24,29]
private noncomputable def box658 : List (Fin 31) := [2,4,9,16,21,27,30]
private noncomputable def box659 : List (Fin 31) := [3,6,10,14,20,23,30]
private noncomputable def box660 : List (Fin 31) := [4,6,8,13,20,27,29]
private noncomputable def box661 : List (Fin 31) := [3,8,10,13,19,23,30]
private noncomputable def box662 : List (Fin 31) := [5,8,10,13,19,23,28]
private noncomputable def box663 : List (Fin 31) := [4,8,9,16,21,24,27]
private noncomputable def box664 : List (Fin 31) := [4,7,10,13,20,24,28]
private noncomputable def box665 : List (Fin 31) := [2,6,9,18,19,27,29]
private noncomputable def box666 : List (Fin 31) := [4,6,9,14,19,25,29]
private noncomputable def leaf108 : SignCertificate.Tree 31 := .leaf [(93,box622),(62,box655),(124,box9),(279,box654),(31,box656),(31,box657),(62,box658),(62,box659),(31,box660),(31,box661),(31,box662),(31,box663),(31,box664),(31,box665),(31,box666)] [] 217
private theorem checked108 : leaf108.checkCount tally 6 593775 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 30 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box667 : List (Fin 31) := [6,7,9,11,15,20,27]
private noncomputable def pos109 := box667 :: pos107
private noncomputable def neg109 := box667 :: neg98
private noncomputable def mask109 : Nat := unionDigits% 31 1 1 mask48 [0,3,10,17,19,23,30] [1,4,8,11,16,20,30] [2,6,8,10,16,20,30] [4,9,10,11,16,21,23] [1,4,8,16,19,21,29] [3,6,10,11,19,20,26] [1,7,11,15,18,22,26] [6,7,9,11,15,20,27]
private theorem cached109 : fullMask 1 box667 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box667 ||| a) eq107).trans cached109
private noncomputable def box668 : List (Fin 31) := [3,9,15,16,19,23,26]
private noncomputable def box669 : List (Fin 31) := [2,4,8,19,22,26,30]
private noncomputable def box670 : List (Fin 31) := [2,8,16,19,22,23,26]
private noncomputable def box671 : List (Fin 31) := [2,8,10,15,20,23,30]
private noncomputable def box672 : List (Fin 31) := [4,8,10,14,16,23,30]
private noncomputable def box673 : List (Fin 31) := [4,8,10,15,18,23,28]
private noncomputable def box674 : List (Fin 31) := [1,9,14,19,22,23,28]
private noncomputable def box675 : List (Fin 31) := [4,8,13,17,18,23,26]
private noncomputable def box676 : List (Fin 31) := [4,8,10,13,18,23,29]
private noncomputable def box677 : List (Fin 31) := [1,5,10,19,22,25,30]
private noncomputable def box678 : List (Fin 31) := [2,4,10,19,23,24,30]
private noncomputable def box679 : List (Fin 31) := [2,4,10,15,21,26,30]
private noncomputable def leaf110 : SignCertificate.Tree 31 := .leaf [(620,box622),(651,box667),(31,box668),(558,box9),(155,box669),(155,box670),(93,box671),(62,box672),(62,box673),(31,box674),(93,box675),(31,box676),(93,box677),(31,box678),(217,box679)] [] 651
private theorem checked110 : leaf110.checkCount tally 6 593775 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 30 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box680 : List (Fin 31) := [2,6,9,11,19,22,30]
private noncomputable def pos111 := box680 :: pos109
private noncomputable def neg111 := box680 :: neg98
private noncomputable def mask111 := fullMask 1 box680 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box680 ||| a) eq109
private noncomputable def box681 : List (Fin 31) := [4,8,14,15,20,22,26]
private noncomputable def box682 : List (Fin 31) := [4,7,8,16,23,25,27]
private noncomputable def box683 : List (Fin 31) := [4,8,10,15,20,23,27]
private noncomputable def box684 : List (Fin 31) := [3,7,10,16,21,24,27]
private noncomputable def box685 : List (Fin 31) := [6,7,10,16,20,24,26]
private noncomputable def leaf112 : SignCertificate.Tree 31 := .leaf [(155,box622),(217,box680),(279,box9),(62,box681),(31,box682),(124,box683),(62,box684),(31,box685)] [] 217
private theorem checked112 : leaf112.checkCount tally 6 593775 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 30 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box686 : List (Fin 31) := [1,5,7,11,18,27,30]
private noncomputable def pos113 := box686 :: pos111
private noncomputable def neg113 := box686 :: neg98
private noncomputable def mask113 := fullMask 1 box686 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box686 ||| a) eq111
private noncomputable def box687 : List (Fin 31) := [4,8,9,13,16,24,30]
private noncomputable def box688 : List (Fin 31) := [3,8,10,15,19,24,27]
private noncomputable def box689 : List (Fin 31) := [3,8,11,15,20,24,26]
private noncomputable def box690 : List (Fin 31) := [2,9,13,19,21,22,26]
private noncomputable def box691 : List (Fin 31) := [2,4,10,15,21,26,29]
private noncomputable def box692 : List (Fin 31) := [2,4,9,16,22,26,29]
private noncomputable def box693 : List (Fin 31) := [2,8,10,15,20,23,29]
private noncomputable def box694 : List (Fin 31) := [4,6,9,14,20,23,29]
private noncomputable def box695 : List (Fin 31) := [3,6,10,15,19,23,29]
private noncomputable def box696 : List (Fin 31) := [3,6,10,16,20,23,28]
private noncomputable def box697 : List (Fin 31) := [4,10,14,16,19,22,24]
private noncomputable def box698 : List (Fin 31) := [4,9,10,15,20,23,26]
private noncomputable def box699 : List (Fin 31) := [3,9,13,18,19,22,25]
private noncomputable def box700 : List (Fin 31) := [4,9,10,16,19,23,26]
private noncomputable def box701 : List (Fin 31) := [3,8,9,16,19,22,30]
private noncomputable def box702 : List (Fin 31) := [2,8,13,16,21,23,26]
private noncomputable def box703 : List (Fin 31) := [4,8,13,15,16,22,28]
private noncomputable def box704 : List (Fin 31) := [4,7,10,15,20,22,28]
private noncomputable def box705 : List (Fin 31) := [2,6,9,15,20,25,29]
private noncomputable def box706 : List (Fin 31) := [2,6,13,14,20,24,28]
private noncomputable def leaf114 : SignCertificate.Tree 31 := .leaf [(1736,box9),(31,box687),(2790,box686),(248,box688),(248,box689),(1550,box622),(186,box690),(155,box691),(31,box692),(93,box693),(341,box694),(155,box695),(31,box696),(651,box697),(465,box698),(589,box699),(403,box700),(217,box701),(1550,box702),(124,box703),(837,box704),(713,box705),(310,box706)] [] 3038
private theorem checked114 : leaf114.checkCount tally 6 593775 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 30 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box707 : List (Fin 31) := [2,4,8,17,22,24,30]
private noncomputable def box708 : List (Fin 31) := [1,7,9,15,20,25,30]
private noncomputable def box709 : List (Fin 31) := [1,7,11,13,21,24,30]
private noncomputable def box710 : List (Fin 31) := [3,6,9,13,21,23,29]
private noncomputable def box711 : List (Fin 31) := [3,8,11,16,18,22,27]
private noncomputable def box712 : List (Fin 31) := [2,5,10,16,19,24,29]
private noncomputable def box713 : List (Fin 31) := [1,6,10,15,20,26,29]
private noncomputable def box714 : List (Fin 31) := [2,5,10,15,20,24,29]
private noncomputable def box715 : List (Fin 31) := [2,7,11,14,19,23,29]
private noncomputable def box716 : List (Fin 31) := [2,6,11,14,19,23,30]
private noncomputable def box717 : List (Fin 31) := [2,6,10,15,19,23,30]
private noncomputable def box718 : List (Fin 31) := [4,8,13,16,19,21,24]
private noncomputable def box719 : List (Fin 31) := [2,8,10,16,21,24,26]
private noncomputable def box720 : List (Fin 31) := [2,7,13,18,21,22,26]
private noncomputable def box721 : List (Fin 31) := [2,6,9,19,21,24,27]
private noncomputable def box722 : List (Fin 31) := [1,4,7,19,23,26,30]
private noncomputable def box723 : List (Fin 31) := [4,8,9,13,19,22,29]
private noncomputable def box724 : List (Fin 31) := [1,7,11,16,20,23,30]
private noncomputable def box725 : List (Fin 31) := [1,4,9,18,20,27,30]
private noncomputable def box726 : List (Fin 31) := [2,7,11,13,20,23,29]
private noncomputable def box727 : List (Fin 31) := [4,7,9,13,19,23,28]
private noncomputable def box728 : List (Fin 31) := [1,6,9,13,22,26,30]
private noncomputable def box729 : List (Fin 31) := [3,6,10,16,20,24,26]
private noncomputable def box730 : List (Fin 31) := [2,4,7,15,22,26,30]
private noncomputable def box731 : List (Fin 31) := [4,7,10,15,19,23,26]
private noncomputable def leaf115 : SignCertificate.Tree 31 := .leaf [(310,box707),(1085,box708),(1333,box709),(7378,box9),(1302,box622),(2015,box710),(4898,box711),(124,box712),(2697,box713),(961,box714),(155,box715),(930,box716),(930,box717),(1488,box718),(1457,box719),(713,box720),(1240,box721),(155,box722),(310,box723),(248,box724),(2325,box725),(899,box726),(1085,box727),(403,box728),(248,box729),(744,box730),(2046,box731)] [] 8463
private theorem checked115 : leaf115.checkCount tally 6 593775 mask113 pos113 neg98 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 30 6 pos113 neg98 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 30 6 pos111 neg98 := SignCertificate.splitExcludes box686 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 30 6 pos109 neg98 := SignCertificate.splitExcludes box680 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 30 6 pos107 neg98 := SignCertificate.splitExcludes box667 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 30 6 pos105 neg98 := SignCertificate.splitExcludes box654 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 30 6 pos103 neg98 := SignCertificate.splitExcludes box646 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 30 6 pos101 neg98 := SignCertificate.splitExcludes box637 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 30 6 pos99 neg98 := SignCertificate.splitExcludes box630 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 30 6 pos96 neg98 := SignCertificate.splitExcludes box623 (by decide) ok101 ok100
private noncomputable def box732 : List (Fin 31) := [2,4,9,11,20,23,27]
private noncomputable def pos116 := box732 :: pos98
private noncomputable def neg116 := box732 :: seedNeg
private noncomputable def mask116 := fullMask 1 box732 ||| mask98
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box732 ||| a) eq98
private noncomputable def box733 : List (Fin 31) := [8,11,13,17,20,22,24]
private noncomputable def box734 : List (Fin 31) := [6,7,10,15,19,21,29]
private noncomputable def box735 : List (Fin 31) := [5,8,10,13,19,22,29]
private noncomputable def box736 : List (Fin 31) := [3,7,10,16,19,22,30]
private noncomputable def box737 : List (Fin 31) := [4,7,8,14,19,24,30]
private noncomputable def box738 : List (Fin 31) := [1,8,14,16,20,24,30]
private noncomputable def box739 : List (Fin 31) := [3,8,14,16,21,24,26]
private noncomputable def box740 : List (Fin 31) := [5,8,10,18,22,23,26]
private noncomputable def box741 : List (Fin 31) := [1,7,12,19,21,24,30]
private noncomputable def box742 : List (Fin 31) := [5,7,8,17,21,22,30]
private noncomputable def box743 : List (Fin 31) := [1,8,14,18,21,24,29]
private noncomputable def leaf117 : SignCertificate.Tree 31 := .leaf [(3131,box9),(62,box733),(2263,box732),(62,box734),(31,box735),(1209,box736),(31,box737),(93,box738),(434,box739),(341,box740),(310,box741),(310,box742),(372,box743)] [] 1953
private theorem checked117 : leaf117.checkCount tally 6 593775 mask98 pos98 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 30 6 pos98 neg116 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf117 thresholdOK eq98 checked117
private noncomputable def box744 : List (Fin 31) := [1,4,8,13,18,23,29]
private noncomputable def pos118 := box744 :: pos116
private noncomputable def neg118 := box744 :: seedNeg
private noncomputable def mask118 := fullMask 1 box744 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box744 ||| a) eq116
private noncomputable def box745 : List (Fin 31) := [3,7,11,17,21,24,27]
private noncomputable def box746 : List (Fin 31) := [3,7,11,15,21,26,27]
private noncomputable def box747 : List (Fin 31) := [6,8,11,16,21,22,26]
private noncomputable def box748 : List (Fin 31) := [6,9,10,16,19,22,27]
private noncomputable def box749 : List (Fin 31) := [6,7,11,18,19,22,27]
private noncomputable def box750 : List (Fin 31) := [2,9,11,17,22,25,27]
private noncomputable def box751 : List (Fin 31) := [3,10,14,17,21,22,26]
private noncomputable def box752 : List (Fin 31) := [3,8,10,16,20,21,30]
private noncomputable def leaf119 : SignCertificate.Tree 31 := .leaf [(217,box9),(403,box744),(31,box745),(93,box746),(31,box747),(31,box748),(31,box749),(31,box750),(62,box751),(31,box752)] [] 217
private theorem checked119 : leaf119.checkCount tally 6 593775 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 30 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box753 : List (Fin 31) := [1,4,13,16,19,21,24]
private noncomputable def pos120 := box753 :: pos118
private noncomputable def neg120 := box753 :: seedNeg
private noncomputable def mask120 := fullMask 1 box753 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box753 ||| a) eq118
private noncomputable def box754 : List (Fin 31) := [6,7,9,11,20,26,29]
private noncomputable def box755 : List (Fin 31) := [3,8,10,11,22,27,29]
private noncomputable def box756 : List (Fin 31) := [2,7,10,17,20,23,30]
private noncomputable def box757 : List (Fin 31) := [3,9,10,19,22,23,27]
private noncomputable def box758 : List (Fin 31) := [3,8,9,16,18,23,30]
private noncomputable def box759 : List (Fin 31) := [2,8,9,14,20,25,30]
private noncomputable def box760 : List (Fin 31) := [2,7,8,15,23,25,30]
private noncomputable def box761 : List (Fin 31) := [2,6,9,14,23,27,29]
private noncomputable def box762 : List (Fin 31) := [3,7,10,14,18,23,30]
private noncomputable def box763 : List (Fin 31) := [2,6,9,16,18,27,30]
private noncomputable def box764 : List (Fin 31) := [3,7,10,11,19,27,30]
private noncomputable def box765 : List (Fin 31) := [6,8,9,11,22,23,30]
private noncomputable def leaf121 : SignCertificate.Tree 31 := .leaf [(558,box753),(434,box9),(155,box754),(217,box755),(31,box756),(62,box757),(31,box758),(31,box759),(124,box760),(62,box761),(93,box762),(62,box763),(31,box764),(31,box765)] [] 434
private theorem checked121 : leaf121.checkCount tally 6 593775 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 30 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box766 : List (Fin 31) := [1,3,6,10,18,27,30]
private noncomputable def pos122 := box766 :: pos120
private noncomputable def neg122 := box766 :: seedNeg
private noncomputable def mask122 := fullMask 1 box766 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box766 ||| a) eq120
private noncomputable def box767 : List (Fin 31) := [4,9,13,15,20,22,26]
private noncomputable def box768 : List (Fin 31) := [4,8,11,16,21,23,26]
private noncomputable def box769 : List (Fin 31) := [7,9,13,16,20,23,24]
private noncomputable def box770 : List (Fin 31) := [5,9,14,19,21,22,24]
private noncomputable def box771 : List (Fin 31) := [2,9,11,19,20,22,29]
private noncomputable def box772 : List (Fin 31) := [2,7,13,19,20,22,29]
private noncomputable def box773 : List (Fin 31) := [2,8,9,18,21,24,29]
private noncomputable def box774 : List (Fin 31) := [2,7,12,15,19,24,29]
private noncomputable def box775 : List (Fin 31) := [2,8,11,15,22,24,28]
private noncomputable def leaf123 : SignCertificate.Tree 31 := .leaf [(217,box9),(62,box767),(217,box766),(155,box768),(62,box769),(31,box770),(31,box771),(62,box772),(31,box773),(62,box774),(31,box775)] [] 217
private theorem checked123 : leaf123.checkCount tally 6 593775 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 30 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box776 : List (Fin 31) := [1,6,8,13,18,21,29]
private noncomputable def pos124 := box776 :: pos122
private noncomputable def neg124 := box776 :: seedNeg
private noncomputable def mask124 : Nat := unionDigits% 31 1 1 mask48 [0,3,10,17,19,23,30] [1,4,8,11,16,20,30] [0,3,12,17,21,24,29] [2,4,9,11,20,23,27] [1,4,8,13,18,23,29] [1,4,13,16,19,21,24] [1,3,6,10,18,27,30] [1,6,8,13,18,21,29]
private theorem cached124 : fullMask 1 box776 ||| mask122 = mask124 := by decide +kernel
private theorem eq124 : fullUnion 1 pos124 = mask124 := (congrArg (fun a => fullMask 1 box776 ||| a) eq122).trans cached124
private noncomputable def box777 : List (Fin 31) := [3,4,10,15,21,26,30]
private noncomputable def box778 : List (Fin 31) := [2,4,10,17,22,26,30]
private noncomputable def box779 : List (Fin 31) := [4,10,11,16,20,24,25]
private noncomputable def box780 : List (Fin 31) := [3,9,11,14,20,24,27]
private noncomputable def box781 : List (Fin 31) := [4,7,10,16,21,23,27]
private noncomputable def box782 : List (Fin 31) := [3,7,14,17,22,23,26]
private noncomputable def box783 : List (Fin 31) := [2,7,15,20,23,24,26]
private noncomputable def leaf125 : SignCertificate.Tree 31 := .leaf [(217,box9),(310,box776),(31,box777),(93,box778),(31,box779),(155,box780),(62,box781),(31,box782),(31,box783)] [] 217
private theorem checked125 : leaf125.checkCount tally 6 593775 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 30 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box784 : List (Fin 31) := [1,7,10,13,19,21,27]
private noncomputable def pos126 := box784 :: pos124
private noncomputable def neg126 := box784 :: seedNeg
private noncomputable def mask126 := fullMask 1 box784 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box784 ||| a) eq124
private noncomputable def box785 : List (Fin 31) := [3,4,9,15,22,26,30]
private noncomputable def box786 : List (Fin 31) := [2,6,9,21,22,24,29]
private noncomputable def box787 : List (Fin 31) := [3,6,8,18,22,24,29]
private noncomputable def box788 : List (Fin 31) := [2,6,9,18,20,24,30]
private noncomputable def box789 : List (Fin 31) := [2,5,11,16,20,24,30]
private noncomputable def box790 : List (Fin 31) := [4,8,14,16,18,22,26]
private noncomputable def box791 : List (Fin 31) := [3,8,13,18,19,23,26]
private noncomputable def box792 : List (Fin 31) := [4,8,11,14,22,23,26]
private noncomputable def box793 : List (Fin 31) := [3,6,11,15,18,24,29]
private noncomputable def leaf127 : SignCertificate.Tree 31 := .leaf [(310,box784),(217,box9),(124,box785),(31,box786),(31,box787),(62,box788),(31,box789),(31,box790),(31,box791),(31,box792),(62,box793)] [] 217
private theorem checked127 : leaf127.checkCount tally 6 593775 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 30 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box794 : List (Fin 31) := [4,7,8,11,16,21,24]
private noncomputable def pos128 := box794 :: pos126
private noncomputable def neg128 := box794 :: seedNeg
private noncomputable def mask128 := fullMask 1 box794 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box794 ||| a) eq126
private noncomputable def box795 : List (Fin 31) := [2,3,9,19,23,29,30]
private noncomputable def box796 : List (Fin 31) := [2,10,13,18,19,23,27]
private noncomputable def box797 : List (Fin 31) := [1,6,10,17,20,27,30]
private noncomputable def box798 : List (Fin 31) := [1,6,9,18,22,26,30]
private noncomputable def box799 : List (Fin 31) := [3,8,10,18,21,23,27]
private noncomputable def box800 : List (Fin 31) := [2,9,13,15,19,22,29]
private noncomputable def box801 : List (Fin 31) := [2,3,15,20,21,26,30]
private noncomputable def leaf129 : SignCertificate.Tree 31 := .leaf [(341,box9),(217,box794),(62,box795),(62,box796),(62,box797),(31,box798),(93,box799),(31,box800),(62,box801)] [] 217
private theorem checked129 : leaf129.checkCount tally 6 593775 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 30 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box802 : List (Fin 31) := [1,4,8,19,21,24,27]
private noncomputable def pos130 := box802 :: pos128
private noncomputable def neg130 := box802 :: seedNeg
private noncomputable def mask130 := fullMask 1 box802 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box802 ||| a) eq128
private noncomputable def box803 : List (Fin 31) := [7,9,10,16,18,22,26]
private noncomputable def box804 : List (Fin 31) := [5,9,11,14,18,23,26]
private noncomputable def box805 : List (Fin 31) := [5,7,11,15,20,23,26]
private noncomputable def box806 : List (Fin 31) := [2,7,9,16,21,23,30]
private noncomputable def box807 : List (Fin 31) := [3,6,10,15,20,23,29]
private noncomputable def box808 : List (Fin 31) := [2,9,11,15,21,22,29]
private noncomputable def box809 : List (Fin 31) := [3,7,9,15,18,23,30]
private noncomputable def box810 : List (Fin 31) := [2,7,11,13,18,25,30]
private noncomputable def box811 : List (Fin 31) := [3,9,12,13,16,22,30]
private noncomputable def box812 : List (Fin 31) := [3,6,10,13,16,26,30]
private noncomputable def box813 : List (Fin 31) := [2,7,12,16,18,22,30]
private noncomputable def box814 : List (Fin 31) := [2,9,11,16,20,22,29]
private noncomputable def leaf131 : SignCertificate.Tree 31 := .leaf [(434,box9),(434,box802),(93,box803),(62,box804),(31,box805),(31,box806),(279,box807),(31,box808),(31,box809),(186,box810),(62,box811),(62,box812),(62,box813),(124,box814)] [] 434
private theorem checked131 : leaf131.checkCount tally 6 593775 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 30 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box815 : List (Fin 31) := [3,6,8,10,13,21,29]
private noncomputable def pos132 := box815 :: pos130
private noncomputable def neg132 := box815 :: seedNeg
private noncomputable def mask132 := fullMask 1 box815 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box815 ||| a) eq130
private noncomputable def box816 : List (Fin 31) := [1,6,11,18,22,24,30]
private noncomputable def box817 : List (Fin 31) := [0,11,13,18,20,26,30]
private noncomputable def box818 : List (Fin 31) := [4,7,9,17,20,22,28]
private noncomputable def box819 : List (Fin 31) := [2,4,9,17,21,26,30]
private noncomputable def box820 : List (Fin 31) := [2,4,10,17,21,25,30]
private noncomputable def box821 : List (Fin 31) := [2,4,10,20,23,25,29]
private noncomputable def box822 : List (Fin 31) := [1,8,14,19,20,22,30]
private noncomputable def box823 : List (Fin 31) := [2,8,14,16,20,23,27]
private noncomputable def box824 : List (Fin 31) := [2,9,15,18,19,22,27]
private noncomputable def box825 : List (Fin 31) := [4,9,15,18,19,22,24]
private noncomputable def box826 : List (Fin 31) := [1,7,15,19,22,26,27]
private noncomputable def box827 : List (Fin 31) := [2,7,12,20,22,23,27]
private noncomputable def box828 : List (Fin 31) := [2,5,16,20,22,24,27]
private noncomputable def box829 : List (Fin 31) := [1,4,11,16,23,27,30]
private noncomputable def box830 : List (Fin 31) := [2,7,14,16,20,24,27]
private noncomputable def box831 : List (Fin 31) := [1,8,11,16,20,24,30]
private noncomputable def box832 : List (Fin 31) := [2,8,17,18,19,24,26]
private noncomputable def box833 : List (Fin 31) := [1,11,15,20,23,24,26]
private noncomputable def box834 : List (Fin 31) := [3,8,11,17,20,23,26]
private noncomputable def box835 : List (Fin 31) := [2,6,9,19,20,23,30]
private noncomputable def box836 : List (Fin 31) := [4,7,11,15,20,23,26]
private noncomputable def leaf133 : SignCertificate.Tree 31 := .leaf [(2077,box816),(62,box817),(17081,box9),(62,box818),(17081,box815),(2294,box819),(1581,box820),(62,box821),(682,box822),(868,box823),(2077,box824),(4154,box825),(4154,box826),(62,box827),(62,box828),(5859,box829),(4061,box830),(930,box831),(2418,box832),(3441,box833),(62,box834),(3658,box835),(3131,box836)] [] 17143
private theorem checked133 : leaf133.checkCount tally 6 593775 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 30 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box837 : List (Fin 31) := [3,4,10,15,19,21,27]
private noncomputable def pos134 := box837 :: pos132
private noncomputable def neg134 := box837 :: seedNeg
private noncomputable def mask134 := fullMask 1 box837 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box837 ||| a) eq132
private noncomputable def box838 : List (Fin 31) := [1,6,9,15,22,26,30]
private noncomputable def box839 : List (Fin 31) := [1,6,9,18,23,26,29]
private noncomputable def box840 : List (Fin 31) := [2,6,8,16,21,24,30]
private noncomputable def box841 : List (Fin 31) := [1,8,13,17,21,23,29]
private noncomputable def box842 : List (Fin 31) := [1,7,12,16,22,23,30]
private noncomputable def box843 : List (Fin 31) := [5,7,11,13,19,24,26]
private noncomputable def box844 : List (Fin 31) := [7,8,11,13,17,23,26]
private noncomputable def box845 : List (Fin 31) := [2,8,9,13,20,24,30]
private noncomputable def box846 : List (Fin 31) := [1,6,10,16,20,26,30]
private noncomputable def box847 : List (Fin 31) := [2,7,11,14,21,23,29]
private noncomputable def box848 : List (Fin 31) := [7,8,11,16,20,22,24]
private noncomputable def box849 : List (Fin 31) := [2,6,12,16,19,23,29]
private noncomputable def box850 : List (Fin 31) := [1,7,9,16,20,26,30]
private noncomputable def box851 : List (Fin 31) := [1,8,11,18,21,24,29]
private noncomputable def box852 : List (Fin 31) := [2,7,11,16,18,22,30]
private noncomputable def leaf135 : SignCertificate.Tree 31 := .leaf [(31,box838),(279,box839),(651,box9),(651,box837),(93,box840),(93,box841),(31,box842),(155,box843),(62,box844),(248,box845),(31,box846),(124,box847),(62,box848),(62,box849),(93,box850),(93,box851),(124,box852)] [] 651
private theorem checked135 : leaf135.checkCount tally 6 593775 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 30 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box853 : List (Fin 31) := [2,8,11,16,19,22,24]
private noncomputable def pos136 := box853 :: pos134
private noncomputable def neg136 := box853 :: seedNeg
private noncomputable def mask136 := fullMask 1 box853 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box853 ||| a) eq134
private noncomputable def box854 : List (Fin 31) := [4,7,10,15,19,23,27]
private noncomputable def box855 : List (Fin 31) := [3,7,9,10,20,26,30]
private noncomputable def box856 : List (Fin 31) := [1,4,13,18,21,27,29]
private noncomputable def box857 : List (Fin 31) := [3,6,9,13,18,26,29]
private noncomputable def box858 : List (Fin 31) := [3,7,9,13,20,22,30]
private noncomputable def box859 : List (Fin 31) := [3,6,10,14,19,23,29]
private noncomputable def box860 : List (Fin 31) := [1,6,9,15,21,26,30]
private noncomputable def box861 : List (Fin 31) := [2,6,10,16,18,23,30]
private noncomputable def box862 : List (Fin 31) := [3,6,7,13,23,26,29]
private noncomputable def leaf137 : SignCertificate.Tree 31 := .leaf [(217,box9),(93,box854),(217,box853),(62,box855),(124,box856),(31,box857),(31,box858),(31,box859),(93,box860),(31,box861),(31,box862)] [] 217
private theorem checked137 : leaf137.checkCount tally 6 593775 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 30 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box863 : List (Fin 31) := [2,4,7,15,21,26,30]
private noncomputable def box864 : List (Fin 31) := [3,7,9,17,19,24,27]
private noncomputable def box865 : List (Fin 31) := [3,9,10,15,18,23,27]
private noncomputable def box866 : List (Fin 31) := [1,7,11,18,21,24,28]
private noncomputable def box867 : List (Fin 31) := [2,8,11,16,18,22,29]
private noncomputable def box868 : List (Fin 31) := [1,8,10,17,22,23,29]
private noncomputable def box869 : List (Fin 31) := [1,6,11,16,20,23,30]
private noncomputable def box870 : List (Fin 31) := [4,7,10,13,19,23,27]
private noncomputable def box871 : List (Fin 31) := [4,8,10,15,20,22,26]
private noncomputable def box872 : List (Fin 31) := [4,8,10,13,20,23,26]
private noncomputable def box873 : List (Fin 31) := [1,9,16,19,21,22,27]
private noncomputable def box874 : List (Fin 31) := [2,6,9,15,19,24,29]
private noncomputable def box875 : List (Fin 31) := [3,8,13,17,19,21,26]
private noncomputable def box876 : List (Fin 31) := [1,7,9,12,21,26,30]
private noncomputable def box877 : List (Fin 31) := [1,3,9,18,22,27,30]
private noncomputable def box878 : List (Fin 31) := [3,8,11,16,19,22,27]
private noncomputable def box879 : List (Fin 31) := [3,8,11,13,20,23,27]
private noncomputable def box880 : List (Fin 31) := [3,6,11,16,21,24,26]
private noncomputable def box881 : List (Fin 31) := [4,8,9,13,18,21,29]
private noncomputable def box882 : List (Fin 31) := [3,7,13,16,20,22,26]
private noncomputable def box883 : List (Fin 31) := [4,10,13,16,18,21,24]
private noncomputable def box884 : List (Fin 31) := [2,7,10,13,20,22,30]
private noncomputable def box885 : List (Fin 31) := [3,7,10,13,21,24,27]
private noncomputable def leaf138 : SignCertificate.Tree 31 := .leaf [(4464,box863),(16492,box9),(31,box864),(992,box865),(2914,box866),(3379,box867),(806,box868),(6696,box869),(3999,box870),(4464,box871),(2449,box872),(775,box873),(8618,box874),(2294,box875),(341,box876),(4960,box877),(775,box878),(1550,box879),(1178,box880),(775,box881),(1302,box882),(341,box883),(31,box884),(3410,box885)] [] 16492
private theorem checked138 : leaf138.checkCount tally 6 593775 mask136 pos136 seedNeg := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 30 6 pos136 seedNeg := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf138 thresholdOK eq136 checked138
private theorem ok136 : SignCertificate.Excludes 30 6 pos134 seedNeg := SignCertificate.splitExcludes box853 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 30 6 pos132 seedNeg := SignCertificate.splitExcludes box837 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 30 6 pos130 seedNeg := SignCertificate.splitExcludes box815 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 30 6 pos128 seedNeg := SignCertificate.splitExcludes box802 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 30 6 pos126 seedNeg := SignCertificate.splitExcludes box794 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 30 6 pos124 seedNeg := SignCertificate.splitExcludes box784 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 30 6 pos122 seedNeg := SignCertificate.splitExcludes box776 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 30 6 pos120 seedNeg := SignCertificate.splitExcludes box766 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 30 6 pos118 seedNeg := SignCertificate.splitExcludes box753 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 30 6 pos116 seedNeg := SignCertificate.splitExcludes box744 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 30 6 pos98 seedNeg := SignCertificate.splitExcludes box732 (by decide) ok118 ok117
private theorem ok98 : SignCertificate.Excludes 30 6 pos96 seedNeg := SignCertificate.splitExcludes box622 (by decide) ok116 ok99
private theorem ok96 : SignCertificate.Excludes 30 6 pos82 seedNeg := SignCertificate.splitExcludes box607 (by decide) ok98 ok97
private theorem ok82 : SignCertificate.Excludes 30 6 pos48 seedNeg := SignCertificate.splitExcludes box500 (by decide) ok96 ok83
private theorem ok48 : SignCertificate.Excludes 30 6 pos46 seedNeg := SignCertificate.splitExcludes box270 (by decide) ok82 ok49
private theorem ok46 : SignCertificate.Excludes 30 6 pos44 seedNeg := SignCertificate.splitExcludes box256 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 30 6 pos42 seedNeg := SignCertificate.splitExcludes box247 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 30 6 pos40 seedNeg := SignCertificate.splitExcludes box241 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 30 6 pos38 seedNeg := SignCertificate.splitExcludes box232 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 30 6 pos36 seedNeg := SignCertificate.splitExcludes box225 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 30 6 pos0 seedNeg := SignCertificate.splitExcludes box217 (by decide) ok38 ok37
private theorem ok0 : SignCertificate.Excludes 30 6 seedPos seedNeg := SignCertificate.splitExcludes box10 (by decide) ok36 ok1

theorem region1 : SignCertificate.Excludes 30 6 [[1,3,7,9,15,20,30],[1,6,8,15,19,22,26],[1,3,8,11,19,24,27],[1,6,10,15,18,21,23],[3,4,8,10,19,21,26],[0,3,6,10,15,23,29],[0,4,7,15,18,23,26],[1,4,7,11,14,18,21],[0,6,8,12,16,20,27]] [[0,5,12,14,17,25,28]] := ok0

end MMSConjecture.N31K7
