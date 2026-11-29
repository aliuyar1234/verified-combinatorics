import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N31K7.Part00002

namespace MMSConjecture.N31K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 31) := [3,5,8,10,14,21,26]
private noncomputable def box1 : List (Fin 31) := [1,4,8,12,17,21,29]
private noncomputable def box2 : List (Fin 31) := [2,4,9,13,18,22,26]
private noncomputable def box3 : List (Fin 31) := [0,5,12,14,17,25,28]
private noncomputable def box4 : List (Fin 31) := [0,3,6,10,15,23,29]
private noncomputable def box5 : List (Fin 31) := [0,4,7,15,18,23,26]
private noncomputable def box6 : List (Fin 31) := [1,4,7,11,14,18,21]
private noncomputable def box7 : List (Fin 31) := [0,6,8,12,16,20,27]
private noncomputable def seedPos : List (List (Fin 31)) := [box0,box1,box2,box3,box4,box5,box6,box7]
private noncomputable def box8 : List (Fin 31) := [0,6,11,16,19,24,28]
private noncomputable def seedNeg : List (List (Fin 31)) := [box8]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 31 1 1 zeroMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [0,5,12,14,17,25,28] [2,4,9,13,18,22,26] [1,4,8,12,17,21,29] [3,5,8,10,14,21,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 30 6 ≤ 593775 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1314788 5
private noncomputable def box9 : List (Fin 31) := [0,8,13,14,18,23,27]
private noncomputable def pos0 := box9 :: seedPos
private noncomputable def neg0 := box9 :: seedNeg
private noncomputable def mask0 := fullMask 1 box9 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box9 ||| a) seedEq
private noncomputable def box10 : List (Fin 31) := [2,4,8,10,15,22,30]
private noncomputable def pos1 := box10 :: seedPos
private noncomputable def neg1 := box10 :: neg0
private noncomputable def mask1 := fullMask 1 box10 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box10 ||| a) seedEq
private noncomputable def box11 : List (Fin 31) := [5,7,12,20,21,25,26]
private noncomputable def box12 : List (Fin 31) := [3,5,12,18,21,25,29]
private noncomputable def box13 : List (Fin 31) := [3,7,9,17,20,26,29]
private noncomputable def box14 : List (Fin 31) := [3,7,13,17,21,25,27]
private noncomputable def box15 : List (Fin 31) := [5,9,14,16,20,23,26]
private noncomputable def box16 : List (Fin 31) := [5,7,14,17,22,24,26]
private noncomputable def leaf2 : SignCertificate.Tree 31 := .leaf [(279,box8),(217,box10),(155,box9),(31,box11),(124,box12),(31,box13),(62,box14),(31,box15),(31,box16)] [] 217
private theorem checked2 : leaf2.checkCount tally 6 593775 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 30 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box17 : List (Fin 31) := [2,7,9,13,15,20,22]
private noncomputable def pos3 := box17 :: pos1
private noncomputable def neg3 := box17 :: neg0
private noncomputable def mask3 := fullMask 1 box17 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box17 ||| a) eq1
private noncomputable def box18 : List (Fin 31) := [3,4,10,18,24,26,30]
private noncomputable def box19 : List (Fin 31) := [1,5,12,18,23,27,30]
private noncomputable def box20 : List (Fin 31) := [3,5,8,16,24,27,30]
private noncomputable def box21 : List (Fin 31) := [3,4,11,19,23,28,29]
private noncomputable def box22 : List (Fin 31) := [4,5,10,16,22,26,29]
private noncomputable def leaf4 : SignCertificate.Tree 31 := .leaf [(62,box18),(310,box17),(248,box8),(124,box19),(31,box20),(62,box9),(62,box21),(62,box22)] [] 217
private theorem checked4 : leaf4.checkCount tally 6 593775 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 30 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box23 : List (Fin 31) := [2,4,5,10,21,25,29]
private noncomputable def pos5 := box23 :: pos3
private noncomputable def neg5 := box23 :: neg0
private noncomputable def mask5 := fullMask 1 box23 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box23 ||| a) eq3
private noncomputable def box24 : List (Fin 31) := [6,7,9,15,17,26,30]
private noncomputable def box25 : List (Fin 31) := [3,9,12,15,17,24,30]
private noncomputable def box26 : List (Fin 31) := [3,9,16,17,20,25,26]
private noncomputable def box27 : List (Fin 31) := [6,9,14,17,19,22,26]
private noncomputable def box28 : List (Fin 31) := [8,12,14,15,19,22,26]
private noncomputable def box29 : List (Fin 31) := [3,7,12,16,20,22,30]
private noncomputable def box30 : List (Fin 31) := [3,8,12,15,19,22,30]
private noncomputable def leaf6 : SignCertificate.Tree 31 := .leaf [(248,box23),(217,box8),(217,box9),(31,box24),(31,box25),(31,box26),(31,box27),(31,box28),(62,box29),(62,box30)] [] 217
private theorem checked6 : leaf6.checkCount tally 6 593775 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 30 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box31 : List (Fin 31) := [2,5,10,13,16,20,25]
private noncomputable def pos7 := box31 :: pos5
private noncomputable def neg7 := box31 :: neg0
private noncomputable def mask7 := fullMask 1 box31 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box31 ||| a) eq5
private noncomputable def box32 : List (Fin 31) := [4,6,9,15,21,26,29]
private noncomputable def box33 : List (Fin 31) := [4,8,9,12,23,28,29]
private noncomputable def box34 : List (Fin 31) := [1,4,11,19,25,29,30]
private noncomputable def box35 : List (Fin 31) := [3,4,8,21,24,28,30]
private noncomputable def box36 : List (Fin 31) := [1,6,9,20,23,27,30]
private noncomputable def box37 : List (Fin 31) := [1,7,9,19,22,27,30]
private noncomputable def box38 : List (Fin 31) := [3,4,9,18,22,28,30]
private noncomputable def box39 : List (Fin 31) := [1,4,12,18,24,29,30]
private noncomputable def leaf8 : SignCertificate.Tree 31 := .leaf [(155,box8),(124,box9),(372,box31),(31,box32),(62,box33),(31,box34),(31,box35),(31,box36),(62,box37),(31,box38),(31,box39)] [] 217
private theorem checked8 : leaf8.checkCount tally 6 593775 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 30 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box40 : List (Fin 31) := [1,2,6,12,17,25,30]
private noncomputable def pos9 := box40 :: pos7
private noncomputable def neg9 := box40 :: neg0
private noncomputable def mask9 := fullMask 1 box40 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box40 ||| a) eq7
private noncomputable def box41 : List (Fin 31) := [4,7,10,18,20,22,29]
private noncomputable def box42 : List (Fin 31) := [3,5,11,16,21,26,29]
private noncomputable def box43 : List (Fin 31) := [4,5,9,17,22,26,29]
private noncomputable def box44 : List (Fin 31) := [5,8,15,16,21,22,26]
private noncomputable def box45 : List (Fin 31) := [4,7,10,15,21,24,28]
private noncomputable def box46 : List (Fin 31) := [5,9,11,15,19,22,28]
private noncomputable def box47 : List (Fin 31) := [4,9,10,15,20,22,29]
private noncomputable def box48 : List (Fin 31) := [4,9,11,18,20,24,26]
private noncomputable def box49 : List (Fin 31) := [3,5,10,18,21,26,29]
private noncomputable def leaf10 : SignCertificate.Tree 31 := .leaf [(217,box40),(124,box8),(31,box41),(217,box9),(31,box42),(31,box43),(62,box44),(62,box45),(31,box46),(62,box47),(31,box48),(62,box49)] [] 217
private theorem checked10 : leaf10.checkCount tally 6 593775 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 30 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box50 : List (Fin 31) := [1,4,8,14,20,23,26]
private noncomputable def pos11 := box50 :: pos9
private noncomputable def neg11 := box50 :: neg0
private noncomputable def mask11 := fullMask 1 box50 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box50 ||| a) eq9
private noncomputable def box51 : List (Fin 31) := [6,7,12,13,19,22,30]
private noncomputable def box52 : List (Fin 31) := [3,7,10,13,20,25,30]
private noncomputable def box53 : List (Fin 31) := [3,6,12,15,18,25,30]
private noncomputable def box54 : List (Fin 31) := [2,9,12,16,20,22,30]
private noncomputable def box55 : List (Fin 31) := [3,10,12,17,18,22,29]
private noncomputable def box56 : List (Fin 31) := [2,7,10,16,18,28,30]
private noncomputable def box57 : List (Fin 31) := [5,7,11,12,17,28,30]
private noncomputable def leaf12 : SignCertificate.Tree 31 := .leaf [(775,box50),(62,box9),(372,box8),(62,box51),(124,box52),(31,box53),(31,box54),(279,box55),(62,box56),(124,box57)] [] 434
private theorem checked12 : leaf12.checkCount tally 6 593775 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 30 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box58 : List (Fin 31) := [1,2,6,16,20,24,28]
private noncomputable def pos13 := box58 :: pos11
private noncomputable def neg13 := box58 :: neg0
private noncomputable def mask13 := fullMask 1 box58 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box58 ||| a) eq11
private noncomputable def box59 : List (Fin 31) := [4,8,10,12,18,26,30]
private noncomputable def box60 : List (Fin 31) := [5,9,10,12,17,26,30]
private noncomputable def box61 : List (Fin 31) := [5,7,10,12,19,25,30]
private noncomputable def box62 : List (Fin 31) := [4,8,12,15,22,25,26]
private noncomputable def box63 : List (Fin 31) := [5,9,12,16,21,22,26]
private noncomputable def box64 : List (Fin 31) := [4,8,11,15,19,22,29]
private noncomputable def box65 : List (Fin 31) := [4,7,10,12,22,26,29]
private noncomputable def box66 : List (Fin 31) := [5,7,11,15,19,21,30]
private noncomputable def box67 : List (Fin 31) := [3,5,11,15,21,25,30]
private noncomputable def box68 : List (Fin 31) := [4,8,11,16,22,25,26]
private noncomputable def leaf14 : SignCertificate.Tree 31 := .leaf [(310,box58),(217,box9),(31,box59),(62,box60),(31,box61),(31,box62),(31,box63),(93,box64),(31,box65),(62,box66),(31,box67),(31,box68)] [] 217
private theorem checked14 : leaf14.checkCount tally 6 593775 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 30 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box69 : List (Fin 31) := [4,7,9,10,15,20,22]
private noncomputable def pos15 := box69 :: pos13
private noncomputable def neg15 := box69 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 31 1 1 seedMask [2,4,8,10,15,22,30] [2,7,9,13,15,20,22] [2,4,5,10,21,25,29] [2,5,10,13,16,20,25] [1,2,6,12,17,25,30] [1,4,8,14,20,23,26] [1,2,6,16,20,24,28] [4,7,9,10,15,20,22]
private theorem cached15 : fullMask 1 box69 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box69 ||| a) eq13).trans cached15
private noncomputable def box70 : List (Fin 31) := [1,5,13,17,23,26,30]
private noncomputable def box71 : List (Fin 31) := [2,3,12,20,25,28,30]
private noncomputable def box72 : List (Fin 31) := [2,5,12,16,24,26,29]
private noncomputable def box73 : List (Fin 31) := [2,3,17,22,25,26,30]
private noncomputable def box74 : List (Fin 31) := [3,5,8,18,22,26,30]
private noncomputable def box75 : List (Fin 31) := [2,5,13,17,21,26,29]
private noncomputable def box76 : List (Fin 31) := [2,5,11,16,21,26,30]
private noncomputable def leaf16 : SignCertificate.Tree 31 := .leaf [(217,box69),(217,box8),(186,box9),(31,box70),(93,box71),(31,box72),(31,box73),(31,box74),(62,box42),(31,box75),(31,box76)] [] 217
private theorem checked16 : leaf16.checkCount tally 6 593775 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 30 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box77 : List (Fin 31) := [1,7,9,13,17,22,26]
private noncomputable def pos17 := box77 :: pos15
private noncomputable def neg17 := box77 :: neg0
private noncomputable def mask17 := fullMask 1 box77 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box77 ||| a) eq15
private noncomputable def box78 : List (Fin 31) := [4,5,8,19,22,27,29]
private noncomputable def box79 : List (Fin 31) := [2,6,12,16,21,25,29]
private noncomputable def box80 : List (Fin 31) := [2,5,12,18,20,25,30]
private noncomputable def box81 : List (Fin 31) := [4,5,10,15,20,25,30]
private noncomputable def box82 : List (Fin 31) := [3,5,14,15,21,25,29]
private noncomputable def box83 : List (Fin 31) := [3,4,12,15,21,27,30]
private noncomputable def box84 : List (Fin 31) := [3,5,12,16,21,25,29]
private noncomputable def box85 : List (Fin 31) := [4,6,8,17,20,25,30]
private noncomputable def box86 : List (Fin 31) := [3,5,8,21,23,25,30]
private noncomputable def box87 : List (Fin 31) := [4,5,12,17,19,25,29]
private noncomputable def box88 : List (Fin 31) := [3,4,14,20,21,24,30]
private noncomputable def box89 : List (Fin 31) := [3,4,14,18,23,25,29]
private noncomputable def leaf18 : SignCertificate.Tree 31 := .leaf [(124,box78),(2356,box77),(31,box79),(1240,box8),(62,box9),(217,box80),(310,box81),(186,box82),(620,box83),(341,box84),(31,box85),(31,box86),(93,box87),(93,box88),(31,box89)] [] 1302
private theorem checked18 : leaf18.checkCount tally 6 593775 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 30 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box90 : List (Fin 31) := [0,5,11,17,19,22,29]
private noncomputable def pos19 := box90 :: pos17
private noncomputable def neg19 := box90 :: neg0
private noncomputable def mask19 := fullMask 1 box90 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box90 ||| a) eq17
private noncomputable def box91 : List (Fin 31) := [3,5,7,12,16,24,26]
private noncomputable def pos20 := box91 :: pos17
private noncomputable def neg20 := box91 :: neg19
private noncomputable def mask20 := fullMask 1 box91 ||| mask17
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box91 ||| a) eq17
private noncomputable def box92 : List (Fin 31) := [2,10,11,19,21,25,27]
private noncomputable def box93 : List (Fin 31) := [2,4,14,19,21,25,30]
private noncomputable def box94 : List (Fin 31) := [2,9,10,15,19,27,29]
private noncomputable def box95 : List (Fin 31) := [1,8,10,15,21,27,30]
private noncomputable def box96 : List (Fin 31) := [2,6,9,15,20,28,30]
private noncomputable def box97 : List (Fin 31) := [2,9,10,17,22,25,28]
private noncomputable def leaf21 : SignCertificate.Tree 31 := .leaf [(31,box92),(372,box90),(620,box91),(248,box93),(434,box9),(62,box94),(155,box95),(31,box96),(62,box97),(31,box8)] [(124,box3)] 434
private theorem checked21 : leaf21.checkCount tally 6 593775 mask17 pos17 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 30 6 pos17 neg20 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf21 thresholdOK eq17 checked21
private noncomputable def box98 : List (Fin 31) := [3,7,10,12,15,21,26]
private noncomputable def pos22 := box98 :: pos20
private noncomputable def neg22 := box98 :: neg19
private noncomputable def mask22 := fullMask 1 box98 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box98 ||| a) eq20
private noncomputable def box99 : List (Fin 31) := [2,9,12,14,24,25,28]
private noncomputable def box100 : List (Fin 31) := [3,6,8,15,24,25,30]
private noncomputable def box101 : List (Fin 31) := [2,4,8,21,24,28,30]
private noncomputable def box102 : List (Fin 31) := [2,4,9,18,24,27,30]
private noncomputable def box103 : List (Fin 31) := [2,7,8,20,22,25,30]
private noncomputable def box104 : List (Fin 31) := [4,7,9,16,23,24,28]
private noncomputable def box105 : List (Fin 31) := [4,6,9,14,20,25,30]
private noncomputable def box106 : List (Fin 31) := [4,6,9,15,22,23,30]
private noncomputable def leaf23 : SignCertificate.Tree 31 := .leaf [(62,box99),(31,box100),(651,box90),(651,box98),(310,box9),(31,box101),(341,box102),(465,box8),(93,box103),(93,box104),(93,box105),(62,box106)] [] 651
private theorem checked23 : leaf23.checkCount tally 6 593775 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 30 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box107 : List (Fin 31) := [1,4,11,16,18,22,24]
private noncomputable def pos24 := box107 :: pos22
private noncomputable def neg24 := box107 :: neg19
private noncomputable def mask24 := fullMask 1 box107 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box107 ||| a) eq22
private noncomputable def box108 : List (Fin 31) := [2,5,10,15,21,26,30]
private noncomputable def box109 : List (Fin 31) := [5,7,9,14,17,26,30]
private noncomputable def box110 : List (Fin 31) := [5,7,9,12,21,27,29]
private noncomputable def box111 : List (Fin 31) := [3,7,9,13,20,26,30]
private noncomputable def box112 : List (Fin 31) := [3,7,9,14,20,27,29]
private noncomputable def box113 : List (Fin 31) := [5,8,10,15,17,27,28]
private noncomputable def box114 : List (Fin 31) := [3,7,8,12,23,28,30]
private noncomputable def box115 : List (Fin 31) := [3,6,9,15,21,26,29]
private noncomputable def box116 : List (Fin 31) := [3,6,10,15,20,25,29]
private noncomputable def box117 : List (Fin 31) := [2,7,9,13,21,28,30]
private noncomputable def box118 : List (Fin 31) := [2,8,10,14,21,26,29]
private noncomputable def leaf25 : SignCertificate.Tree 31 := .leaf [(279,box107),(124,box9),(62,box108),(31,box109),(31,box110),(31,box111),(31,box112),(93,box8),(31,box113),(31,box114),(31,box115),(93,box116),(62,box117),(31,box118)] [] 217
private theorem checked25 : leaf25.checkCount tally 6 593775 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 30 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box119 : List (Fin 31) := [3,4,9,12,17,21,29]
private noncomputable def pos26 := box119 :: pos24
private noncomputable def neg26 := box119 :: neg19
private noncomputable def mask26 := fullMask 1 box119 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box119 ||| a) eq24
private noncomputable def box120 : List (Fin 31) := [4,5,7,18,22,26,30]
private noncomputable def box121 : List (Fin 31) := [6,7,10,18,22,25,26]
private noncomputable def box122 : List (Fin 31) := [2,7,10,15,19,25,30]
private noncomputable def box123 : List (Fin 31) := [5,7,14,18,21,24,25]
private noncomputable def box124 : List (Fin 31) := [2,7,17,20,24,25,26]
private noncomputable def leaf27 : SignCertificate.Tree 31 := .leaf [(31,box120),(217,box9),(217,box8),(217,box119),(31,box121),(124,box108),(62,box122),(31,box123),(31,box124)] [] 217
private theorem checked27 : leaf27.checkCount tally 6 593775 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 30 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box125 : List (Fin 31) := [2,3,5,9,15,29,30]
private noncomputable def pos28 := box125 :: pos26
private noncomputable def neg28 := box125 :: neg19
private noncomputable def mask28 := fullMask 1 box125 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box125 ||| a) eq26
private noncomputable def box126 : List (Fin 31) := [4,7,15,19,21,24,25]
private noncomputable def box127 : List (Fin 31) := [7,10,12,18,20,21,25]
private noncomputable def box128 : List (Fin 31) := [4,10,12,16,21,22,26]
private noncomputable def box129 : List (Fin 31) := [4,8,10,17,20,22,28]
private noncomputable def box130 : List (Fin 31) := [5,7,9,19,21,24,27]
private noncomputable def box131 : List (Fin 31) := [5,7,10,20,22,24,26]
private noncomputable def box132 : List (Fin 31) := [6,7,10,17,22,25,26]
private noncomputable def box133 : List (Fin 31) := [3,8,12,18,20,25,26]
private noncomputable def box134 : List (Fin 31) := [4,7,13,19,20,23,26]
private noncomputable def box135 : List (Fin 31) := [4,9,12,17,21,24,25]
private noncomputable def box136 : List (Fin 31) := [4,7,14,19,22,24,25]
private noncomputable def box137 : List (Fin 31) := [2,7,12,17,22,25,27]
private noncomputable def leaf29 : SignCertificate.Tree 31 := .leaf [(3255,box125),(465,box126),(465,box127),(434,box90),(3348,box8),(3162,box9),(1953,box128),(124,box129),(93,box130),(403,box131),(310,box132),(217,box133),(589,box134),(310,box135),(31,box136),(217,box137)] [] 3472
private theorem checked29 : leaf29.checkCount tally 6 593775 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 30 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box138 : List (Fin 31) := [0,7,12,16,18,24,27]
private noncomputable def pos30 := box138 :: pos28
private noncomputable def neg30 := box138 :: neg19
private noncomputable def mask30 := fullMask 1 box138 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box138 ||| a) eq28
private noncomputable def box139 : List (Fin 31) := [3,4,7,9,17,26,30]
private noncomputable def pos31 := box139 :: pos28
private noncomputable def neg31 := box139 :: neg30
private noncomputable def mask31 := fullMask 1 box139 ||| mask28
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box139 ||| a) eq28
private noncomputable def box140 : List (Fin 31) := [2,8,10,15,21,24,29]
private noncomputable def box141 : List (Fin 31) := [5,10,11,16,22,23,25]
private noncomputable def box142 : List (Fin 31) := [5,10,13,15,21,22,25]
private noncomputable def leaf32 : SignCertificate.Tree 31 := .leaf [(93,box140),(217,box139),(124,box90),(217,box8),(217,box9),(31,box141),(62,box142)] [] 217
private theorem checked32 : leaf32.checkCount tally 6 593775 mask28 pos28 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 30 6 pos28 neg31 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf32 thresholdOK eq28 checked32
private noncomputable def box143 : List (Fin 31) := [4,5,9,11,14,17,28]
private noncomputable def pos33 := box143 :: pos31
private noncomputable def neg33 := box143 :: neg30
private noncomputable def mask33 : Nat := unionDigits% 31 1 1 mask15 [1,7,9,13,17,22,26] [3,5,7,12,16,24,26] [3,7,10,12,15,21,26] [1,4,11,16,18,22,24] [3,4,9,12,17,21,29] [2,3,5,9,15,29,30] [3,4,7,9,17,26,30] [4,5,9,11,14,17,28]
private theorem cached33 : fullMask 1 box143 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box143 ||| a) eq31).trans cached33
private noncomputable def box144 : List (Fin 31) := [2,3,15,20,22,25,30]
private noncomputable def box145 : List (Fin 31) := [3,8,12,18,21,23,26]
private noncomputable def box146 : List (Fin 31) := [3,7,13,16,22,25,26]
private noncomputable def box147 : List (Fin 31) := [1,6,8,18,24,26,30]
private noncomputable def box148 : List (Fin 31) := [2,7,8,16,20,26,30]
private noncomputable def box149 : List (Fin 31) := [2,6,10,18,20,23,30]
private noncomputable def box150 : List (Fin 31) := [2,6,10,16,21,25,29]
private noncomputable def box151 : List (Fin 31) := [1,3,13,20,25,26,30]
private noncomputable def box152 : List (Fin 31) := [1,7,10,18,21,26,29]
private noncomputable def box153 : List (Fin 31) := [2,7,10,15,22,24,29]
private noncomputable def box154 : List (Fin 31) := [1,6,10,19,22,24,30]
private noncomputable def leaf34 : SignCertificate.Tree 31 := .leaf [(124,box90),(434,box143),(124,box144),(217,box138),(155,box145),(31,box146),(31,box147),(31,box148),(31,box149),(217,box9),(155,box150),(124,box151),(62,box152),(93,box153),(93,box154)] [] 434
private theorem checked34 : leaf34.checkCount tally 6 593775 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 30 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box155 : List (Fin 31) := [2,6,8,12,14,20,30]
private noncomputable def pos35 := box155 :: pos33
private noncomputable def neg35 := box155 :: neg30
private noncomputable def mask35 := fullMask 1 box155 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box155 ||| a) eq33
private noncomputable def box156 : List (Fin 31) := [4,6,9,15,22,25,28]
private noncomputable def box157 : List (Fin 31) := [3,4,10,16,21,26,30]
private noncomputable def box158 : List (Fin 31) := [3,4,10,19,24,25,29]
private noncomputable def box159 : List (Fin 31) := [2,4,14,18,21,25,29]
private noncomputable def box160 : List (Fin 31) := [4,9,10,15,22,25,26]
private noncomputable def box161 : List (Fin 31) := [3,5,10,16,23,26,28]
private noncomputable def box162 : List (Fin 31) := [3,5,10,17,22,26,28]
private noncomputable def box163 : List (Fin 31) := [3,5,9,18,23,26,28]
private noncomputable def box164 : List (Fin 31) := [3,7,14,18,21,23,26]
private noncomputable def box165 : List (Fin 31) := [3,7,13,17,21,24,26]
private noncomputable def box166 : List (Fin 31) := [4,7,9,14,21,26,28]
private noncomputable def box167 : List (Fin 31) := [4,6,9,16,21,25,28]
private noncomputable def box168 : List (Fin 31) := [4,5,10,17,21,25,28]
private noncomputable def box169 : List (Fin 31) := [2,6,10,17,21,26,28]
private noncomputable def box170 : List (Fin 31) := [3,4,13,17,23,26,28]
private noncomputable def leaf36 : SignCertificate.Tree 31 := .leaf [(3658,box9),(2387,box8),(3906,box90),(124,box156),(5735,box155),(558,box157),(2201,box158),(186,box159),(1736,box160),(434,box161),(527,box162),(961,box163),(589,box164),(372,box165),(2635,box138),(93,box166),(279,box167),(465,box168),(372,box169),(651,box170)] [] 6293
private theorem checked36 : leaf36.checkCount tally 6 593775 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 30 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box171 : List (Fin 31) := [2,3,7,12,21,26,30]
private noncomputable def pos37 := box171 :: pos35
private noncomputable def neg37 := box171 :: neg30
private noncomputable def mask37 := fullMask 1 box171 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box171 ||| a) eq35
private noncomputable def box172 : List (Fin 31) := [2,7,11,14,20,25,29]
private noncomputable def box173 : List (Fin 31) := [4,6,10,15,20,24,28]
private noncomputable def box174 : List (Fin 31) := [1,8,10,17,21,25,29]
private noncomputable def box175 : List (Fin 31) := [2,6,10,17,22,25,28]
private noncomputable def box176 : List (Fin 31) := [7,9,10,16,21,23,25]
private noncomputable def box177 : List (Fin 31) := [4,8,10,14,16,25,30]
private noncomputable def box178 : List (Fin 31) := [5,8,12,16,19,23,25]
private noncomputable def box179 : List (Fin 31) := [5,8,9,15,17,25,29]
private noncomputable def box180 : List (Fin 31) := [3,5,9,16,22,25,29]
private noncomputable def box181 : List (Fin 31) := [4,9,10,16,20,25,26]
private noncomputable def box182 : List (Fin 31) := [4,9,15,16,19,22,25]
private noncomputable def leaf38 : SignCertificate.Tree 31 := .leaf [(31,box172),(651,box9),(186,box8),(434,box90),(589,box171),(403,box173),(31,box174),(62,box175),(31,box176),(62,box177),(62,box178),(124,box179),(31,box180),(62,box181),(124,box182)] [] 651
private theorem checked38 : leaf38.checkCount tally 6 593775 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 30 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box183 : List (Fin 31) := [5,6,7,11,17,20,25]
private noncomputable def pos39 := box183 :: pos37
private noncomputable def neg39 := box183 :: neg30
private noncomputable def mask39 := fullMask 1 box183 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box183 ||| a) eq37
private noncomputable def box184 : List (Fin 31) := [3,4,10,16,21,25,30]
private noncomputable def box185 : List (Fin 31) := [2,4,12,15,21,26,30]
private noncomputable def box186 : List (Fin 31) := [3,4,9,15,21,28,30]
private noncomputable def box187 : List (Fin 31) := [2,4,10,16,22,26,30]
private noncomputable def box188 : List (Fin 31) := [1,3,12,19,22,27,30]
private noncomputable def box189 : List (Fin 31) := [1,9,10,14,22,26,29]
private noncomputable def box190 : List (Fin 31) := [2,3,14,19,22,26,29]
private noncomputable def box191 : List (Fin 31) := [1,4,12,20,22,26,29]
private noncomputable def box192 : List (Fin 31) := [2,8,10,15,20,23,29]
private noncomputable def box193 : List (Fin 31) := [3,8,10,14,21,23,28]
private noncomputable def box194 : List (Fin 31) := [2,3,13,18,24,26,29]
private noncomputable def leaf40 : SignCertificate.Tree 31 := .leaf [(31,box90),(186,box9),(186,box183),(31,box184),(31,box185),(62,box186),(62,box187),(31,box188),(31,box8),(31,box189),(31,box190),(31,box191),(62,box192),(31,box193),(93,box138),(31,box194)] [] 217
private theorem checked40 : leaf40.checkCount tally 6 593775 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 30 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box195 : List (Fin 31) := [4,6,9,10,15,21,30]
private noncomputable def pos41 := box195 :: pos39
private noncomputable def neg41 := box195 :: neg30
private noncomputable def mask41 := fullMask 1 box195 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box195 ||| a) eq39
private noncomputable def box196 : List (Fin 31) := [1,3,9,20,25,28,30]
private noncomputable def box197 : List (Fin 31) := [3,8,12,17,20,22,26]
private noncomputable def box198 : List (Fin 31) := [2,5,12,18,20,25,28]
private noncomputable def box199 : List (Fin 31) := [3,7,11,16,21,24,26]
private noncomputable def box200 : List (Fin 31) := [2,4,12,17,23,26,28]
private noncomputable def box201 : List (Fin 31) := [3,4,8,19,25,26,29]
private noncomputable def box202 : List (Fin 31) := [2,5,8,17,24,26,29]
private noncomputable def box203 : List (Fin 31) := [2,8,12,15,23,25,26]
private noncomputable def box204 : List (Fin 31) := [2,7,9,17,21,25,28]
private noncomputable def box205 : List (Fin 31) := [2,3,13,17,23,25,30]
private noncomputable def box206 : List (Fin 31) := [3,7,12,14,19,23,28]
private noncomputable def box207 : List (Fin 31) := [3,8,12,16,19,23,26]
private noncomputable def box208 : List (Fin 31) := [2,3,13,20,22,26,29]
private noncomputable def box209 : List (Fin 31) := [2,5,9,20,22,26,28]
private noncomputable def box210 : List (Fin 31) := [2,5,10,17,23,25,28]
private noncomputable def box211 : List (Fin 31) := [3,8,13,14,20,25,26]
private noncomputable def box212 : List (Fin 31) := [3,6,8,14,20,26,30]
private noncomputable def box213 : List (Fin 31) := [2,4,12,19,23,25,28]
private noncomputable def box214 : List (Fin 31) := [2,8,12,14,21,25,27]
private noncomputable def box215 : List (Fin 31) := [3,5,11,15,21,25,28]
private noncomputable def leaf42 : SignCertificate.Tree 31 := .leaf [(8060,box195),(4123,box9),(124,box196),(93,box197),(5704,box90),(186,box198),(5239,box138),(3906,box8),(341,box199),(217,box200),(496,box201),(589,box202),(899,box203),(372,box204),(1085,box205),(899,box206),(62,box207),(1240,box190),(1519,box208),(992,box209),(1488,box210),(2821,box211),(279,box212),(775,box213),(186,box214),(589,box215)] [] 9548
private theorem checked42 : leaf42.checkCount tally 6 593775 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 30 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box216 : List (Fin 31) := [3,7,9,10,21,25,26]
private noncomputable def pos43 := box216 :: pos41
private noncomputable def neg43 := box216 :: neg30
private noncomputable def mask43 := fullMask 1 box216 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box216 ||| a) eq41
private noncomputable def box217 : List (Fin 31) := [2,4,9,14,23,28,30]
private noncomputable def box218 : List (Fin 31) := [4,8,13,14,16,23,28]
private noncomputable def box219 : List (Fin 31) := [4,6,12,14,16,24,30]
private noncomputable def box220 : List (Fin 31) := [3,6,10,15,20,24,28]
private noncomputable def box221 : List (Fin 31) := [3,6,10,16,20,23,28]
private noncomputable def box222 : List (Fin 31) := [4,5,8,15,20,25,30]
private noncomputable def box223 : List (Fin 31) := [2,4,11,16,20,26,30]
private noncomputable def box224 : List (Fin 31) := [2,4,11,15,19,28,30]
private noncomputable def box225 : List (Fin 31) := [2,6,12,15,20,24,28]
private noncomputable def box226 : List (Fin 31) := [2,6,9,15,19,25,30]
private noncomputable def leaf44 : SignCertificate.Tree 31 := .leaf [(155,box216),(217,box90),(31,box217),(31,box218),(62,box138),(155,box9),(31,box219),(31,box220),(31,box221),(31,box222),(62,box223),(31,box224),(62,box225),(31,box226)] [] 217
private theorem checked44 : leaf44.checkCount tally 6 593775 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 30 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box227 : List (Fin 31) := [3,5,9,17,20,21,26]
private noncomputable def pos45 := box227 :: pos43
private noncomputable def neg45 := box227 :: neg30
private noncomputable def mask45 := fullMask 1 box227 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box227 ||| a) eq43
private noncomputable def box228 : List (Fin 31) := [2,7,9,11,22,29,30]
private noncomputable def box229 : List (Fin 31) := [2,4,9,15,22,26,30]
private noncomputable def box230 : List (Fin 31) := [2,4,12,15,22,25,29]
private noncomputable def box231 : List (Fin 31) := [3,4,11,15,23,24,29]
private noncomputable def box232 : List (Fin 31) := [2,4,11,15,21,25,30]
private noncomputable def box233 : List (Fin 31) := [5,7,10,13,16,25,29]
private noncomputable def box234 : List (Fin 31) := [4,7,10,12,20,23,30]
private noncomputable def box235 : List (Fin 31) := [4,7,8,12,22,25,30]
private noncomputable def box236 : List (Fin 31) := [4,7,8,14,19,25,29]
private noncomputable def box237 : List (Fin 31) := [4,6,8,15,20,24,29]
private noncomputable def box238 : List (Fin 31) := [3,8,10,12,20,25,29]
private noncomputable def box239 : List (Fin 31) := [2,7,9,15,22,25,28]
private noncomputable def box240 : List (Fin 31) := [2,7,10,15,19,22,30]
private noncomputable def box241 : List (Fin 31) := [3,6,10,14,20,25,28]
private noncomputable def box242 : List (Fin 31) := [1,6,10,14,21,26,30]
private noncomputable def box243 : List (Fin 31) := [3,6,7,14,24,27,29]
private noncomputable def box244 : List (Fin 31) := [1,6,10,12,23,28,30]
private noncomputable def box245 : List (Fin 31) := [1,4,10,14,22,29,30]
private noncomputable def box246 : List (Fin 31) := [4,7,11,14,16,26,28]
private noncomputable def box247 : List (Fin 31) := [4,7,10,13,17,25,29]
private noncomputable def box248 : List (Fin 31) := [4,8,10,12,17,26,29]
private noncomputable def box249 : List (Fin 31) := [2,7,11,14,17,27,29]
private noncomputable def leaf46 : SignCertificate.Tree 31 := .leaf [(186,box228),(434,box229),(1116,box230),(93,box231),(527,box232),(310,box90),(1984,box8),(744,box138),(2511,box9),(2542,box227),(403,box233),(124,box234),(155,box235),(93,box236),(124,box237),(341,box238),(93,box239),(868,box240),(186,box241),(124,box242),(93,box243),(744,box244),(93,box245),(124,box246),(341,box247),(31,box248),(31,box249)] [] 3255
private theorem checked46 : leaf46.checkCount tally 6 593775 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 30 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box250 : List (Fin 31) := [1,7,10,14,19,24,29]
private noncomputable def pos47 := box250 :: pos45
private noncomputable def neg47 := box250 :: neg30
private noncomputable def mask47 := fullMask 1 box250 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box250 ||| a) eq45
private noncomputable def box251 : List (Fin 31) := [4,8,10,14,20,23,26]
private noncomputable def box252 : List (Fin 31) := [2,6,9,13,20,25,30]
private noncomputable def box253 : List (Fin 31) := [3,5,9,14,23,26,28]
private noncomputable def box254 : List (Fin 31) := [1,5,9,15,21,26,30]
private noncomputable def box255 : List (Fin 31) := [4,6,12,15,20,23,26]
private noncomputable def box256 : List (Fin 31) := [3,6,10,13,21,25,28]
private noncomputable def box257 : List (Fin 31) := [3,6,10,15,20,23,28]
private noncomputable def box258 : List (Fin 31) := [4,8,12,16,17,21,26]
private noncomputable def box259 : List (Fin 31) := [3,4,10,14,20,25,30]
private noncomputable def box260 : List (Fin 31) := [2,4,10,15,22,25,29]
private noncomputable def box261 : List (Fin 31) := [2,7,9,14,21,26,28]
private noncomputable def box262 : List (Fin 31) := [3,8,11,15,18,24,26]
private noncomputable def box263 : List (Fin 31) := [4,8,11,12,18,23,28]
private noncomputable def box264 : List (Fin 31) := [3,8,9,12,21,23,30]
private noncomputable def box265 : List (Fin 31) := [1,4,10,15,23,25,30]
private noncomputable def box266 : List (Fin 31) := [1,4,8,16,24,26,30]
private noncomputable def box267 : List (Fin 31) := [4,6,8,15,20,25,28]
private noncomputable def box268 : List (Fin 31) := [4,7,9,15,20,22,28]
private noncomputable def box269 : List (Fin 31) := [2,4,11,17,21,25,28]
private noncomputable def box270 : List (Fin 31) := [3,7,12,14,19,23,27]
private noncomputable def box271 : List (Fin 31) := [2,5,9,14,22,24,30]
private noncomputable def box272 : List (Fin 31) := [3,6,8,16,21,25,28]
private noncomputable def box273 : List (Fin 31) := [2,5,9,13,21,26,30]
private noncomputable def box274 : List (Fin 31) := [4,7,11,14,17,22,28]
private noncomputable def box275 : List (Fin 31) := [3,8,9,14,20,24,28]
private noncomputable def leaf48 : SignCertificate.Tree 31 := .leaf [(4588,box138),(5797,box90),(961,box8),(186,box251),(3038,box252),(31,box253),(1240,box254),(3100,box9),(372,box255),(992,box256),(3007,box257),(2170,box258),(1178,box259),(2170,box260),(1302,box261),(1085,box262),(124,box263),(434,box264),(434,box265),(744,box266),(93,box267),(496,box268),(558,box269),(1209,box270),(62,box271),(434,box272),(1767,box273),(372,box274),(527,box275),(930,box250)] [] 8897
private theorem checked48 : leaf48.checkCount tally 6 593775 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 30 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box276 : List (Fin 31) := [1,5,13,17,18,25,26]
private noncomputable def box277 : List (Fin 31) := [1,5,13,15,18,22,29]
private noncomputable def box278 : List (Fin 31) := [1,5,13,14,19,21,30]
private noncomputable def box279 : List (Fin 31) := [1,5,12,17,20,22,27]
private noncomputable def box280 : List (Fin 31) := [2,5,13,16,20,23,24]
private noncomputable def box281 : List (Fin 31) := [7,9,10,11,14,19,27]
private noncomputable def box282 : List (Fin 31) := [7,9,10,11,15,19,26]
private noncomputable def box283 : List (Fin 31) := [0,6,8,17,22,24,29]
private noncomputable def box284 : List (Fin 31) := [0,6,9,13,18,28,30]
private noncomputable def box285 : List (Fin 31) := [1,4,11,14,22,25,28]
private noncomputable def box286 : List (Fin 31) := [2,4,8,13,24,25,28]
private noncomputable def box287 : List (Fin 31) := [2,4,10,15,20,24,28]
private noncomputable def box288 : List (Fin 31) := [2,3,10,15,21,25,28]
private noncomputable def box289 : List (Fin 31) := [1,4,11,15,21,24,28]
private noncomputable def leaf49 : SignCertificate.Tree 31 := .leaf [(310,box276),(651,box277),(93,box278),(930,box279),(620,box280),(806,box281),(372,box282),(1178,box283),(558,box284),(93,box285),(248,box286),(186,box287),(434,box288),(1209,box289)] [] 1736
private theorem checked49 : leaf49.checkCount tally 6 593775 mask47 pos47 neg30 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 30 6 pos47 neg30 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf49 thresholdOK eq47 checked49
private theorem ok47 : SignCertificate.Excludes 30 6 pos45 neg30 := SignCertificate.splitExcludes box250 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 30 6 pos43 neg30 := SignCertificate.splitExcludes box227 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 30 6 pos41 neg30 := SignCertificate.splitExcludes box216 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 30 6 pos39 neg30 := SignCertificate.splitExcludes box195 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 30 6 pos37 neg30 := SignCertificate.splitExcludes box183 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 30 6 pos35 neg30 := SignCertificate.splitExcludes box171 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 30 6 pos33 neg30 := SignCertificate.splitExcludes box155 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 30 6 pos31 neg30 := SignCertificate.splitExcludes box143 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 30 6 pos28 neg30 := SignCertificate.splitExcludes box139 (by decide) ok33 ok32
private noncomputable def box290 : List (Fin 31) := [2,3,9,12,20,22,30]
private noncomputable def pos50 := box290 :: pos30
private noncomputable def neg50 := box290 :: neg19
private noncomputable def mask50 : Nat := unionDigits% 31 1 1 mask15 [1,7,9,13,17,22,26] [3,5,7,12,16,24,26] [3,7,10,12,15,21,26] [1,4,11,16,18,22,24] [3,4,9,12,17,21,29] [2,3,5,9,15,29,30] [0,7,12,16,18,24,27] [2,3,9,12,20,22,30]
private theorem cached50 : fullMask 1 box290 ||| mask30 = mask50 := by decide +kernel
private theorem eq50 : fullUnion 1 pos50 = mask50 := (congrArg (fun a => fullMask 1 box290 ||| a) eq30).trans cached50
private noncomputable def box291 : List (Fin 31) := [5,7,10,14,20,26,27]
private noncomputable def box292 : List (Fin 31) := [4,6,8,15,24,26,28]
private noncomputable def box293 : List (Fin 31) := [5,7,10,18,21,24,26]
private noncomputable def box294 : List (Fin 31) := [4,7,10,14,17,26,29]
private noncomputable def box295 : List (Fin 31) := [4,7,11,16,21,25,26]
private noncomputable def box296 : List (Fin 31) := [4,7,14,17,21,24,25]
private noncomputable def box297 : List (Fin 31) := [5,6,10,14,21,24,28]
private noncomputable def box298 : List (Fin 31) := [4,5,10,16,21,24,29]
private noncomputable def leaf51 : SignCertificate.Tree 31 := .leaf [(93,box90),(155,box8),(186,box9),(217,box290),(31,box291),(31,box292),(31,box293),(93,box294),(31,box295),(31,box296),(31,box297),(31,box298)] [] 217
private theorem checked51 : leaf51.checkCount tally 6 593775 mask30 pos30 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 30 6 pos30 neg50 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf51 thresholdOK eq30 checked51
private noncomputable def box299 : List (Fin 31) := [2,4,5,17,20,21,29]
private noncomputable def pos52 := box299 :: pos50
private noncomputable def neg52 := box299 :: neg19
private noncomputable def mask52 := fullMask 1 box299 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box299 ||| a) eq50
private noncomputable def box300 : List (Fin 31) := [3,8,11,13,16,26,30]
private noncomputable def box301 : List (Fin 31) := [7,9,10,12,18,25,28]
private noncomputable def box302 : List (Fin 31) := [2,7,9,12,24,26,30]
private noncomputable def box303 : List (Fin 31) := [3,9,11,12,17,26,30]
private noncomputable def box304 : List (Fin 31) := [3,10,12,15,22,23,26]
private noncomputable def box305 : List (Fin 31) := [3,6,10,15,21,25,28]
private noncomputable def box306 : List (Fin 31) := [4,7,10,15,16,24,30]
private noncomputable def box307 : List (Fin 31) := [3,9,10,15,18,22,30]
private noncomputable def box308 : List (Fin 31) := [3,9,10,15,22,24,27]
private noncomputable def box309 : List (Fin 31) := [3,8,9,11,22,26,30]
private noncomputable def box310 : List (Fin 31) := [7,9,12,14,18,22,26]
private noncomputable def box311 : List (Fin 31) := [7,9,10,15,18,25,26]
private noncomputable def box312 : List (Fin 31) := [1,7,10,15,22,25,30]
private noncomputable def box313 : List (Fin 31) := [3,7,10,13,20,25,29]
private noncomputable def box314 : List (Fin 31) := [5,8,11,12,15,26,30]
private noncomputable def box315 : List (Fin 31) := [6,9,11,12,15,25,30]
private noncomputable def leaf53 : SignCertificate.Tree 31 := .leaf [(186,box300),(1271,box299),(1085,box8),(1085,box9),(93,box301),(403,box302),(31,box303),(248,box304),(124,box305),(31,box306),(31,box307),(217,box308),(62,box309),(217,box310),(93,box311),(434,box312),(31,box313),(31,box314),(93,box315)] [] 1302
private theorem checked53 : leaf53.checkCount tally 6 593775 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 30 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box316 : List (Fin 31) := [2,4,9,12,15,26,30]
private noncomputable def pos54 := box316 :: pos52
private noncomputable def neg54 := box316 :: neg19
private noncomputable def mask54 := fullMask 1 box316 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box316 ||| a) eq52
private noncomputable def box317 : List (Fin 31) := [2,7,11,16,20,25,28]
private noncomputable def box318 : List (Fin 31) := [1,7,9,18,21,25,30]
private noncomputable def box319 : List (Fin 31) := [1,6,10,17,21,25,30]
private noncomputable def box320 : List (Fin 31) := [4,8,10,15,19,22,28]
private noncomputable def box321 : List (Fin 31) := [3,6,7,20,24,25,29]
private noncomputable def box322 : List (Fin 31) := [3,6,8,16,22,25,29]
private noncomputable def box323 : List (Fin 31) := [5,7,10,18,21,23,26]
private noncomputable def box324 : List (Fin 31) := [3,8,13,17,21,24,25]
private noncomputable def box325 : List (Fin 31) := [3,7,12,14,21,23,28]
private noncomputable def box326 : List (Fin 31) := [3,5,7,17,24,25,30]
private noncomputable def box327 : List (Fin 31) := [3,7,10,16,20,24,28]
private noncomputable def box328 : List (Fin 31) := [3,6,10,18,21,25,27]
private noncomputable def box329 : List (Fin 31) := [3,7,13,17,21,22,27]
private noncomputable def box330 : List (Fin 31) := [4,7,13,18,21,23,25]
private noncomputable def box331 : List (Fin 31) := [5,6,14,19,21,23,25]
private noncomputable def box332 : List (Fin 31) := [2,6,10,15,21,25,29]
private noncomputable def box333 : List (Fin 31) := [5,7,13,18,21,22,25]
private noncomputable def box334 : List (Fin 31) := [6,7,9,14,21,23,28]
private noncomputable def box335 : List (Fin 31) := [6,7,13,17,19,23,25]
private noncomputable def leaf55 : SignCertificate.Tree 31 := .leaf [(279,box317),(527,box318),(12989,box9),(310,box319),(2604,box174),(279,box320),(17267,box316),(7812,box8),(651,box321),(1643,box322),(1178,box323),(12648,box90),(930,box324),(713,box325),(341,box326),(8711,box327),(4464,box328),(992,box329),(899,box330),(1395,box331),(899,box332),(2883,box333),(651,box334),(620,box335)] [] 18445
private theorem checked55 : leaf55.checkCount tally 6 593775 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 30 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box336 : List (Fin 31) := [3,5,7,10,20,23,29]
private noncomputable def pos56 := box336 :: pos54
private noncomputable def neg56 := box336 :: neg19
private noncomputable def mask56 := fullMask 1 box336 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box336 ||| a) eq54
private noncomputable def box337 : List (Fin 31) := [3,4,13,17,21,26,28]
private noncomputable def box338 : List (Fin 31) := [1,4,11,17,22,26,30]
private noncomputable def box339 : List (Fin 31) := [2,4,10,17,22,25,30]
private noncomputable def box340 : List (Fin 31) := [7,9,13,14,17,21,26]
private noncomputable def box341 : List (Fin 31) := [2,9,12,15,18,21,30]
private noncomputable def box342 : List (Fin 31) := [4,9,14,15,17,21,27]
private noncomputable def box343 : List (Fin 31) := [2,8,13,15,21,22,28]
private noncomputable def box344 : List (Fin 31) := [2,6,14,15,17,25,30]
private noncomputable def box345 : List (Fin 31) := [2,9,13,15,17,26,28]
private noncomputable def box346 : List (Fin 31) := [2,7,12,16,22,24,27]
private noncomputable def box347 : List (Fin 31) := [2,6,11,17,22,25,27]
private noncomputable def box348 : List (Fin 31) := [3,8,12,17,21,22,26]
private noncomputable def box349 : List (Fin 31) := [2,9,12,16,21,25,26]
private noncomputable def box350 : List (Fin 31) := [4,8,12,15,19,22,26]
private noncomputable def box351 : List (Fin 31) := [4,6,9,14,17,25,30]
private noncomputable def box352 : List (Fin 31) := [2,6,9,15,21,24,30]
private noncomputable def box353 : List (Fin 31) := [2,6,9,14,20,26,30]
private noncomputable def leaf57 : SignCertificate.Tree 31 := .leaf [(12524,box336),(1364,box90),(10509,box8),(10416,box9),(1178,box337),(5487,box338),(1364,box339),(93,box340),(3472,box341),(2387,box342),(1364,box343),(217,box344),(837,box345),(744,box346),(341,box347),(186,box348),(2635,box349),(3038,box350),(434,box351),(2573,box352),(341,box353)] [] 13888
private theorem checked57 : leaf57.checkCount tally 6 593775 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 30 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box354 : List (Fin 31) := [2,5,8,14,21,24,26]
private noncomputable def pos58 := box354 :: pos56
private noncomputable def neg58 := box354 :: neg19
private noncomputable def mask58 := fullMask 1 box354 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box354 ||| a) eq56
private noncomputable def box355 : List (Fin 31) := [3,7,9,13,19,25,30]
private noncomputable def box356 : List (Fin 31) := [1,4,10,15,22,28,30]
private noncomputable def box357 : List (Fin 31) := [3,7,10,12,17,28,30]
private noncomputable def box358 : List (Fin 31) := [3,10,12,15,18,22,27]
private noncomputable def box359 : List (Fin 31) := [3,7,10,15,20,22,29]
private noncomputable def box360 : List (Fin 31) := [3,7,12,16,18,20,30]
private noncomputable def box361 : List (Fin 31) := [4,7,10,13,17,23,30]
private noncomputable def box362 : List (Fin 31) := [4,7,10,12,19,23,30]
private noncomputable def box363 : List (Fin 31) := [4,6,9,12,20,27,29]
private noncomputable def box364 : List (Fin 31) := [3,4,12,17,20,25,29]
private noncomputable def leaf59 : SignCertificate.Tree 31 := .leaf [(217,box354),(93,box90),(124,box8),(155,box9),(31,box355),(62,box356),(31,box357),(31,box358),(31,box359),(31,box360),(31,box361),(31,box362),(31,box363),(62,box364)] [] 217
private theorem checked59 : leaf59.checkCount tally 6 593775 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 30 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box365 : List (Fin 31) := [1,3,5,14,22,27,30]
private noncomputable def pos60 := box365 :: pos58
private noncomputable def neg60 := box365 :: neg19
private noncomputable def mask60 := fullMask 1 box365 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box365 ||| a) eq58
private noncomputable def box366 : List (Fin 31) := [4,8,9,18,21,23,26]
private noncomputable def box367 : List (Fin 31) := [4,7,10,15,20,25,26]
private noncomputable def box368 : List (Fin 31) := [2,9,12,15,21,25,26]
private noncomputable def box369 : List (Fin 31) := [3,9,10,15,21,25,26]
private noncomputable def box370 : List (Fin 31) := [4,8,10,12,18,24,29]
private noncomputable def box371 : List (Fin 31) := [2,6,9,17,20,25,29]
private noncomputable def box372 : List (Fin 31) := [2,7,9,13,21,25,30]
private noncomputable def box373 : List (Fin 31) := [4,8,12,16,18,21,26]
private noncomputable def box374 : List (Fin 31) := [2,8,12,15,17,23,29]
private noncomputable def box375 : List (Fin 31) := [4,8,10,13,17,23,29]
private noncomputable def box376 : List (Fin 31) := [2,7,10,15,20,24,29]
private noncomputable def box377 : List (Fin 31) := [4,7,10,13,17,24,29]
private noncomputable def box378 : List (Fin 31) := [6,9,12,13,18,21,26]
private noncomputable def box379 : List (Fin 31) := [3,7,10,15,20,23,28]
private noncomputable def box380 : List (Fin 31) := [2,9,12,17,20,23,26]
private noncomputable def box381 : List (Fin 31) := [4,8,11,15,19,24,25]
private noncomputable def box382 : List (Fin 31) := [4,9,11,13,18,21,28]
private noncomputable def box383 : List (Fin 31) := [4,10,12,16,18,21,25]
private noncomputable def leaf61 : SignCertificate.Tree 31 := .leaf [(310,box90),(372,box9),(713,box8),(775,box365),(31,box366),(279,box367),(62,box368),(62,box369),(62,box370),(217,box371),(310,box372),(310,box373),(155,box374),(93,box375),(155,box376),(93,box377),(155,box378),(248,box379),(186,box380),(62,box381),(62,box382),(93,box383)] [] 1085
private theorem checked61 : leaf61.checkCount tally 6 593775 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 30 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box384 : List (Fin 31) := [2,3,10,16,20,25,30]
private noncomputable def pos62 := box384 :: pos60
private noncomputable def neg62 := box384 :: neg19
private noncomputable def mask62 := fullMask 1 box384 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box384 ||| a) eq60
private noncomputable def box385 : List (Fin 31) := [4,7,8,15,21,23,28]
private noncomputable def box386 : List (Fin 31) := [3,6,12,15,21,24,26]
private noncomputable def box387 : List (Fin 31) := [4,7,10,15,20,23,26]
private noncomputable def box388 : List (Fin 31) := [2,7,9,15,20,24,29]
private noncomputable def box389 : List (Fin 31) := [3,6,9,15,20,25,28]
private noncomputable def box390 : List (Fin 31) := [5,7,9,12,18,25,28]
private noncomputable def box391 : List (Fin 31) := [4,8,12,14,17,22,26]
private noncomputable def box392 : List (Fin 31) := [4,7,9,15,18,21,29]
private noncomputable def box393 : List (Fin 31) := [4,8,12,13,19,22,26]
private noncomputable def box394 : List (Fin 31) := [1,4,10,15,23,26,30]
private noncomputable def box395 : List (Fin 31) := [2,6,9,12,22,26,30]
private noncomputable def box396 : List (Fin 31) := [4,6,9,12,17,25,30]
private noncomputable def box397 : List (Fin 31) := [2,5,11,17,21,26,27]
private noncomputable def box398 : List (Fin 31) := [4,7,10,13,17,24,28]
private noncomputable def box399 : List (Fin 31) := [2,6,12,13,21,26,28]
private noncomputable def box400 : List (Fin 31) := [1,5,9,16,21,26,30]
private noncomputable def box401 : List (Fin 31) := [4,6,9,14,21,23,28]
private noncomputable def box402 : List (Fin 31) := [4,7,11,15,18,21,27]
private noncomputable def box403 : List (Fin 31) := [4,7,12,14,18,21,27]
private noncomputable def box404 : List (Fin 31) := [4,7,8,12,22,26,28]
private noncomputable def box405 : List (Fin 31) := [4,7,10,12,21,25,27]
private noncomputable def leaf63 : SignCertificate.Tree 31 := .leaf [(93,box385),(403,box8),(1116,box9),(403,box386),(62,box387),(403,box388),(279,box389),(155,box390),(837,box384),(124,box391),(62,box392),(62,box393),(1054,box90),(186,box394),(155,box395),(62,box396),(31,box397),(248,box398),(93,box399),(279,box400),(124,box401),(31,box402),(155,box403),(124,box404),(186,box405)] [] 1519
private theorem checked63 : leaf63.checkCount tally 6 593775 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 30 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box406 : List (Fin 31) := [1,7,15,16,19,21,27]
private noncomputable def box407 : List (Fin 31) := [2,7,12,14,18,25,26]
private noncomputable def box408 : List (Fin 31) := [2,4,6,16,21,29,30]
private noncomputable def box409 : List (Fin 31) := [6,8,10,11,14,20,28]
private noncomputable def box410 : List (Fin 31) := [3,10,11,13,17,20,26]
private noncomputable def box411 : List (Fin 31) := [0,3,11,16,24,27,30]
private noncomputable def box412 : List (Fin 31) := [0,3,11,19,22,26,30]
private noncomputable def box413 : List (Fin 31) := [2,3,11,16,23,27,28]
private noncomputable def box414 : List (Fin 31) := [4,8,9,13,15,23,27]
private noncomputable def box415 : List (Fin 31) := [4,8,9,14,18,23,24]
private noncomputable def box416 : List (Fin 31) := [1,6,10,15,19,24,29]
private noncomputable def box417 : List (Fin 31) := [1,6,10,16,21,22,29]
private noncomputable def box418 : List (Fin 31) := [0,5,14,19,21,24,28]
private noncomputable def box419 : List (Fin 31) := [1,5,13,15,20,24,28]
private noncomputable def box420 : List (Fin 31) := [3,5,9,13,21,25,28]
private noncomputable def leaf64 : SignCertificate.Tree 31 := .leaf [(372,box406),(2976,box407),(1054,box408),(868,box409),(434,box410),(248,box411),(1178,box412),(868,box413),(1829,box414),(1457,box415),(1984,box416),(1147,box417),(713,box418),(186,box9),(837,box419),(1054,box420),(2015,box90)] [] 4340
private theorem checked64 : leaf64.checkCount tally 6 593775 mask62 pos62 neg19 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 30 6 pos62 neg19 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf64 thresholdOK eq62 checked64
private theorem ok62 : SignCertificate.Excludes 30 6 pos60 neg19 := SignCertificate.splitExcludes box384 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 30 6 pos58 neg19 := SignCertificate.splitExcludes box365 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 30 6 pos56 neg19 := SignCertificate.splitExcludes box354 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 30 6 pos54 neg19 := SignCertificate.splitExcludes box336 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 30 6 pos52 neg19 := SignCertificate.splitExcludes box316 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 30 6 pos50 neg19 := SignCertificate.splitExcludes box299 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 30 6 pos30 neg19 := SignCertificate.splitExcludes box290 (by decide) ok52 ok51
private theorem ok30 : SignCertificate.Excludes 30 6 pos28 neg19 := SignCertificate.splitExcludes box138 (by decide) ok50 ok31
private theorem ok28 : SignCertificate.Excludes 30 6 pos26 neg19 := SignCertificate.splitExcludes box125 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 30 6 pos24 neg19 := SignCertificate.splitExcludes box119 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 30 6 pos22 neg19 := SignCertificate.splitExcludes box107 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 30 6 pos20 neg19 := SignCertificate.splitExcludes box98 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 30 6 pos17 neg19 := SignCertificate.splitExcludes box91 (by decide) ok22 ok21
private noncomputable def box421 : List (Fin 31) := [1,4,5,7,22,26,30]
private noncomputable def pos65 := box421 :: pos19
private noncomputable def neg65 := box421 :: neg0
private noncomputable def mask65 := fullMask 1 box421 ||| mask19
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box421 ||| a) eq19
private noncomputable def box422 : List (Fin 31) := [7,10,12,15,19,23,25]
private noncomputable def box423 : List (Fin 31) := [3,9,12,14,19,21,30]
private noncomputable def box424 : List (Fin 31) := [6,9,14,15,20,21,26]
private noncomputable def box425 : List (Fin 31) := [8,10,15,16,19,20,26]
private noncomputable def box426 : List (Fin 31) := [6,9,12,15,17,20,29]
private noncomputable def box427 : List (Fin 31) := [3,8,11,15,17,25,29]
private noncomputable def box428 : List (Fin 31) := [4,9,13,15,17,21,29]
private noncomputable def box429 : List (Fin 31) := [3,8,10,15,18,25,29]
private noncomputable def box430 : List (Fin 31) := [8,11,12,17,20,21,25]
private noncomputable def box431 : List (Fin 31) := [5,9,12,15,19,21,27]
private noncomputable def box432 : List (Fin 31) := [3,10,12,15,21,25,26]
private noncomputable def box433 : List (Fin 31) := [3,10,14,17,21,24,25]
private noncomputable def box434 : List (Fin 31) := [3,8,12,17,20,21,29]
private noncomputable def box435 : List (Fin 31) := [2,10,12,14,19,25,29]
private noncomputable def box436 : List (Fin 31) := [6,10,12,16,20,22,25]
private noncomputable def box437 : List (Fin 31) := [2,8,10,16,20,25,29]
private noncomputable def box438 : List (Fin 31) := [3,8,10,15,21,24,28]
private noncomputable def box439 : List (Fin 31) := [2,9,12,15,20,25,28]
private noncomputable def leaf66 : SignCertificate.Tree 31 := .leaf [(1860,box421),(1581,box8),(1860,box9),(93,box422),(93,box423),(31,box424),(31,box425),(248,box426),(217,box427),(93,box428),(155,box429),(155,box430),(93,box431),(31,box432),(403,box433),(837,box434),(155,box435),(93,box436),(248,box437),(217,box438),(155,box439)] [] 1953
private theorem checked66 : leaf66.checkCount tally 6 593775 mask19 pos19 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 30 6 pos19 neg65 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf66 thresholdOK eq19 checked66
private noncomputable def box440 : List (Fin 31) := [0,9,12,14,21,23,26]
private noncomputable def pos67 := box440 :: pos65
private noncomputable def neg67 := box440 :: neg0
private noncomputable def mask67 := fullMask 1 box440 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box440 ||| a) eq65
private noncomputable def box441 : List (Fin 31) := [2,5,7,10,20,25,27]
private noncomputable def pos68 := box441 :: pos65
private noncomputable def neg68 := box441 :: neg67
private noncomputable def mask68 := fullMask 1 box441 ||| mask65
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box441 ||| a) eq65
private noncomputable def box442 : List (Fin 31) := [3,4,11,16,21,26,30]
private noncomputable def box443 : List (Fin 31) := [4,7,11,15,17,22,30]
private noncomputable def box444 : List (Fin 31) := [3,9,14,15,17,21,30]
private noncomputable def box445 : List (Fin 31) := [3,4,9,17,21,28,30]
private noncomputable def box446 : List (Fin 31) := [3,8,13,15,18,22,29]
private noncomputable def box447 : List (Fin 31) := [4,8,14,18,19,22,26]
private noncomputable def leaf69 : SignCertificate.Tree 31 := .leaf [(217,box441),(124,box9),(93,box442),(217,box8),(93,box440),(62,box443),(31,box444),(31,box445),(62,box446),(31,box447)] [] 217
private theorem checked69 : leaf69.checkCount tally 6 593775 mask65 pos65 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 30 6 pos65 neg68 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf69 thresholdOK eq65 checked69
private noncomputable def box448 : List (Fin 31) := [3,5,7,13,18,20,29]
private noncomputable def pos70 := box448 :: pos68
private noncomputable def neg70 := box448 :: neg67
private noncomputable def mask70 := fullMask 1 box448 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box448 ||| a) eq68
private noncomputable def box449 : List (Fin 31) := [2,8,10,16,23,25,28]
private noncomputable def box450 : List (Fin 31) := [2,8,11,17,23,25,27]
private noncomputable def box451 : List (Fin 31) := [2,4,10,17,22,27,30]
private noncomputable def box452 : List (Fin 31) := [4,8,10,14,16,24,30]
private noncomputable def leaf71 : SignCertificate.Tree 31 := .leaf [(248,box448),(62,box9),(217,box440),(31,box449),(31,box450),(186,box8),(124,box451),(62,box452)] [] 217
private theorem checked71 : leaf71.checkCount tally 6 593775 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 30 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box453 : List (Fin 31) := [2,5,8,15,20,22,25]
private noncomputable def pos72 := box453 :: pos70
private noncomputable def neg72 := box453 :: neg67
private noncomputable def mask72 := fullMask 1 box453 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box453 ||| a) eq70
private noncomputable def box454 : List (Fin 31) := [4,8,10,13,18,23,30]
private noncomputable def box455 : List (Fin 31) := [3,4,10,17,22,27,29]
private noncomputable def box456 : List (Fin 31) := [1,4,10,17,23,29,30]
private noncomputable def box457 : List (Fin 31) := [4,7,10,12,17,27,30]
private noncomputable def box458 : List (Fin 31) := [3,7,11,14,18,25,29]
private noncomputable def box459 : List (Fin 31) := [3,7,10,12,19,26,30]
private noncomputable def box460 : List (Fin 31) := [3,4,12,17,19,26,30]
private noncomputable def box461 : List (Fin 31) := [3,4,10,14,21,29,30]
private noncomputable def box462 : List (Fin 31) := [3,8,12,13,18,25,29]
private noncomputable def box463 : List (Fin 31) := [3,7,12,13,19,25,29]
private noncomputable def box464 : List (Fin 31) := [4,7,9,13,18,25,30]
private noncomputable def leaf73 : SignCertificate.Tree 31 := .leaf [(1023,box453),(31,box454),(1116,box8),(62,box455),(62,box456),(248,box457),(558,box9),(31,box458),(62,box459),(93,box460),(279,box461),(155,box462),(31,box463),(93,box464)] [] 868
private theorem checked73 : leaf73.checkCount tally 6 593775 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 30 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box465 : List (Fin 31) := [1,6,11,15,17,20,24]
private noncomputable def pos74 := box465 :: pos72
private noncomputable def neg74 := box465 :: neg67
private noncomputable def mask74 := fullMask 1 box465 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box465 ||| a) eq72
private noncomputable def box466 : List (Fin 31) := [5,7,9,10,22,29,30]
private noncomputable def box467 : List (Fin 31) := [5,7,8,12,22,25,30]
private noncomputable def box468 : List (Fin 31) := [3,5,10,12,22,28,30]
private noncomputable def box469 : List (Fin 31) := [3,5,9,14,24,28,29]
private noncomputable def box470 : List (Fin 31) := [2,4,8,20,23,27,30]
private noncomputable def box471 : List (Fin 31) := [2,4,8,16,26,28,30]
private noncomputable def box472 : List (Fin 31) := [2,4,10,16,21,28,30]
private noncomputable def box473 : List (Fin 31) := [4,5,10,14,22,26,29]
private noncomputable def box474 : List (Fin 31) := [3,5,10,18,22,26,28]
private noncomputable def box475 : List (Fin 31) := [4,5,9,16,23,25,29]
private noncomputable def box476 : List (Fin 31) := [3,4,10,19,22,26,29]
private noncomputable def box477 : List (Fin 31) := [4,7,9,12,20,27,29]
private noncomputable def box478 : List (Fin 31) := [3,7,9,13,19,26,30]
private noncomputable def box479 : List (Fin 31) := [3,5,9,13,21,28,30]
private noncomputable def box480 : List (Fin 31) := [4,7,9,13,23,26,28]
private noncomputable def box481 : List (Fin 31) := [2,5,8,20,25,27,29]
private noncomputable def box482 : List (Fin 31) := [2,5,9,19,22,27,29]
private noncomputable def box483 : List (Fin 31) := [2,7,9,16,23,25,29]
private noncomputable def leaf75 : SignCertificate.Tree 31 := .leaf [(4340,box9),(899,box8),(8432,box465),(341,box466),(806,box467),(1054,box468),(713,box469),(62,box470),(558,box471),(1829,box472),(186,box473),(589,box474),(713,box475),(2294,box476),(341,box477),(1302,box478),(341,box479),(310,box480),(527,box481),(1023,box482),(155,box483),(1054,box440)] [] 6293
private theorem checked75 : leaf75.checkCount tally 6 593775 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 30 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box484 : List (Fin 31) := [0,3,8,14,22,24,30]
private noncomputable def pos76 := box484 :: pos74
private noncomputable def neg76 := box484 :: neg67
private noncomputable def mask76 : Nat := unionDigits% 31 1 1 mask15 [1,7,9,13,17,22,26] [0,5,11,17,19,22,29] [1,4,5,7,22,26,30] [2,5,7,10,20,25,27] [3,5,7,13,18,20,29] [2,5,8,15,20,22,25] [1,6,11,15,17,20,24] [0,3,8,14,22,24,30]
private theorem cached76 : fullMask 1 box484 ||| mask74 = mask76 := by decide +kernel
private theorem eq76 : fullUnion 1 pos76 = mask76 := (congrArg (fun a => fullMask 1 box484 ||| a) eq74).trans cached76
private noncomputable def box485 : List (Fin 31) := [4,7,9,12,17,18,29]
private noncomputable def pos77 := box485 :: pos74
private noncomputable def neg77 := box485 :: neg76
private noncomputable def mask77 : Nat := unionDigits% 31 1 1 mask15 [1,7,9,13,17,22,26] [0,5,11,17,19,22,29] [1,4,5,7,22,26,30] [2,5,7,10,20,25,27] [3,5,7,13,18,20,29] [2,5,8,15,20,22,25] [1,6,11,15,17,20,24] [4,7,9,12,17,18,29]
private theorem cached77 : fullMask 1 box485 ||| mask74 = mask77 := by decide +kernel
private theorem eq77 : fullUnion 1 pos77 = mask77 := (congrArg (fun a => fullMask 1 box485 ||| a) eq74).trans cached77
private noncomputable def box486 : List (Fin 31) := [2,5,14,19,20,27,28]
private noncomputable def box487 : List (Fin 31) := [5,6,10,16,20,26,27]
private noncomputable def box488 : List (Fin 31) := [4,5,12,17,21,26,27]
private noncomputable def box489 : List (Fin 31) := [4,5,11,20,21,26,27]
private noncomputable def box490 : List (Fin 31) := [4,7,13,18,20,21,27]
private noncomputable def box491 : List (Fin 31) := [2,5,10,19,23,25,29]
private noncomputable def leaf78 : SignCertificate.Tree 31 := .leaf [(217,box484),(186,box485),(31,box486),(186,box8),(31,box487),(62,box9),(124,box440),(31,box488),(31,box489),(31,box490),(31,box491)] [] 217
private theorem checked78 : leaf78.checkCount tally 6 593775 mask74 pos74 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 30 6 pos74 neg77 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf78 thresholdOK eq74 checked78
private noncomputable def box492 : List (Fin 31) := [2,4,7,13,20,27,29]
private noncomputable def pos79 := box492 :: pos77
private noncomputable def neg79 := box492 :: neg76
private noncomputable def mask79 := fullMask 1 box492 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box492 ||| a) eq77
private noncomputable def box493 : List (Fin 31) := [5,10,12,15,17,20,28]
private noncomputable def box494 : List (Fin 31) := [5,10,13,16,18,21,25]
private noncomputable def box495 : List (Fin 31) := [6,9,12,15,18,21,26]
private noncomputable def box496 : List (Fin 31) := [5,8,12,16,17,23,26]
private noncomputable def box497 : List (Fin 31) := [5,7,11,15,18,23,27]
private noncomputable def box498 : List (Fin 31) := [3,7,10,17,20,23,28]
private noncomputable def box499 : List (Fin 31) := [3,5,10,16,19,26,29]
private noncomputable def box500 : List (Fin 31) := [3,9,10,15,18,24,28]
private noncomputable def box501 : List (Fin 31) := [3,10,12,17,18,23,26]
private noncomputable def box502 : List (Fin 31) := [5,6,10,17,21,23,27]
private noncomputable def box503 : List (Fin 31) := [5,8,10,18,20,21,27]
private noncomputable def box504 : List (Fin 31) := [5,10,11,14,18,23,26]
private noncomputable def box505 : List (Fin 31) := [5,9,10,15,20,23,26]
private noncomputable def box506 : List (Fin 31) := [5,8,10,14,17,21,30]
private noncomputable def box507 : List (Fin 31) := [5,7,10,15,18,21,30]
private noncomputable def box508 : List (Fin 31) := [4,8,12,15,18,21,28]
private noncomputable def box509 : List (Fin 31) := [4,8,10,15,18,22,29]
private noncomputable def box510 : List (Fin 31) := [5,9,12,17,19,21,25]
private noncomputable def box511 : List (Fin 31) := [4,9,10,17,19,22,27]
private noncomputable def leaf80 : SignCertificate.Tree 31 := .leaf [(12617,box484),(1023,box493),(14105,box8),(12493,box492),(3379,box494),(1271,box495),(4061,box496),(5983,box440),(465,box497),(124,box498),(372,box499),(31,box500),(2263,box501),(31,box502),(1147,box503),(837,box504),(620,box505),(465,box506),(2325,box507),(1023,box9),(124,box508),(2542,box509),(682,box510),(248,box511)] [] 15407
private theorem checked80 : leaf80.checkCount tally 6 593775 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 30 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box512 : List (Fin 31) := [2,5,12,15,18,23,29]
private noncomputable def pos81 := box512 :: pos79
private noncomputable def neg81 := box512 :: neg76
private noncomputable def mask81 := fullMask 1 box512 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box512 ||| a) eq79
private noncomputable def box513 : List (Fin 31) := [6,7,10,16,19,21,27]
private noncomputable def box514 : List (Fin 31) := [4,8,12,13,19,21,28]
private noncomputable def box515 : List (Fin 31) := [4,7,10,13,18,25,28]
private noncomputable def box516 : List (Fin 31) := [4,7,9,13,18,26,29]
private noncomputable def box517 : List (Fin 31) := [4,9,10,13,20,23,27]
private noncomputable def box518 : List (Fin 31) := [4,7,11,16,20,21,27]
private noncomputable def box519 : List (Fin 31) := [2,6,10,17,21,23,29]
private noncomputable def box520 : List (Fin 31) := [5,7,12,13,17,25,27]
private noncomputable def box521 : List (Fin 31) := [2,5,10,17,20,26,29]
private noncomputable def box522 : List (Fin 31) := [5,9,11,15,17,21,26]
private noncomputable def box523 : List (Fin 31) := [4,7,12,17,20,21,26]
private noncomputable def box524 : List (Fin 31) := [2,9,10,15,20,26,27]
private noncomputable def leaf82 : SignCertificate.Tree 31 := .leaf [(155,box8),(62,box9),(217,box484),(31,box513),(31,box514),(31,box515),(31,box516),(31,box517),(31,box518),(31,box519),(93,box512),(31,box520),(62,box521),(31,box522),(62,box523),(31,box524)] [] 217
private theorem checked82 : leaf82.checkCount tally 6 593775 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 30 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box525 : List (Fin 31) := [5,8,10,12,18,21,27]
private noncomputable def box526 : List (Fin 31) := [4,9,11,12,16,21,29]
private noncomputable def box527 : List (Fin 31) := [2,6,9,18,20,24,28]
private noncomputable def box528 : List (Fin 31) := [4,7,11,14,17,23,26]
private noncomputable def box529 : List (Fin 31) := [2,5,7,18,23,25,29]
private noncomputable def box530 : List (Fin 31) := [2,7,14,15,20,23,26]
private noncomputable def box531 : List (Fin 31) := [2,7,11,17,20,23,26]
private noncomputable def box532 : List (Fin 31) := [1,4,12,17,20,27,29]
private noncomputable def box533 : List (Fin 31) := [1,5,12,17,19,27,29]
private noncomputable def leaf83 : SignCertificate.Tree 31 := .leaf [(124,box525),(93,box526),(93,box527),(217,box484),(93,box528),(31,box529),(62,box530),(31,box531),(31,box532),(62,box533),(124,box8)] [] 217
private theorem checked83 : leaf83.checkCount tally 6 593775 mask81 pos81 neg76 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 30 6 pos81 neg76 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf83 thresholdOK eq81 checked83
private theorem ok81 : SignCertificate.Excludes 30 6 pos79 neg76 := SignCertificate.splitExcludes box512 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 30 6 pos77 neg76 := SignCertificate.splitExcludes box492 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 30 6 pos74 neg76 := SignCertificate.splitExcludes box485 (by decide) ok79 ok78
private noncomputable def box534 : List (Fin 31) := [3,5,7,9,15,25,30]
private noncomputable def pos84 := box534 :: pos76
private noncomputable def neg84 := box534 :: neg67
private noncomputable def mask84 := fullMask 1 box534 ||| mask76
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box534 ||| a) eq76
private noncomputable def box535 : List (Fin 31) := [2,6,16,18,21,22,29]
private noncomputable def box536 : List (Fin 31) := [2,10,12,16,21,22,28]
private noncomputable def box537 : List (Fin 31) := [2,4,13,18,20,27,29]
private noncomputable def box538 : List (Fin 31) := [4,8,11,16,21,22,26]
private noncomputable def box539 : List (Fin 31) := [4,8,10,17,20,22,27]
private noncomputable def box540 : List (Fin 31) := [4,8,13,17,20,22,25]
private noncomputable def box541 : List (Fin 31) := [2,7,15,16,20,22,29]
private noncomputable def leaf85 : SignCertificate.Tree 31 := .leaf [(62,box9),(217,box8),(31,box535),(31,box536),(217,box534),(124,box537),(31,box538),(155,box440),(31,box539),(31,box540),(31,box541)] [] 217
private theorem checked85 : leaf85.checkCount tally 6 593775 mask76 pos76 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 30 6 pos76 neg84 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf85 thresholdOK eq76 checked85
private noncomputable def box542 : List (Fin 31) := [1,3,4,15,20,27,30]
private noncomputable def pos86 := box542 :: pos84
private noncomputable def neg86 := box542 :: neg67
private noncomputable def mask86 := fullMask 1 box542 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box542 ||| a) eq84
private noncomputable def box543 : List (Fin 31) := [5,7,10,13,17,22,30]
private noncomputable def box544 : List (Fin 31) := [5,8,10,17,20,24,25]
private noncomputable def box545 : List (Fin 31) := [5,8,12,16,18,23,25]
private noncomputable def box546 : List (Fin 31) := [5,7,8,13,22,25,29]
private noncomputable def box547 : List (Fin 31) := [5,8,10,13,18,22,29]
private noncomputable def box548 : List (Fin 31) := [5,7,10,16,19,25,26]
private noncomputable def box549 : List (Fin 31) := [5,7,10,15,20,25,26]
private noncomputable def box550 : List (Fin 31) := [3,7,10,16,20,22,29]
private noncomputable def box551 : List (Fin 31) := [5,7,9,13,18,25,29]
private noncomputable def box552 : List (Fin 31) := [2,7,11,16,18,25,29]
private noncomputable def box553 : List (Fin 31) := [2,7,10,14,22,25,29]
private noncomputable def box554 : List (Fin 31) := [6,8,10,13,17,22,29]
private noncomputable def box555 : List (Fin 31) := [7,9,12,16,17,22,25]
private noncomputable def box556 : List (Fin 31) := [2,8,13,17,21,24,26]
private noncomputable def box557 : List (Fin 31) := [6,8,12,16,18,22,25]
private noncomputable def leaf87 : SignCertificate.Tree 31 := .leaf [(403,box542),(310,box440),(93,box9),(372,box8),(31,box543),(31,box544),(31,box545),(31,box546),(155,box547),(62,box548),(31,box549),(62,box550),(62,box551),(62,box552),(31,box553),(31,box554),(62,box555),(31,box556),(31,box557)] [] 434
private theorem checked87 : leaf87.checkCount tally 6 593775 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 30 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box558 : List (Fin 31) := [3,5,10,12,15,22,27]
private noncomputable def pos88 := box558 :: pos86
private noncomputable def neg88 := box558 :: neg67
private noncomputable def mask88 := fullMask 1 box558 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box558 ||| a) eq86
private noncomputable def box559 : List (Fin 31) := [2,7,8,18,21,26,29]
private noncomputable def box560 : List (Fin 31) := [2,4,16,18,20,25,29]
private noncomputable def box561 : List (Fin 31) := [3,4,9,17,21,26,30]
private noncomputable def box562 : List (Fin 31) := [2,4,9,20,23,25,30]
private noncomputable def box563 : List (Fin 31) := [2,6,8,18,21,25,30]
private noncomputable def box564 : List (Fin 31) := [4,7,14,15,20,24,25]
private noncomputable def box565 : List (Fin 31) := [2,6,9,16,19,26,30]
private noncomputable def leaf89 : SignCertificate.Tree 31 := .leaf [(31,box559),(217,box558),(248,box8),(62,box440),(124,box9),(31,box560),(62,box561),(31,box562),(62,box563),(31,box564),(62,box565)] [] 217
private theorem checked89 : leaf89.checkCount tally 6 593775 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 30 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box566 : List (Fin 31) := [4,7,9,12,17,20,26]
private noncomputable def pos90 := box566 :: pos88
private noncomputable def neg90 := box566 :: neg67
private noncomputable def mask90 := fullMask 1 box566 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box566 ||| a) eq88
private noncomputable def box567 : List (Fin 31) := [2,6,12,15,21,25,28]
private noncomputable def box568 : List (Fin 31) := [3,7,10,17,21,22,28]
private noncomputable def box569 : List (Fin 31) := [2,3,14,16,22,26,30]
private noncomputable def box570 : List (Fin 31) := [2,3,9,18,23,28,30]
private noncomputable def box571 : List (Fin 31) := [2,5,8,20,22,25,30]
private noncomputable def box572 : List (Fin 31) := [2,3,10,19,22,27,30]
private noncomputable def box573 : List (Fin 31) := [3,5,10,14,24,25,29]
private noncomputable def box574 : List (Fin 31) := [3,5,10,15,22,25,29]
private noncomputable def box575 : List (Fin 31) := [2,5,10,15,21,25,30]
private noncomputable def box576 : List (Fin 31) := [2,5,11,15,20,28,29]
private noncomputable def box577 : List (Fin 31) := [3,4,15,18,21,23,29]
private noncomputable def box578 : List (Fin 31) := [1,3,15,20,22,28,29]
private noncomputable def box579 : List (Fin 31) := [1,3,12,19,21,29,30]
private noncomputable def leaf91 : SignCertificate.Tree 31 := .leaf [(31,box567),(31,box568),(403,box566),(372,box9),(403,box8),(31,box569),(31,box570),(62,box571),(62,box572),(31,box573),(124,box574),(186,box575),(31,box576),(31,box577),(31,box578),(62,box579)] [] 434
private theorem checked91 : leaf91.checkCount tally 6 593775 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 30 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box580 : List (Fin 31) := [1,6,10,15,20,23,25]
private noncomputable def pos92 := box580 :: pos90
private noncomputable def neg92 := box580 :: neg67
private noncomputable def mask92 := fullMask 1 box580 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box580 ||| a) eq90
private noncomputable def box581 : List (Fin 31) := [4,7,12,16,19,22,26]
private noncomputable def box582 : List (Fin 31) := [4,8,11,13,17,22,29]
private noncomputable def box583 : List (Fin 31) := [2,5,9,17,22,25,29]
private noncomputable def box584 : List (Fin 31) := [2,5,9,16,21,26,29]
private noncomputable def box585 : List (Fin 31) := [4,7,12,14,18,21,29]
private noncomputable def box586 : List (Fin 31) := [3,9,12,13,17,21,30]
private noncomputable def box587 : List (Fin 31) := [3,6,12,17,19,21,29]
private noncomputable def box588 : List (Fin 31) := [3,8,12,14,18,22,28]
private noncomputable def box589 : List (Fin 31) := [3,5,9,12,21,27,30]
private noncomputable def box590 : List (Fin 31) := [3,5,9,13,22,27,29]
private noncomputable def box591 : List (Fin 31) := [2,4,11,16,19,26,30]
private noncomputable def box592 : List (Fin 31) := [2,5,12,14,18,26,30]
private noncomputable def box593 : List (Fin 31) := [3,5,9,17,21,26,28]
private noncomputable def box594 : List (Fin 31) := [2,4,7,17,22,28,30]
private noncomputable def leaf93 : SignCertificate.Tree 31 := .leaf [(186,box8),(248,box9),(434,box580),(31,box581),(93,box582),(62,box583),(93,box584),(62,box585),(31,box586),(62,box587),(93,box588),(124,box589),(62,box590),(155,box591),(31,box592),(62,box593),(93,box594)] [] 434
private theorem checked93 : leaf93.checkCount tally 6 593775 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 30 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box595 : List (Fin 31) := [2,5,7,15,17,26,29]
private noncomputable def pos94 := box595 :: pos92
private noncomputable def neg94 := box595 :: neg67
private noncomputable def mask94 := fullMask 1 box595 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box595 ||| a) eq92
private noncomputable def box596 : List (Fin 31) := [1,4,12,19,21,24,30]
private noncomputable def box597 : List (Fin 31) := [1,4,11,17,22,25,30]
private noncomputable def box598 : List (Fin 31) := [3,4,10,15,22,24,30]
private noncomputable def box599 : List (Fin 31) := [3,8,11,13,21,22,28]
private noncomputable def box600 : List (Fin 31) := [3,7,11,13,18,22,30]
private noncomputable def box601 : List (Fin 31) := [4,7,10,18,19,22,27]
private noncomputable def box602 : List (Fin 31) := [3,5,9,15,21,25,29]
private noncomputable def box603 : List (Fin 31) := [3,4,9,13,21,27,30]
private noncomputable def box604 : List (Fin 31) := [3,9,10,12,21,24,28]
private noncomputable def box605 : List (Fin 31) := [2,4,10,17,20,25,30]
private noncomputable def box606 : List (Fin 31) := [4,5,9,18,20,22,30]
private noncomputable def box607 : List (Fin 31) := [3,9,12,16,20,22,25]
private noncomputable def box608 : List (Fin 31) := [3,8,10,12,20,22,30]
private noncomputable def box609 : List (Fin 31) := [4,6,9,12,21,25,29]
private noncomputable def box610 : List (Fin 31) := [4,10,12,15,19,21,25]
private noncomputable def box611 : List (Fin 31) := [3,6,10,13,22,25,28]
private noncomputable def box612 : List (Fin 31) := [5,9,12,13,21,22,25]
private noncomputable def box613 : List (Fin 31) := [4,7,10,12,19,22,30]
private noncomputable def box614 : List (Fin 31) := [4,8,10,13,20,22,28]
private noncomputable def box615 : List (Fin 31) := [3,7,10,11,21,24,30]
private noncomputable def box616 : List (Fin 31) := [3,6,9,20,21,24,27]
private noncomputable def leaf95 : SignCertificate.Tree 31 := .leaf [(341,box596),(372,box597),(62,box598),(1364,box440),(3627,box8),(2976,box9),(124,box599),(186,box600),(713,box601),(1178,box602),(2976,box595),(434,box603),(62,box604),(1364,box605),(93,box606),(713,box607),(1023,box608),(186,box609),(124,box610),(310,box611),(93,box612),(434,box613),(217,box614),(31,box615),(217,box616)] [] 4340
private theorem checked95 : leaf95.checkCount tally 6 593775 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 30 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box617 : List (Fin 31) := [2,7,10,15,17,21,29]
private noncomputable def pos96 := box617 :: pos94
private noncomputable def neg96 := box617 :: neg67
private noncomputable def mask96 := fullMask 1 box617 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box617 ||| a) eq94
private noncomputable def box618 : List (Fin 31) := [2,4,10,13,22,26,30]
private noncomputable def box619 : List (Fin 31) := [1,5,9,20,22,25,29]
private noncomputable def box620 : List (Fin 31) := [5,7,12,14,18,22,26]
private noncomputable def box621 : List (Fin 31) := [3,6,12,16,20,22,27]
private noncomputable def box622 : List (Fin 31) := [3,7,10,17,20,22,27]
private noncomputable def box623 : List (Fin 31) := [3,5,8,15,19,26,30]
private noncomputable def box624 : List (Fin 31) := [3,5,9,16,21,25,28]
private noncomputable def box625 : List (Fin 31) := [3,5,9,15,21,26,28]
private noncomputable def box626 : List (Fin 31) := [4,8,9,12,18,22,30]
private noncomputable def box627 : List (Fin 31) := [4,5,9,12,20,25,30]
private noncomputable def box628 : List (Fin 31) := [3,6,12,19,20,24,25]
private noncomputable def box629 : List (Fin 31) := [3,7,13,16,20,22,25]
private noncomputable def box630 : List (Fin 31) := [1,4,12,17,21,26,29]
private noncomputable def box631 : List (Fin 31) := [1,4,12,16,21,25,30]
private noncomputable def box632 : List (Fin 31) := [3,6,9,15,22,25,27]
private noncomputable def box633 : List (Fin 31) := [3,6,8,11,22,26,30]
private noncomputable def box634 : List (Fin 31) := [4,7,10,14,20,25,26]
private noncomputable def box635 : List (Fin 31) := [3,7,9,12,20,25,29]
private noncomputable def box636 : List (Fin 31) := [3,7,12,15,19,23,26]
private noncomputable def box637 : List (Fin 31) := [2,4,8,20,22,26,29]
private noncomputable def box638 : List (Fin 31) := [3,6,9,14,18,23,30]
private noncomputable def box639 : List (Fin 31) := [3,5,12,17,21,24,26]
private noncomputable def box640 : List (Fin 31) := [1,3,11,18,21,26,30]
private noncomputable def leaf97 : SignCertificate.Tree 31 := .leaf [(22599,box618),(11997,box619),(128216,box8),(6045,box440),(128371,box9),(3968,box620),(1054,box621),(12214,box622),(110608,box617),(1519,box623),(15903,box624),(13423,box625),(620,box626),(84041,box627),(2635,box628),(6572,box629),(8029,box630),(5797,box631),(15903,box632),(2697,box633),(5518,box634),(2573,box635),(16089,box636),(24335,box637),(7037,box638),(26691,box639),(6603,box259),(26629,box640)] [] 157542
private theorem checked97 : leaf97.checkCount tally 6 593775 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 30 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box641 : List (Fin 31) := [1,9,10,13,20,22,30]
private noncomputable def box642 : List (Fin 31) := [1,9,10,12,18,24,30]
private noncomputable def box643 : List (Fin 31) := [1,8,15,17,21,22,24]
private noncomputable def box644 : List (Fin 31) := [1,8,14,18,20,21,25]
private noncomputable def box645 : List (Fin 31) := [1,8,9,12,23,26,28]
private noncomputable def box646 : List (Fin 31) := [4,5,6,19,20,23,30]
private noncomputable def box647 : List (Fin 31) := [1,4,5,17,23,29,30]
private noncomputable def box648 : List (Fin 31) := [0,4,10,18,22,25,30]
private noncomputable def box649 : List (Fin 31) := [3,7,12,13,21,22,26]
private noncomputable def box650 : List (Fin 31) := [5,7,12,13,16,22,26]
private noncomputable def box651 : List (Fin 31) := [5,7,11,14,15,23,26]
private noncomputable def box652 : List (Fin 31) := [3,7,12,16,17,23,25]
private noncomputable def box653 : List (Fin 31) := [3,6,13,15,17,23,26]
private noncomputable def box654 : List (Fin 31) := [6,7,11,13,16,23,25]
private noncomputable def box655 : List (Fin 31) := [2,3,9,18,20,26,29]
private noncomputable def box656 : List (Fin 31) := [2,4,10,12,21,25,30]
private noncomputable def box657 : List (Fin 31) := [2,4,8,15,21,25,30]
private noncomputable def box658 : List (Fin 31) := [5,8,10,14,15,21,27]
private noncomputable def box659 : List (Fin 31) := [4,8,10,14,17,21,27]
private noncomputable def leaf98 : SignCertificate.Tree 31 := .leaf [(1240,box641),(1240,box642),(1240,box643),(1984,box644),(837,box645),(93,box646),(2573,box647),(93,box648),(1798,box649),(1178,box650),(3968,box651),(93,box652),(868,box653),(682,box654),(9021,box8),(5797,box655),(2759,box656),(1116,box657),(1302,box658),(2480,box659)] [] 9114
private theorem checked98 : leaf98.checkCount tally 6 593775 mask96 pos96 neg67 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 30 6 pos96 neg67 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf98 thresholdOK eq96 checked98
private theorem ok96 : SignCertificate.Excludes 30 6 pos94 neg67 := SignCertificate.splitExcludes box617 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 30 6 pos92 neg67 := SignCertificate.splitExcludes box595 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 30 6 pos90 neg67 := SignCertificate.splitExcludes box580 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 30 6 pos88 neg67 := SignCertificate.splitExcludes box566 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 30 6 pos86 neg67 := SignCertificate.splitExcludes box558 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 30 6 pos84 neg67 := SignCertificate.splitExcludes box542 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 30 6 pos76 neg67 := SignCertificate.splitExcludes box534 (by decide) ok86 ok85
private theorem ok76 : SignCertificate.Excludes 30 6 pos74 neg67 := SignCertificate.splitExcludes box484 (by decide) ok84 ok77
private theorem ok74 : SignCertificate.Excludes 30 6 pos72 neg67 := SignCertificate.splitExcludes box465 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 30 6 pos70 neg67 := SignCertificate.splitExcludes box453 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 30 6 pos68 neg67 := SignCertificate.splitExcludes box448 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 30 6 pos65 neg67 := SignCertificate.splitExcludes box441 (by decide) ok70 ok69
private noncomputable def box660 : List (Fin 31) := [3,4,7,12,20,22,29]
private noncomputable def pos99 := box660 :: pos67
private noncomputable def neg99 := box660 :: neg0
private noncomputable def mask99 := fullMask 1 box660 ||| mask67
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box660 ||| a) eq67
private noncomputable def box661 : List (Fin 31) := [2,8,15,19,21,25,26]
private noncomputable def box662 : List (Fin 31) := [2,9,13,17,24,25,26]
private noncomputable def box663 : List (Fin 31) := [2,5,9,16,22,26,30]
private noncomputable def box664 : List (Fin 31) := [2,5,10,17,21,25,30]
private noncomputable def box665 : List (Fin 31) := [5,8,10,14,15,25,30]
private noncomputable def box666 : List (Fin 31) := [2,6,10,15,21,26,29]
private noncomputable def box667 : List (Fin 31) := [5,9,10,15,21,24,26]
private noncomputable def box668 : List (Fin 31) := [3,7,9,15,17,26,30]
private noncomputable def box669 : List (Fin 31) := [2,8,12,15,17,25,30]
private noncomputable def box670 : List (Fin 31) := [7,9,11,15,17,25,26]
private noncomputable def leaf100 : SignCertificate.Tree 31 := .leaf [(31,box661),(465,box9),(403,box660),(31,box662),(403,box8),(31,box663),(279,box664),(31,box665),(31,box666),(93,box667),(62,box668),(31,box669),(31,box670)] [] 434
private theorem checked100 : leaf100.checkCount tally 6 593775 mask67 pos67 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 30 6 pos67 neg99 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf100 thresholdOK eq67 checked100
private noncomputable def box671 : List (Fin 31) := [4,5,7,10,17,20,29]
private noncomputable def pos101 := box671 :: pos99
private noncomputable def neg101 := box671 :: neg0
private noncomputable def mask101 := fullMask 1 box671 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box671 ||| a) eq99
private noncomputable def box672 : List (Fin 31) := [2,8,9,16,21,25,29]
private noncomputable def box673 : List (Fin 31) := [2,8,9,15,22,25,29]
private noncomputable def box674 : List (Fin 31) := [2,3,11,19,25,26,30]
private noncomputable def box675 : List (Fin 31) := [2,3,12,21,22,26,30]
private noncomputable def box676 : List (Fin 31) := [3,10,11,15,22,25,26]
private noncomputable def box677 : List (Fin 31) := [3,6,15,18,21,24,26]
private noncomputable def leaf102 : SignCertificate.Tree 31 := .leaf [(31,box672),(62,box673),(217,box671),(248,box9),(31,box674),(93,box675),(62,box676),(186,box8),(31,box677)] [] 217
private theorem checked102 : leaf102.checkCount tally 6 593775 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 30 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box678 : List (Fin 31) := [3,7,9,12,20,21,25]
private noncomputable def pos103 := box678 :: pos101
private noncomputable def neg103 := box678 :: neg0
private noncomputable def mask103 := fullMask 1 box678 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box678 ||| a) eq101
private noncomputable def box679 : List (Fin 31) := [4,5,14,16,18,26,28]
private noncomputable def box680 : List (Fin 31) := [1,5,10,17,22,26,30]
private noncomputable def box681 : List (Fin 31) := [2,5,10,17,23,25,29]
private noncomputable def box682 : List (Fin 31) := [2,5,9,15,19,29,30]
private noncomputable def box683 : List (Fin 31) := [2,5,10,15,20,26,30]
private noncomputable def box684 : List (Fin 31) := [2,4,11,17,23,26,29]
private noncomputable def box685 : List (Fin 31) := [2,4,10,15,21,28,30]
private noncomputable def box686 : List (Fin 31) := [2,4,12,17,22,26,29]
private noncomputable def box687 : List (Fin 31) := [2,4,14,15,22,27,29]
private noncomputable def box688 : List (Fin 31) := [4,5,9,15,17,29,30]
private noncomputable def box689 : List (Fin 31) := [4,6,10,14,17,24,30]
private noncomputable def leaf104 : SignCertificate.Tree 31 := .leaf [(589,box8),(682,box678),(62,box679),(620,box9),(186,box680),(62,box681),(31,box682),(186,box683),(62,box684),(62,box685),(155,box686),(93,box687),(124,box688),(62,box689)] [(93,box440)] 651
private theorem checked104 : leaf104.checkCount tally 6 593775 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 30 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box690 : List (Fin 31) := [2,5,8,10,15,25,30]
private noncomputable def pos105 := box690 :: pos103
private noncomputable def neg105 := box690 :: neg0
private noncomputable def mask105 : Nat := unionDigits% 31 1 1 mask15 [1,7,9,13,17,22,26] [0,5,11,17,19,22,29] [1,4,5,7,22,26,30] [0,9,12,14,21,23,26] [3,4,7,12,20,22,29] [4,5,7,10,17,20,29] [3,7,9,12,20,21,25] [2,5,8,10,15,25,30]
private theorem cached105 : fullMask 1 box690 ||| mask103 = mask105 := by decide +kernel
private theorem eq105 : fullUnion 1 pos105 = mask105 := (congrArg (fun a => fullMask 1 box690 ||| a) eq103).trans cached105
private noncomputable def box691 : List (Fin 31) := [4,7,13,17,20,22,26]
private noncomputable def box692 : List (Fin 31) := [4,7,12,18,21,22,26]
private noncomputable def box693 : List (Fin 31) := [4,6,9,16,21,23,29]
private noncomputable def box694 : List (Fin 31) := [3,7,12,17,19,23,27]
private noncomputable def box695 : List (Fin 31) := [3,7,12,16,20,21,29]
private noncomputable def box696 : List (Fin 31) := [2,4,12,17,22,25,29]
private noncomputable def box697 : List (Fin 31) := [2,3,14,20,22,26,29]
private noncomputable def box698 : List (Fin 31) := [3,4,9,18,21,27,29]
private noncomputable def box699 : List (Fin 31) := [1,4,16,21,22,25,29]
private noncomputable def leaf106 : SignCertificate.Tree 31 := .leaf [(434,box8),(372,box9),(434,box690),(62,box691),(155,box692),(31,box693),(31,box694),(155,box695),(93,box696),(62,box697),(31,box698),(62,box699)] [] 434
private theorem checked106 : leaf106.checkCount tally 6 593775 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 30 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box700 : List (Fin 31) := [2,4,7,9,21,26,30]
private noncomputable def pos107 := box700 :: pos105
private noncomputable def neg107 := box700 :: neg0
private noncomputable def mask107 := fullMask 1 box700 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box700 ||| a) eq105
private noncomputable def box701 : List (Fin 31) := [3,9,12,16,18,20,29]
private noncomputable def box702 : List (Fin 31) := [3,8,12,15,17,22,29]
private noncomputable def box703 : List (Fin 31) := [3,5,10,16,21,24,29]
private noncomputable def box704 : List (Fin 31) := [3,5,12,15,21,25,28]
private noncomputable def box705 : List (Fin 31) := [4,5,10,15,19,25,29]
private noncomputable def box706 : List (Fin 31) := [3,11,14,17,19,22,25]
private noncomputable def box707 : List (Fin 31) := [5,8,12,16,19,22,25]
private noncomputable def leaf108 : SignCertificate.Tree 31 := .leaf [(217,box700),(217,box9),(217,box8),(31,box701),(62,box702),(31,box703),(31,box704),(62,box705),(62,box706),(31,box707)] [] 217
private theorem checked108 : leaf108.checkCount tally 6 593775 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 30 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box708 : List (Fin 31) := [3,7,9,11,16,20,29]
private noncomputable def pos109 := box708 :: pos107
private noncomputable def neg109 := box708 :: neg0
private noncomputable def mask109 := fullMask 1 box708 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box708 ||| a) eq107
private noncomputable def box709 : List (Fin 31) := [2,4,10,18,22,24,30]
private noncomputable def box710 : List (Fin 31) := [1,5,10,18,21,25,30]
private noncomputable def box711 : List (Fin 31) := [1,5,10,15,22,26,30]
private noncomputable def box712 : List (Fin 31) := [2,4,12,15,22,24,30]
private noncomputable def box713 : List (Fin 31) := [2,4,13,20,22,24,28]
private noncomputable def box714 : List (Fin 31) := [2,5,13,18,21,25,27]
private noncomputable def box715 : List (Fin 31) := [2,5,11,15,22,26,28]
private noncomputable def box716 : List (Fin 31) := [4,6,10,17,21,25,26]
private noncomputable def box717 : List (Fin 31) := [1,5,15,19,21,25,28]
private noncomputable def box718 : List (Fin 31) := [2,5,8,15,23,26,30]
private noncomputable def leaf110 : SignCertificate.Tree 31 := .leaf [(217,box708),(124,box8),(186,box9),(31,box709),(31,box710),(62,box711),(62,box712),(31,box713),(31,box714),(31,box715),(93,box716),(31,box717),(31,box718)] [] 217
private theorem checked110 : leaf110.checkCount tally 6 593775 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 30 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box719 : List (Fin 31) := [1,7,12,16,18,20,25]
private noncomputable def pos111 := box719 :: pos109
private noncomputable def neg111 := box719 :: neg0
private noncomputable def mask111 := fullMask 1 box719 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box719 ||| a) eq109
private noncomputable def box720 : List (Fin 31) := [2,5,11,15,19,26,29]
private noncomputable def box721 : List (Fin 31) := [3,4,11,14,22,26,29]
private noncomputable def box722 : List (Fin 31) := [4,5,9,12,21,26,30]
private noncomputable def box723 : List (Fin 31) := [2,4,9,15,21,27,30]
private noncomputable def box724 : List (Fin 31) := [3,4,9,13,22,27,30]
private noncomputable def box725 : List (Fin 31) := [5,8,10,14,17,23,27]
private noncomputable def box726 : List (Fin 31) := [2,6,10,14,22,26,28]
private noncomputable def box727 : List (Fin 31) := [3,4,8,17,23,26,29]
private noncomputable def box728 : List (Fin 31) := [3,5,9,15,23,24,29]
private noncomputable def box729 : List (Fin 31) := [3,5,8,15,22,24,30]
private noncomputable def box730 : List (Fin 31) := [3,8,10,15,17,23,29]
private noncomputable def box731 : List (Fin 31) := [2,3,10,17,22,26,30]
private noncomputable def box732 : List (Fin 31) := [4,5,10,15,21,23,29]
private noncomputable def box733 : List (Fin 31) := [3,5,10,14,21,23,30]
private noncomputable def box734 : List (Fin 31) := [3,5,11,13,20,26,29]
private noncomputable def box735 : List (Fin 31) := [2,7,10,13,20,26,29]
private noncomputable def box736 : List (Fin 31) := [4,6,9,13,21,24,29]
private noncomputable def box737 : List (Fin 31) := [3,5,9,16,21,24,29]
private noncomputable def box738 : List (Fin 31) := [4,8,9,11,20,27,29]
private noncomputable def box739 : List (Fin 31) := [2,8,10,13,22,26,28]
private noncomputable def box740 : List (Fin 31) := [5,8,11,14,17,23,26]
private noncomputable def box741 : List (Fin 31) := [3,5,8,14,22,25,30]
private noncomputable def box742 : List (Fin 31) := [1,6,10,15,22,26,29]
private noncomputable def leaf112 : SignCertificate.Tree 31 := .leaf [(1054,box720),(8432,box8),(5022,box9),(1023,box721),(1054,box722),(12400,box719),(5983,box723),(2108,box724),(217,box725),(2480,box726),(31,box727),(837,box728),(837,box729),(2046,box730),(341,box731),(1643,box732),(2077,box733),(1240,box734),(1054,box735),(1488,box736),(1860,box737),(124,box738),(2542,box739),(1581,box740),(1054,box741),(1054,box742)] [] 13454
private theorem checked112 : leaf112.checkCount tally 6 593775 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 30 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box743 : List (Fin 31) := [1,3,9,14,22,26,29]
private noncomputable def pos113 := box743 :: pos111
private noncomputable def neg113 := box743 :: neg0
private noncomputable def mask113 := fullMask 1 box743 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box743 ||| a) eq111
private noncomputable def box744 : List (Fin 31) := [2,4,11,18,20,23,30]
private noncomputable def box745 : List (Fin 31) := [4,6,12,17,19,21,27]
private noncomputable def box746 : List (Fin 31) := [5,7,12,16,17,22,26]
private noncomputable def box747 : List (Fin 31) := [5,7,11,15,21,22,25]
private noncomputable def box748 : List (Fin 31) := [2,5,10,14,20,25,30]
private noncomputable def box749 : List (Fin 31) := [2,4,10,16,21,24,30]
private noncomputable def box750 : List (Fin 31) := [3,5,10,13,20,24,30]
private noncomputable def box751 : List (Fin 31) := [2,7,10,13,21,23,30]
private noncomputable def box752 : List (Fin 31) := [5,8,11,16,17,21,26]
private noncomputable def box753 : List (Fin 31) := [2,4,10,17,21,25,29]
private noncomputable def box754 : List (Fin 31) := [4,7,11,15,17,23,27]
private noncomputable def box755 : List (Fin 31) := [5,7,10,12,20,23,28]
private noncomputable def box756 : List (Fin 31) := [4,8,12,15,17,20,28]
private noncomputable def box757 : List (Fin 31) := [2,7,11,12,19,25,30]
private noncomputable def box758 : List (Fin 31) := [4,7,12,16,18,21,27]
private noncomputable def box759 : List (Fin 31) := [2,5,12,18,20,25,27]
private noncomputable def box760 : List (Fin 31) := [4,7,11,13,18,24,27]
private noncomputable def box761 : List (Fin 31) := [5,9,12,15,19,20,25]
private noncomputable def box762 : List (Fin 31) := [5,7,10,16,20,23,25]
private noncomputable def box763 : List (Fin 31) := [2,6,7,17,21,25,30]
private noncomputable def box764 : List (Fin 31) := [4,6,8,15,18,23,30]
private noncomputable def box765 : List (Fin 31) := [5,7,10,15,18,23,26]
private noncomputable def box766 : List (Fin 31) := [4,6,10,12,18,24,30]
private noncomputable def box767 : List (Fin 31) := [4,6,8,13,18,25,30]
private noncomputable def leaf114 : SignCertificate.Tree 31 := .leaf [(341,box744),(10881,box9),(17639,box743),(2139,box745),(12338,box8),(930,box746),(1178,box747),(2201,box748),(4123,box749),(2108,box750),(3906,box751),(2387,box752),(2108,box753),(868,box754),(3100,box755),(4309,box756),(1798,box757),(2511,box758),(2511,box759),(837,box760),(3472,box761),(1705,box762),(2759,box763),(155,box764),(155,box765),(341,box766),(2015,box767)] [(1364,box440)] 19747
private theorem checked114 : leaf114.checkCount tally 6 593775 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 30 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box768 : List (Fin 31) := [3,4,10,16,17,28,29]
private noncomputable def box769 : List (Fin 31) := [2,4,12,15,21,24,29]
private noncomputable def box770 : List (Fin 31) := [3,4,11,15,20,22,30]
private noncomputable def box771 : List (Fin 31) := [3,4,13,15,20,25,27]
private noncomputable def box772 : List (Fin 31) := [3,4,8,15,20,25,30]
private noncomputable def box773 : List (Fin 31) := [4,7,12,13,19,22,26]
private noncomputable def box774 : List (Fin 31) := [5,7,10,14,17,22,26]
private noncomputable def box775 : List (Fin 31) := [3,5,12,17,19,22,27]
private noncomputable def box776 : List (Fin 31) := [1,6,9,17,21,25,29]
private noncomputable def box777 : List (Fin 31) := [1,7,9,18,21,25,28]
private noncomputable def box778 : List (Fin 31) := [3,6,9,12,21,25,29]
private noncomputable def box779 : List (Fin 31) := [2,7,10,12,17,26,30]
private noncomputable def box780 : List (Fin 31) := [2,5,9,15,20,26,29]
private noncomputable def box781 : List (Fin 31) := [1,3,11,19,20,26,30]
private noncomputable def box782 : List (Fin 31) := [1,8,10,12,19,26,30]
private noncomputable def box783 : List (Fin 31) := [2,5,11,16,20,23,28]
private noncomputable def box784 : List (Fin 31) := [2,5,10,16,20,24,28]
private noncomputable def box785 : List (Fin 31) := [2,5,9,13,21,25,30]
private noncomputable def box786 : List (Fin 31) := [2,5,9,17,20,25,28]
private noncomputable def box787 : List (Fin 31) := [2,4,10,16,20,23,30]
private noncomputable def leaf115 : SignCertificate.Tree 31 := .leaf [(31,box768),(2914,box9),(2263,box8),(713,box769),(992,box770),(217,box771),(527,box772),(341,box773),(1271,box774),(558,box775),(899,box776),(775,box777),(1023,box778),(806,box779),(744,box780),(279,box781),(248,box782),(155,box783),(713,box784),(217,box785),(31,box786),(620,box787)] [] 3689
private theorem checked115 : leaf115.checkCount tally 6 593775 mask113 pos113 neg0 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 30 6 pos113 neg0 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 30 6 pos111 neg0 := SignCertificate.splitExcludes box743 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 30 6 pos109 neg0 := SignCertificate.splitExcludes box719 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 30 6 pos107 neg0 := SignCertificate.splitExcludes box708 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 30 6 pos105 neg0 := SignCertificate.splitExcludes box700 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 30 6 pos103 neg0 := SignCertificate.splitExcludes box690 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 30 6 pos101 neg0 := SignCertificate.splitExcludes box678 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 30 6 pos99 neg0 := SignCertificate.splitExcludes box671 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 30 6 pos67 neg0 := SignCertificate.splitExcludes box660 (by decide) ok101 ok100
private theorem ok67 : SignCertificate.Excludes 30 6 pos65 neg0 := SignCertificate.splitExcludes box440 (by decide) ok99 ok68
private theorem ok65 : SignCertificate.Excludes 30 6 pos19 neg0 := SignCertificate.splitExcludes box421 (by decide) ok67 ok66
private theorem ok19 : SignCertificate.Excludes 30 6 pos17 neg0 := SignCertificate.splitExcludes box90 (by decide) ok65 ok20
private theorem ok17 : SignCertificate.Excludes 30 6 pos15 neg0 := SignCertificate.splitExcludes box77 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 30 6 pos13 neg0 := SignCertificate.splitExcludes box69 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 30 6 pos11 neg0 := SignCertificate.splitExcludes box58 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 30 6 pos9 neg0 := SignCertificate.splitExcludes box50 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 30 6 pos7 neg0 := SignCertificate.splitExcludes box40 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 30 6 pos5 neg0 := SignCertificate.splitExcludes box31 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 30 6 pos3 neg0 := SignCertificate.splitExcludes box23 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 30 6 pos1 neg0 := SignCertificate.splitExcludes box17 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 30 6 seedPos neg0 := SignCertificate.splitExcludes box10 (by decide) ok3 ok2
private noncomputable def box788 : List (Fin 31) := [1,3,8,13,20,23,27]
private noncomputable def pos116 := box788 :: pos0
private noncomputable def neg116 := box788 :: seedNeg
private noncomputable def mask116 := fullMask 1 box788 ||| mask0
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box788 ||| a) eq0
private noncomputable def box789 : List (Fin 31) := [6,10,13,17,18,25,26]
private noncomputable def box790 : List (Fin 31) := [5,8,12,15,17,22,30]
private noncomputable def box791 : List (Fin 31) := [5,7,10,14,18,26,29]
private noncomputable def box792 : List (Fin 31) := [5,7,12,18,22,24,26]
private noncomputable def box793 : List (Fin 31) := [4,7,12,16,18,22,30]
private noncomputable def leaf117 : SignCertificate.Tree 31 := .leaf [(217,box8),(62,box789),(434,box788),(124,box790),(31,box791),(31,box792),(62,box793)] [] 217
private theorem checked117 : leaf117.checkCount tally 6 593775 mask0 pos0 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 30 6 pos0 neg116 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf117 thresholdOK eq0 checked117
private noncomputable def box794 : List (Fin 31) := [1,3,5,10,14,23,30]
private noncomputable def pos118 := box794 :: pos116
private noncomputable def neg118 := box794 :: seedNeg
private noncomputable def mask118 := fullMask 1 box794 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box794 ||| a) eq116
private noncomputable def box795 : List (Fin 31) := [4,8,13,17,21,24,26]
private noncomputable def box796 : List (Fin 31) := [4,9,15,16,20,22,27]
private noncomputable def box797 : List (Fin 31) := [4,9,13,15,18,22,29]
private noncomputable def box798 : List (Fin 31) := [2,9,14,17,21,26,27]
private noncomputable def box799 : List (Fin 31) := [2,7,9,18,21,27,29]
private noncomputable def box800 : List (Fin 31) := [2,9,13,18,22,25,27]
private noncomputable def box801 : List (Fin 31) := [5,8,12,18,20,22,27]
private noncomputable def box802 : List (Fin 31) := [2,8,13,15,19,26,29]
private noncomputable def box803 : List (Fin 31) := [2,7,12,15,21,25,29]
private noncomputable def box804 : List (Fin 31) := [4,9,12,17,20,25,26]
private noncomputable def leaf119 : SignCertificate.Tree 31 := .leaf [(248,box8),(217,box794),(93,box795),(31,box796),(62,box797),(31,box798),(31,box799),(31,box800),(93,box801),(31,box802),(62,box803),(31,box804)] [] 217
private theorem checked119 : leaf119.checkCount tally 6 593775 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 30 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box805 : List (Fin 31) := [2,7,9,13,15,20,25]
private noncomputable def pos120 := box805 :: pos118
private noncomputable def neg120 := box805 :: seedNeg
private noncomputable def mask120 := fullMask 1 box805 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box805 ||| a) eq118
private noncomputable def box806 : List (Fin 31) := [3,4,10,20,26,27,29]
private noncomputable def box807 : List (Fin 31) := [1,5,12,21,22,26,30]
private noncomputable def box808 : List (Fin 31) := [1,5,12,17,23,27,30]
private noncomputable def box809 : List (Fin 31) := [1,5,10,20,22,29,30]
private noncomputable def box810 : List (Fin 31) := [1,4,15,19,22,28,30]
private noncomputable def box811 : List (Fin 31) := [4,5,12,21,22,23,29]
private noncomputable def box812 : List (Fin 31) := [4,5,8,18,23,28,29]
private noncomputable def box813 : List (Fin 31) := [1,4,12,20,23,29,30]
private noncomputable def box814 : List (Fin 31) := [3,4,12,18,22,27,29]
private noncomputable def leaf121 : SignCertificate.Tree 31 := .leaf [(93,box806),(868,box8),(1612,box805),(62,box807),(558,box808),(31,box809),(124,box810),(93,box811),(124,box812),(93,box813),(186,box814)] [] 868
private theorem checked121 : leaf121.checkCount tally 6 593775 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 30 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box815 : List (Fin 31) := [0,4,8,16,20,25,29]
private noncomputable def pos122 := box815 :: pos120
private noncomputable def neg122 := box815 :: seedNeg
private noncomputable def mask122 := fullMask 1 box815 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box815 ||| a) eq120
private noncomputable def box816 : List (Fin 31) := [2,7,10,12,15,23,27]
private noncomputable def pos123 := box816 :: pos120
private noncomputable def neg123 := box816 :: neg122
private noncomputable def mask123 := fullMask 1 box816 ||| mask120
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box816 ||| a) eq120
private noncomputable def box817 : List (Fin 31) := [3,6,13,18,19,22,30]
private noncomputable def box818 : List (Fin 31) := [5,9,13,18,20,22,26]
private noncomputable def box819 : List (Fin 31) := [5,12,13,18,19,22,26]
private noncomputable def box820 : List (Fin 31) := [3,5,10,14,21,26,30]
private noncomputable def box821 : List (Fin 31) := [3,8,13,14,20,22,30]
private noncomputable def leaf124 : SignCertificate.Tree 31 := .leaf [(279,box815),(279,box816),(62,box817),(62,box818),(31,box819),(155,box8),(62,box820),(31,box821)] [] 217
private theorem checked124 : leaf124.checkCount tally 6 593775 mask120 pos120 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 30 6 pos120 neg123 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf124 thresholdOK eq120 checked124
private noncomputable def box822 : List (Fin 31) := [2,3,9,12,15,22,30]
private noncomputable def pos125 := box822 :: pos123
private noncomputable def neg125 := box822 :: neg122
private noncomputable def mask125 := fullMask 1 box822 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box822 ||| a) eq123
private noncomputable def box823 : List (Fin 31) := [5,10,13,14,20,23,27]
private noncomputable def box824 : List (Fin 31) := [7,10,13,14,20,22,27]
private noncomputable def box825 : List (Fin 31) := [5,7,14,16,18,26,27]
private noncomputable def box826 : List (Fin 31) := [5,7,10,18,21,24,27]
private noncomputable def box827 : List (Fin 31) := [5,7,13,18,20,24,26]
private noncomputable def box828 : List (Fin 31) := [7,9,13,17,18,23,26]
private noncomputable def leaf126 : SignCertificate.Tree 31 := .leaf [(217,box815),(217,box822),(217,box8),(93,box823),(62,box824),(31,box825),(31,box826),(62,box827),(31,box828)] [] 217
private theorem checked126 : leaf126.checkCount tally 6 593775 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 30 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box829 : List (Fin 31) := [3,7,11,13,15,18,24]
private noncomputable def pos127 := box829 :: pos125
private noncomputable def neg127 := box829 :: neg122
private noncomputable def mask127 := fullMask 1 box829 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box829 ||| a) eq125
private noncomputable def box830 : List (Fin 31) := [2,10,12,19,21,23,28]
private noncomputable def box831 : List (Fin 31) := [2,6,10,22,23,26,28]
private noncomputable def box832 : List (Fin 31) := [2,6,11,17,23,26,28]
private noncomputable def box833 : List (Fin 31) := [2,10,12,14,22,23,30]
private noncomputable def leaf128 : SignCertificate.Tree 31 := .leaf [(310,box829),(372,box815),(31,box830),(93,box831),(31,box832),(62,box8),(62,box833)] [] 217
private theorem checked128 : leaf128.checkCount tally 6 593775 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 30 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box834 : List (Fin 31) := [2,5,9,15,17,21,26]
private noncomputable def pos129 := box834 :: pos127
private noncomputable def neg129 := box834 :: neg122
private noncomputable def mask129 : Nat := unionDigits% 31 1 1 seedMask [0,8,13,14,18,23,27] [1,3,8,13,20,23,27] [1,3,5,10,14,23,30] [2,7,9,13,15,20,25] [2,7,10,12,15,23,27] [2,3,9,12,15,22,30] [3,7,11,13,15,18,24] [2,5,9,15,17,21,26]
private theorem cached129 : fullMask 1 box834 ||| mask127 = mask129 := by decide +kernel
private theorem eq129 : fullUnion 1 pos129 = mask129 := (congrArg (fun a => fullMask 1 box834 ||| a) eq127).trans cached129
private noncomputable def box835 : List (Fin 31) := [3,8,10,13,19,25,30]
private noncomputable def box836 : List (Fin 31) := [3,7,11,13,22,25,29]
private noncomputable def box837 : List (Fin 31) := [3,9,11,13,21,23,30]
private noncomputable def box838 : List (Fin 31) := [6,8,12,14,21,23,27]
private noncomputable def box839 : List (Fin 31) := [1,6,12,14,23,27,30]
private noncomputable def box840 : List (Fin 31) := [3,8,10,14,19,24,30]
private noncomputable def box841 : List (Fin 31) := [3,10,12,13,20,24,29]
private noncomputable def box842 : List (Fin 31) := [4,10,13,14,20,22,28]
private noncomputable def box843 : List (Fin 31) := [4,10,12,13,19,23,29]
private noncomputable def box844 : List (Fin 31) := [3,8,11,13,22,23,30]
private noncomputable def box845 : List (Fin 31) := [4,8,12,14,23,24,27]
private noncomputable def leaf130 : SignCertificate.Tree 31 := .leaf [(279,box815),(341,box8),(558,box834),(31,box52),(31,box835),(93,box836),(62,box837),(31,box838),(248,box839),(31,box840),(31,box841),(93,box842),(31,box843),(31,box844),(31,box845)] [] 434
private theorem checked130 : leaf130.checkCount tally 6 593775 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 30 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box846 : List (Fin 31) := [3,9,12,13,15,21,23]
private noncomputable def pos131 := box846 :: pos129
private noncomputable def neg131 := box846 :: neg122
private noncomputable def mask131 := fullMask 1 box846 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box846 ||| a) eq129
private noncomputable def box847 : List (Fin 31) := [2,5,7,17,26,27,30]
private noncomputable def box848 : List (Fin 31) := [2,7,10,18,22,26,28]
private noncomputable def box849 : List (Fin 31) := [2,6,10,13,21,27,30]
private noncomputable def box850 : List (Fin 31) := [5,7,11,17,19,24,27]
private noncomputable def leaf132 : SignCertificate.Tree 31 := .leaf [(248,box815),(279,box846),(93,box847),(186,box8),(31,box848),(93,box849),(31,box850)] [] 217
private theorem checked132 : leaf132.checkCount tally 6 593775 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 30 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box851 : List (Fin 31) := [1,2,5,9,18,26,30]
private noncomputable def pos133 := box851 :: pos131
private noncomputable def neg133 := box851 :: neg122
private noncomputable def mask133 := fullMask 1 box851 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box851 ||| a) eq131
private noncomputable def box852 : List (Fin 31) := [3,10,13,15,19,23,28]
private noncomputable def box853 : List (Fin 31) := [6,11,12,13,17,25,28]
private noncomputable def box854 : List (Fin 31) := [6,7,12,14,21,24,27]
private noncomputable def box855 : List (Fin 31) := [4,7,11,15,23,24,27]
private noncomputable def box856 : List (Fin 31) := [4,7,12,16,21,23,27]
private noncomputable def box857 : List (Fin 31) := [7,11,13,15,17,21,28]
private noncomputable def box858 : List (Fin 31) := [6,10,12,15,17,22,28]
private noncomputable def box859 : List (Fin 31) := [3,7,14,17,21,22,28]
private noncomputable def box860 : List (Fin 31) := [3,8,13,17,21,23,27]
private noncomputable def box861 : List (Fin 31) := [3,11,13,17,21,22,27]
private noncomputable def box862 : List (Fin 31) := [3,9,12,14,20,23,29]
private noncomputable def box863 : List (Fin 31) := [7,10,13,15,20,23,25]
private noncomputable def box864 : List (Fin 31) := [3,6,11,14,22,24,29]
private noncomputable def box865 : List (Fin 31) := [3,7,12,15,20,23,29]
private noncomputable def box866 : List (Fin 31) := [4,8,12,14,19,22,29]
private noncomputable def leaf134 : SignCertificate.Tree 31 := .leaf [(403,box852),(930,box815),(62,box853),(434,box854),(93,box855),(186,box856),(1736,box851),(31,box857),(403,box858),(31,box859),(806,box8),(434,box860),(589,box861),(31,box862),(744,box863),(186,box864),(62,box865),(527,box866)] [] 1736
private theorem checked134 : leaf134.checkCount tally 6 593775 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 30 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box867 : List (Fin 31) := [5,7,10,13,15,18,23]
private noncomputable def pos135 := box867 :: pos133
private noncomputable def neg135 := box867 :: neg122
private noncomputable def mask135 := fullMask 1 box867 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box867 ||| a) eq133
private noncomputable def box868 : List (Fin 31) := [1,3,12,22,24,27,30]
private noncomputable def box869 : List (Fin 31) := [2,3,11,18,22,28,30]
private noncomputable def box870 : List (Fin 31) := [2,6,9,13,22,27,30]
private noncomputable def box871 : List (Fin 31) := [2,8,12,17,21,26,27]
private noncomputable def box872 : List (Fin 31) := [3,9,12,14,22,26,27]
private noncomputable def box873 : List (Fin 31) := [2,6,14,20,21,26,27]
private noncomputable def box874 : List (Fin 31) := [2,3,17,20,21,26,30]
private noncomputable def box875 : List (Fin 31) := [1,8,11,14,21,26,30]
private noncomputable def box876 : List (Fin 31) := [2,8,12,14,19,24,30]
private noncomputable def leaf136 : SignCertificate.Tree 31 := .leaf [(217,box815),(217,box867),(31,box868),(62,box869),(155,box8),(31,box870),(31,box871),(93,box872),(31,box873),(31,box874),(31,box875),(31,box876)] [] 217
private theorem checked136 : leaf136.checkCount tally 6 593775 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 30 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box877 : List (Fin 31) := [2,6,11,14,18,22,24]
private noncomputable def pos137 := box877 :: pos135
private noncomputable def neg137 := box877 :: neg122
private noncomputable def mask137 := fullMask 1 box877 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box877 ||| a) eq135
private noncomputable def box878 : List (Fin 31) := [1,5,12,15,22,26,30]
private noncomputable def box879 : List (Fin 31) := [5,7,11,13,19,22,30]
private noncomputable def box880 : List (Fin 31) := [3,9,10,13,21,27,28]
private noncomputable def box881 : List (Fin 31) := [1,7,10,15,20,27,30]
private noncomputable def box882 : List (Fin 31) := [5,7,10,15,17,23,30]
private noncomputable def box883 : List (Fin 31) := [5,10,12,13,17,26,28]
private noncomputable def leaf138 : SignCertificate.Tree 31 := .leaf [(31,box878),(310,box815),(31,box879),(62,box8),(341,box877),(93,box880),(31,box881),(31,box882),(31,box883)] [] 217
private theorem checked138 : leaf138.checkCount tally 6 593775 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 30 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box884 : List (Fin 31) := [2,5,9,13,14,22,30]
private noncomputable def pos139 := box884 :: pos137
private noncomputable def neg139 := box884 :: neg122
private noncomputable def mask139 := fullMask 1 box884 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box884 ||| a) eq137
private noncomputable def box885 : List (Fin 31) := [2,7,15,18,20,25,27]
private noncomputable def box886 : List (Fin 31) := [5,7,12,15,21,23,27]
private noncomputable def box887 : List (Fin 31) := [3,10,12,18,21,23,26]
private noncomputable def box888 : List (Fin 31) := [3,7,11,15,22,26,27]
private noncomputable def box889 : List (Fin 31) := [3,8,14,15,19,26,27]
private noncomputable def box890 : List (Fin 31) := [5,10,12,15,18,23,27]
private noncomputable def box891 : List (Fin 31) := [3,7,10,17,21,26,27]
private noncomputable def leaf140 : SignCertificate.Tree 31 := .leaf [(31,box885),(217,box815),(31,box886),(217,box884),(217,box8),(93,box887),(31,box888),(31,box889),(62,box890),(31,box891)] [] 217
private theorem checked140 : leaf140.checkCount tally 6 593775 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 30 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box892 : List (Fin 31) := [1,4,8,12,21,25,26]
private noncomputable def pos141 := box892 :: pos139
private noncomputable def neg141 := box892 :: neg122
private noncomputable def mask141 := fullMask 1 box892 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box892 ||| a) eq139
private noncomputable def box893 : List (Fin 31) := [2,7,12,14,17,28,30]
private noncomputable def box894 : List (Fin 31) := [3,8,10,15,19,22,30]
private noncomputable def box895 : List (Fin 31) := [3,6,13,15,19,22,30]
private noncomputable def box896 : List (Fin 31) := [4,7,12,14,18,22,30]
private noncomputable def box897 : List (Fin 31) := [3,7,14,15,18,23,29]
private noncomputable def box898 : List (Fin 31) := [5,7,14,15,17,22,29]
private noncomputable def box899 : List (Fin 31) := [5,8,12,17,18,20,29]
private noncomputable def box900 : List (Fin 31) := [2,10,13,17,18,23,29]
private noncomputable def box901 : List (Fin 31) := [2,5,13,17,20,24,29]
private noncomputable def box902 : List (Fin 31) := [3,9,13,14,17,23,30]
private noncomputable def box903 : List (Fin 31) := [2,6,14,15,20,23,30]
private noncomputable def box904 : List (Fin 31) := [5,10,14,15,17,20,29]
private noncomputable def box905 : List (Fin 31) := [3,7,10,15,20,23,29]
private noncomputable def box906 : List (Fin 31) := [3,10,14,16,18,20,30]
private noncomputable def box907 : List (Fin 31) := [3,9,10,17,18,22,30]
private noncomputable def box908 : List (Fin 31) := [2,7,14,17,18,23,30]
private noncomputable def leaf142 : SignCertificate.Tree 31 := .leaf [(93,box893),(2883,box892),(1860,box8),(93,box815),(62,box894),(31,box895),(248,box896),(403,box897),(31,box898),(248,box899),(186,box900),(93,box901),(124,box902),(527,box903),(310,box904),(589,box905),(93,box906),(651,box907),(124,box908)] [] 1953
private theorem checked142 : leaf142.checkCount tally 6 593775 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 30 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box909 : List (Fin 31) := [1,3,6,8,13,28,30]
private noncomputable def pos143 := box909 :: pos141
private noncomputable def neg143 := box909 :: neg122
private noncomputable def mask143 := fullMask 1 box909 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box909 ||| a) eq141
private noncomputable def box910 : List (Fin 31) := [2,7,11,17,22,26,27]
private noncomputable def box911 : List (Fin 31) := [5,12,14,17,21,22,24]
private noncomputable def box912 : List (Fin 31) := [2,10,12,17,20,24,27]
private noncomputable def box913 : List (Fin 31) := [2,10,13,18,20,23,27]
private noncomputable def box914 : List (Fin 31) := [5,10,12,14,20,23,26]
private noncomputable def box915 : List (Fin 31) := [5,11,12,15,19,22,26]
private noncomputable def box916 : List (Fin 31) := [4,7,12,16,22,23,26]
private noncomputable def box917 : List (Fin 31) := [2,10,14,19,21,23,26]
private noncomputable def box918 : List (Fin 31) := [7,10,12,15,18,22,26]
private noncomputable def box919 : List (Fin 31) := [2,10,15,18,21,23,26]
private noncomputable def box920 : List (Fin 31) := [5,7,11,15,20,23,27]
private noncomputable def box921 : List (Fin 31) := [5,7,11,16,19,23,27]
private noncomputable def box922 : List (Fin 31) := [5,7,12,18,21,24,25]
private noncomputable def box923 : List (Fin 31) := [2,7,15,18,22,25,26]
private noncomputable def box924 : List (Fin 31) := [2,9,13,17,21,23,27]
private noncomputable def box925 : List (Fin 31) := [2,9,14,18,21,24,26]
private noncomputable def box926 : List (Fin 31) := [4,7,14,17,21,22,26]
private noncomputable def box927 : List (Fin 31) := [5,10,14,16,19,22,25]
private noncomputable def box928 : List (Fin 31) := [4,10,14,15,18,22,27]
private noncomputable def leaf144 : SignCertificate.Tree 31 := .leaf [(31,box910),(3255,box909),(310,box911),(1209,box8),(2046,box815),(713,box912),(124,box913),(155,box914),(930,box915),(341,box916),(93,box917),(186,box918),(992,box919),(217,box920),(527,box921),(620,box922),(93,box923),(806,box924),(403,box925),(31,box926),(496,box927),(837,box928)] [] 3255
private theorem checked144 : leaf144.checkCount tally 6 593775 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 30 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box929 : List (Fin 31) := [1,3,7,10,20,25,29]
private noncomputable def pos145 := box929 :: pos143
private noncomputable def neg145 := box929 :: neg122
private noncomputable def mask145 : Nat := unionDigits% 31 1 1 mask129 [3,9,12,13,15,21,23] [1,2,5,9,18,26,30] [5,7,10,13,15,18,23] [2,6,11,14,18,22,24] [2,5,9,13,14,22,30] [1,4,8,12,21,25,26] [1,3,6,8,13,28,30] [1,3,7,10,20,25,29]
private theorem cached145 : fullMask 1 box929 ||| mask143 = mask145 := by decide +kernel
private theorem eq145 : fullUnion 1 pos145 = mask145 := (congrArg (fun a => fullMask 1 box929 ||| a) eq143).trans cached145
private noncomputable def box930 : List (Fin 31) := [8,11,13,15,17,22,26]
private noncomputable def box931 : List (Fin 31) := [5,8,14,17,18,21,27]
private noncomputable def box932 : List (Fin 31) := [5,9,12,16,18,23,26]
private noncomputable def box933 : List (Fin 31) := [5,6,13,15,18,21,30]
private noncomputable def box934 : List (Fin 31) := [2,5,13,14,19,26,30]
private noncomputable def box935 : List (Fin 31) := [5,8,11,13,17,22,30]
private noncomputable def box936 : List (Fin 31) := [2,5,14,15,22,24,29]
private noncomputable def box937 : List (Fin 31) := [4,11,13,15,18,22,27]
private noncomputable def box938 : List (Fin 31) := [2,9,13,15,21,23,28]
private noncomputable def box939 : List (Fin 31) := [2,12,14,15,18,23,29]
private noncomputable def box940 : List (Fin 31) := [5,11,13,15,17,22,27]
private noncomputable def box941 : List (Fin 31) := [4,8,9,14,17,24,30]
private noncomputable def box942 : List (Fin 31) := [4,9,14,15,19,23,26]
private noncomputable def box943 : List (Fin 31) := [5,7,9,14,18,23,30]
private noncomputable def leaf146 : SignCertificate.Tree 31 := .leaf [(93,box930),(1178,box8),(1829,box929),(124,box815),(248,box931),(248,box932),(124,box933),(93,box934),(31,box935),(93,box936),(434,box924),(403,box937),(124,box938),(31,box939),(217,box940),(31,box941),(217,box942),(248,box943)] [] 1302
private theorem checked146 : leaf146.checkCount tally 6 593775 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 30 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box944 : List (Fin 31) := [1,3,7,12,21,23,30]
private noncomputable def pos147 := box944 :: pos145
private noncomputable def neg147 := box944 :: neg122
private noncomputable def mask147 := fullMask 1 box944 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box944 ||| a) eq145
private noncomputable def box945 : List (Fin 31) := [5,8,12,14,18,24,27]
private noncomputable def box946 : List (Fin 31) := [6,9,10,15,19,22,27]
private noncomputable def box947 : List (Fin 31) := [5,9,12,14,19,22,27]
private noncomputable def box948 : List (Fin 31) := [5,10,13,15,17,22,27]
private noncomputable def box949 : List (Fin 31) := [2,8,11,15,18,26,29]
private noncomputable def box950 : List (Fin 31) := [2,8,11,15,22,24,28]
private noncomputable def box951 : List (Fin 31) := [2,9,12,14,20,26,28]
private noncomputable def box952 : List (Fin 31) := [4,9,10,14,19,26,27]
private noncomputable def box953 : List (Fin 31) := [4,9,14,15,18,24,26]
private noncomputable def box954 : List (Fin 31) := [4,6,10,14,18,25,29]
private noncomputable def box955 : List (Fin 31) := [5,10,13,14,18,24,26]
private noncomputable def box956 : List (Fin 31) := [6,9,12,14,18,25,26]
private noncomputable def box957 : List (Fin 31) := [2,6,10,18,20,26,28]
private noncomputable def box958 : List (Fin 31) := [2,9,14,18,20,24,26]
private noncomputable def box959 : List (Fin 31) := [5,8,14,17,18,22,26]
private noncomputable def leaf148 : SignCertificate.Tree 31 := .leaf [(434,box944),(279,box8),(310,box815),(62,box945),(31,box946),(62,box947),(217,box948),(93,box949),(62,box950),(31,box951),(62,box952),(31,box953),(31,box954),(31,box955),(31,box956),(62,box957),(31,box958),(62,box959)] [] 434
private theorem checked148 : leaf148.checkCount tally 6 593775 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 30 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box960 : List (Fin 31) := [3,5,9,13,17,23,27]
private noncomputable def pos149 := box960 :: pos147
private noncomputable def neg149 := box960 :: neg122
private noncomputable def mask149 := fullMask 1 box960 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box960 ||| a) eq147
private noncomputable def box961 : List (Fin 31) := [7,11,12,14,18,22,26]
private noncomputable def box962 : List (Fin 31) := [2,11,15,18,21,22,26]
private noncomputable def box963 : List (Fin 31) := [2,6,10,14,22,24,30]
private noncomputable def box964 : List (Fin 31) := [2,9,13,14,20,22,30]
private noncomputable def box965 : List (Fin 31) := [4,7,10,15,21,22,28]
private noncomputable def box966 : List (Fin 31) := [1,7,12,14,21,25,30]
private noncomputable def box967 : List (Fin 31) := [2,7,12,15,21,24,28]
private noncomputable def box968 : List (Fin 31) := [2,7,10,14,18,26,30]
private noncomputable def box969 : List (Fin 31) := [1,6,12,15,20,25,30]
private noncomputable def box970 : List (Fin 31) := [6,9,11,15,19,22,26]
private noncomputable def box971 : List (Fin 31) := [1,8,11,15,19,25,30]
private noncomputable def box972 : List (Fin 31) := [1,10,12,19,21,22,29]
private noncomputable def leaf150 : SignCertificate.Tree 31 := .leaf [(31,box961),(217,box960),(124,box8),(186,box815),(31,box962),(31,box963),(31,box964),(31,box965),(31,box966),(62,box967),(62,box968),(31,box969),(31,box970),(31,box971),(31,box972)] [] 217
private theorem checked150 : leaf150.checkCount tally 6 593775 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 30 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box973 : List (Fin 31) := [1,4,7,14,20,22,29]
private noncomputable def pos151 := box973 :: pos149
private noncomputable def neg151 := box973 :: neg122
private noncomputable def mask151 := fullMask 1 box973 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box973 ||| a) eq149
private noncomputable def box974 : List (Fin 31) := [3,5,12,14,18,25,30]
private noncomputable def box975 : List (Fin 31) := [5,8,12,13,18,23,28]
private noncomputable def box976 : List (Fin 31) := [3,10,12,13,18,26,28]
private noncomputable def box977 : List (Fin 31) := [3,10,12,15,19,25,26]
private noncomputable def box978 : List (Fin 31) := [5,10,13,15,18,21,26]
private noncomputable def box979 : List (Fin 31) := [6,8,10,14,18,25,27]
private noncomputable def box980 : List (Fin 31) := [3,9,11,16,18,25,27]
private noncomputable def box981 : List (Fin 31) := [2,5,10,13,21,26,30]
private noncomputable def box982 : List (Fin 31) := [2,9,12,15,21,24,27]
private noncomputable def box983 : List (Fin 31) := [2,9,13,17,18,26,27]
private noncomputable def box984 : List (Fin 31) := [2,9,10,13,17,27,30]
private noncomputable def box985 : List (Fin 31) := [6,9,12,15,17,23,26]
private noncomputable def box986 : List (Fin 31) := [3,9,10,16,23,24,26]
private noncomputable def box987 : List (Fin 31) := [3,8,10,13,21,25,28]
private noncomputable def box988 : List (Fin 31) := [5,8,9,13,23,25,27]
private noncomputable def box989 : List (Fin 31) := [3,8,12,13,18,23,30]
private noncomputable def box990 : List (Fin 31) := [2,10,13,15,22,25,26]
private noncomputable def box991 : List (Fin 31) := [3,8,13,16,18,24,27]
private noncomputable def box992 : List (Fin 31) := [3,10,12,17,18,23,27]
private noncomputable def leaf152 : SignCertificate.Tree 31 := .leaf [(18972,box8),(5983,box815),(32953,box973),(651,box974),(2852,box975),(1302,box976),(5983,box977),(341,box978),(1426,box979),(6758,box980),(5611,box981),(3193,box982),(4774,box983),(2573,box984),(4557,box985),(1581,box986),(1829,box987),(1519,box988),(2139,box989),(806,box990),(1209,box991),(3503,box992)] [] 24955
private theorem checked152 : leaf152.checkCount tally 6 593775 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 30 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box993 : List (Fin 31) := [2,3,12,15,21,23,26]
private noncomputable def pos153 := box993 :: pos151
private noncomputable def neg153 := box993 :: neg122
private noncomputable def mask153 := fullMask 1 box993 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box993 ||| a) eq151
private noncomputable def box994 : List (Fin 31) := [2,6,9,14,18,28,30]
private noncomputable def box995 : List (Fin 31) := [1,5,11,19,22,24,29]
private noncomputable def box996 : List (Fin 31) := [1,5,12,18,22,24,29]
private noncomputable def box997 : List (Fin 31) := [1,5,13,14,20,27,30]
private noncomputable def box998 : List (Fin 31) := [7,8,10,13,18,26,27]
private noncomputable def box999 : List (Fin 31) := [5,9,11,13,17,22,29]
private noncomputable def box1000 : List (Fin 31) := [5,7,10,13,18,22,30]
private noncomputable def box1001 : List (Fin 31) := [4,7,9,14,17,24,30]
private noncomputable def box1002 : List (Fin 31) := [1,6,8,14,24,27,30]
private noncomputable def box1003 : List (Fin 31) := [7,8,10,14,17,23,28]
private noncomputable def box1004 : List (Fin 31) := [8,9,13,14,17,21,27]
private noncomputable def box1005 : List (Fin 31) := [6,9,12,14,17,22,27]
private noncomputable def box1006 : List (Fin 31) := [7,9,10,14,19,22,27]
private noncomputable def box1007 : List (Fin 31) := [1,8,10,16,21,27,28]
private noncomputable def box1008 : List (Fin 31) := [3,5,11,13,18,27,30]
private noncomputable def box1009 : List (Fin 31) := [1,9,11,15,18,25,30]
private noncomputable def box1010 : List (Fin 31) := [4,8,11,14,18,23,28]
private noncomputable def box1011 : List (Fin 31) := [5,8,9,14,17,27,28]
private noncomputable def box1012 : List (Fin 31) := [4,9,11,14,18,25,27]
private noncomputable def leaf154 : SignCertificate.Tree 31 := .leaf [(558,box994),(217,box995),(651,box996),(1705,box997),(10726,box993),(8556,box8),(9641,box815),(930,box998),(31,box999),(6665,box1000),(279,box1001),(961,box1002),(899,box1003),(217,box1004),(1209,box1005),(2511,box1006),(279,box1007),(558,box1008),(558,box1009),(279,box1010),(1457,box1011),(1085,box1012)] [] 11284
private theorem checked154 : leaf154.checkCount tally 6 593775 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 30 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box1013 : List (Fin 31) := [2,3,10,15,18,26,27]
private noncomputable def pos155 := box1013 :: pos153
private noncomputable def neg155 := box1013 :: neg122
private noncomputable def mask155 := fullMask 1 box1013 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box1013 ||| a) eq153
private noncomputable def box1014 : List (Fin 31) := [4,9,11,15,18,24,26]
private noncomputable def box1015 : List (Fin 31) := [5,7,12,13,19,22,28]
private noncomputable def box1016 : List (Fin 31) := [5,9,13,14,21,22,25]
private noncomputable def box1017 : List (Fin 31) := [5,6,11,13,21,23,28]
private noncomputable def box1018 : List (Fin 31) := [1,9,10,14,21,24,30]
private noncomputable def box1019 : List (Fin 31) := [3,7,8,13,21,24,30]
private noncomputable def box1020 : List (Fin 31) := [1,7,12,16,19,23,30]
private noncomputable def box1021 : List (Fin 31) := [4,7,9,14,17,23,30]
private noncomputable def box1022 : List (Fin 31) := [5,7,13,14,19,22,27]
private noncomputable def box1023 : List (Fin 31) := [5,8,12,14,18,22,27]
private noncomputable def box1024 : List (Fin 31) := [5,8,12,13,22,23,26]
private noncomputable def box1025 : List (Fin 31) := [2,7,12,14,22,23,29]
private noncomputable def box1026 : List (Fin 31) := [1,6,13,17,21,22,30]
private noncomputable def box1027 : List (Fin 31) := [1,9,12,15,21,22,30]
private noncomputable def box1028 : List (Fin 31) := [4,9,11,13,17,22,29]
private noncomputable def box1029 : List (Fin 31) := [3,7,12,14,19,22,29]
private noncomputable def box1030 : List (Fin 31) := [1,7,12,17,20,23,29]
private noncomputable def box1031 : List (Fin 31) := [4,7,9,12,18,24,30]
private noncomputable def box1032 : List (Fin 31) := [2,7,11,14,20,23,30]
private noncomputable def box1033 : List (Fin 31) := [5,7,8,12,21,23,30]
private noncomputable def box1034 : List (Fin 31) := [2,6,12,13,20,24,30]
private noncomputable def leaf156 : SignCertificate.Tree 31 := .leaf [(62,box1014),(2170,box815),(2604,box1013),(403,box1015),(868,box1016),(589,box1017),(496,box1018),(217,box1019),(279,box1020),(775,box1021),(2046,box8),(93,box1022),(341,box1023),(372,box1024),(62,box1025),(217,box1026),(372,box1027),(93,box1028),(217,box1029),(496,box1030),(31,box1031),(186,box1032),(279,box1033),(186,box1034)] [] 3038
private theorem checked156 : leaf156.checkCount tally 6 593775 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 30 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box1035 : List (Fin 31) := [3,7,9,17,18,22,23]
private noncomputable def pos157 := box1035 :: pos155
private noncomputable def neg157 := box1035 :: neg122
private noncomputable def mask157 := fullMask 1 box1035 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box1035 ||| a) eq155
private noncomputable def box1036 : List (Fin 31) := [2,5,10,13,21,27,29]
private noncomputable def box1037 : List (Fin 31) := [2,6,13,14,21,25,28]
private noncomputable def box1038 : List (Fin 31) := [1,8,9,13,21,26,30]
private noncomputable def box1039 : List (Fin 31) := [2,10,13,15,21,24,26]
private noncomputable def box1040 : List (Fin 31) := [1,9,12,15,21,24,28]
private noncomputable def box1041 : List (Fin 31) := [4,8,10,14,19,24,27]
private noncomputable def box1042 : List (Fin 31) := [2,4,11,13,20,27,30]
private noncomputable def box1043 : List (Fin 31) := [2,8,12,14,20,24,28]
private noncomputable def box1044 : List (Fin 31) := [4,7,10,14,15,24,30]
private noncomputable def box1045 : List (Fin 31) := [4,6,11,12,15,27,30]
private noncomputable def box1046 : List (Fin 31) := [1,5,12,15,19,26,30]
private noncomputable def box1047 : List (Fin 31) := [5,10,12,14,15,23,28]
private noncomputable def box1048 : List (Fin 31) := [2,5,12,14,23,26,28]
private noncomputable def box1049 : List (Fin 31) := [3,6,11,14,20,24,28]
private noncomputable def box1050 : List (Fin 31) := [6,10,13,14,15,24,27]
private noncomputable def box1051 : List (Fin 31) := [1,6,11,14,22,26,29]
private noncomputable def box1052 : List (Fin 31) := [3,6,11,14,15,27,30]
private noncomputable def box1053 : List (Fin 31) := [1,8,11,14,17,27,30]
private noncomputable def box1054 : List (Fin 31) := [2,7,11,13,21,26,28]
private noncomputable def box1055 : List (Fin 31) := [5,9,11,14,18,21,27]
private noncomputable def box1056 : List (Fin 31) := [2,11,12,14,20,25,27]
private noncomputable def box1057 : List (Fin 31) := [1,6,9,14,20,27,30]
private noncomputable def box1058 : List (Fin 31) := [2,6,10,13,19,25,30]
private noncomputable def box1059 : List (Fin 31) := [1,6,11,13,22,25,30]
private noncomputable def leaf158 : SignCertificate.Tree 31 := .leaf [(8308,box1036),(21111,box815),(28241,box1035),(11501,box8),(5425,box1037),(3999,box1038),(3658,box1039),(4309,box1040),(4092,box1041),(2542,box1042),(837,box1043),(31,box1044),(3038,box1045),(14818,box1046),(713,box1047),(4402,box1048),(1085,box1049),(2759,box1050),(1395,box1051),(1488,box1052),(775,box1053),(2542,box1054),(2573,box1055),(2697,box1056),(2542,box1057),(403,box1058),(1178,box1059)] [] 30814
private theorem checked158 : leaf158.checkCount tally 6 593775 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 30 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box1060 : List (Fin 31) := [2,5,9,10,23,26,27]
private noncomputable def pos159 := box1060 :: pos157
private noncomputable def neg159 := box1060 :: neg122
private noncomputable def mask159 := fullMask 1 box1060 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box1060 ||| a) eq157
private noncomputable def box1061 : List (Fin 31) := [2,7,12,15,20,23,28]
private noncomputable def box1062 : List (Fin 31) := [2,7,13,18,20,22,27]
private noncomputable def box1063 : List (Fin 31) := [3,6,11,13,19,22,30]
private noncomputable def box1064 : List (Fin 31) := [3,7,12,14,19,21,29]
private noncomputable def box1065 : List (Fin 31) := [4,10,12,14,20,21,26]
private noncomputable def box1066 : List (Fin 31) := [3,8,11,14,15,24,30]
private noncomputable def box1067 : List (Fin 31) := [3,11,13,15,18,23,26]
private noncomputable def box1068 : List (Fin 31) := [3,7,10,15,17,22,30]
private noncomputable def box1069 : List (Fin 31) := [4,7,10,12,18,22,30]
private noncomputable def box1070 : List (Fin 31) := [1,7,10,14,18,26,30]
private noncomputable def box1071 : List (Fin 31) := [4,7,12,15,17,22,28]
private noncomputable def box1072 : List (Fin 31) := [6,10,12,14,18,21,25]
private noncomputable def box1073 : List (Fin 31) := [1,9,12,14,21,22,30]
private noncomputable def box1074 : List (Fin 31) := [4,7,13,14,19,22,27]
private noncomputable def box1075 : List (Fin 31) := [5,9,12,15,18,22,25]
private noncomputable def box1076 : List (Fin 31) := [5,8,13,14,17,21,27]
private noncomputable def box1077 : List (Fin 31) := [2,4,12,15,18,26,30]
private noncomputable def box1078 : List (Fin 31) := [2,5,13,15,21,22,30]
private noncomputable def box1079 : List (Fin 31) := [3,7,13,14,18,20,30]
private noncomputable def box1080 : List (Fin 31) := [1,10,13,18,21,22,27]
private noncomputable def box1081 : List (Fin 31) := [1,6,12,15,18,25,30]
private noncomputable def box1082 : List (Fin 31) := [1,6,13,18,22,24,27]
private noncomputable def box1083 : List (Fin 31) := [1,9,13,15,20,22,29]
private noncomputable def box1084 : List (Fin 31) := [1,11,13,15,21,24,27]
private noncomputable def leaf160 : SignCertificate.Tree 31 := .leaf [(15996,box815),(15717,box8),(1209,box1061),(2077,box1062),(13578,box1060),(248,box1063),(3627,box1064),(248,box1065),(2046,box1066),(4960,box1067),(3255,box1068),(279,box1069),(713,box1070),(2821,box1071),(1426,box1072),(4216,box1073),(155,box1074),(1829,box1075),(1705,box1076),(248,box1077),(2635,box1078),(5611,box1079),(248,box1080),(496,box1081),(1860,box1082),(124,box1083),(124,box1084)] [] 19747
private theorem checked160 : leaf160.checkCount tally 6 593775 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 30 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box1085 : List (Fin 31) := [1,5,10,15,18,26,30]
private noncomputable def pos161 := box1085 :: pos159
private noncomputable def neg161 := box1085 :: neg122
private noncomputable def mask161 : Nat := unionDigits% 31 1 1 mask145 [1,3,7,12,21,23,30] [3,5,9,13,17,23,27] [1,4,7,14,20,22,29] [2,3,12,15,21,23,26] [2,3,10,15,18,26,27] [3,7,9,17,18,22,23] [2,5,9,10,23,26,27] [1,5,10,15,18,26,30]
private theorem cached161 : fullMask 1 box1085 ||| mask159 = mask161 := by decide +kernel
private theorem eq161 : fullUnion 1 pos161 = mask161 := (congrArg (fun a => fullMask 1 box1085 ||| a) eq159).trans cached161
private noncomputable def box1086 : List (Fin 31) := [4,9,13,14,17,22,26]
private noncomputable def box1087 : List (Fin 31) := [4,9,12,14,17,23,26]
private noncomputable def box1088 : List (Fin 31) := [5,7,11,15,18,21,27]
private noncomputable def box1089 : List (Fin 31) := [3,7,10,14,17,22,30]
private noncomputable def box1090 : List (Fin 31) := [2,7,10,15,18,22,30]
private noncomputable def box1091 : List (Fin 31) := [2,6,11,13,21,26,28]
private noncomputable def box1092 : List (Fin 31) := [3,9,13,15,20,21,26]
private noncomputable def box1093 : List (Fin 31) := [2,6,10,13,21,27,28]
private noncomputable def box1094 : List (Fin 31) := [2,7,13,14,21,25,27]
private noncomputable def box1095 : List (Fin 31) := [3,6,12,15,21,23,27]
private noncomputable def box1096 : List (Fin 31) := [3,10,13,14,18,22,27]
private noncomputable def box1097 : List (Fin 31) := [2,9,11,18,19,22,27]
private noncomputable def box1098 : List (Fin 31) := [3,9,12,14,19,22,27]
private noncomputable def box1099 : List (Fin 31) := [5,8,11,13,18,23,26]
private noncomputable def box1100 : List (Fin 31) := [5,7,9,13,18,23,28]
private noncomputable def box1101 : List (Fin 31) := [3,5,10,15,21,24,28]
private noncomputable def box1102 : List (Fin 31) := [2,8,10,14,17,23,30]
private noncomputable def box1103 : List (Fin 31) := [2,9,12,13,21,23,28]
private noncomputable def box1104 : List (Fin 31) := [2,5,11,13,20,24,30]
private noncomputable def box1105 : List (Fin 31) := [2,6,9,12,22,24,30]
private noncomputable def box1106 : List (Fin 31) := [2,7,12,17,21,23,26]
private noncomputable def box1107 : List (Fin 31) := [2,7,9,15,21,23,29]
private noncomputable def box1108 : List (Fin 31) := [3,9,10,13,22,24,27]
private noncomputable def box1109 : List (Fin 31) := [3,7,10,14,22,24,27]
private noncomputable def leaf162 : SignCertificate.Tree 31 := .leaf [(12028,box8),(2170,box1086),(155,box1087),(16988,box815),(527,box1088),(2666,box1089),(1705,box1090),(1240,box1091),(248,box1092),(186,box1093),(2325,box1094),(4681,box1095),(1953,box1096),(93,box1097),(7192,box1098),(1891,box1099),(3534,box1100),(217,box1101),(9610,box1085),(620,box1102),(2108,box1103),(3534,box1104),(1178,box1105),(3999,box1106),(2325,box1107),(124,box1108),(2232,box1109)] [] 19313
private theorem checked162 : leaf162.checkCount tally 6 593775 mask159 pos159 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 30 6 pos159 neg161 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf162 thresholdOK eq159 checked162
private noncomputable def box1110 : List (Fin 31) := [1,3,9,12,20,26,30]
private noncomputable def box1111 : List (Fin 31) := [1,3,8,17,19,22,29]
private noncomputable def box1112 : List (Fin 31) := [2,3,9,15,19,25,28]
private noncomputable def box1113 : List (Fin 31) := [0,5,9,17,20,22,27]
private noncomputable def box1114 : List (Fin 31) := [0,5,10,13,21,24,29]
private noncomputable def box1115 : List (Fin 31) := [7,8,11,12,13,18,24]
private noncomputable def leaf163 : SignCertificate.Tree 31 := .leaf [(93,box1110),(93,box1111),(341,box1112),(434,box1113),(682,box1114),(279,box1115)] [] 434
private theorem checked163 : leaf163.checkCount tally 6 593775 mask161 pos161 neg122 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 30 6 pos161 neg122 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf163 thresholdOK eq161 checked163
private theorem ok161 : SignCertificate.Excludes 30 6 pos159 neg122 := SignCertificate.splitExcludes box1085 (by decide) ok163 ok162
private theorem ok159 : SignCertificate.Excludes 30 6 pos157 neg122 := SignCertificate.splitExcludes box1060 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 30 6 pos155 neg122 := SignCertificate.splitExcludes box1035 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 30 6 pos153 neg122 := SignCertificate.splitExcludes box1013 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 30 6 pos151 neg122 := SignCertificate.splitExcludes box993 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 30 6 pos149 neg122 := SignCertificate.splitExcludes box973 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 30 6 pos147 neg122 := SignCertificate.splitExcludes box960 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 30 6 pos145 neg122 := SignCertificate.splitExcludes box944 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 30 6 pos143 neg122 := SignCertificate.splitExcludes box929 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 30 6 pos141 neg122 := SignCertificate.splitExcludes box909 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 30 6 pos139 neg122 := SignCertificate.splitExcludes box892 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 30 6 pos137 neg122 := SignCertificate.splitExcludes box884 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 30 6 pos135 neg122 := SignCertificate.splitExcludes box877 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 30 6 pos133 neg122 := SignCertificate.splitExcludes box867 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 30 6 pos131 neg122 := SignCertificate.splitExcludes box851 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 30 6 pos129 neg122 := SignCertificate.splitExcludes box846 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 30 6 pos127 neg122 := SignCertificate.splitExcludes box834 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 30 6 pos125 neg122 := SignCertificate.splitExcludes box829 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 30 6 pos123 neg122 := SignCertificate.splitExcludes box822 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 30 6 pos120 neg122 := SignCertificate.splitExcludes box816 (by decide) ok125 ok124
private noncomputable def box1116 : List (Fin 31) := [0,3,13,17,21,26,27]
private noncomputable def pos164 := box1116 :: pos122
private noncomputable def neg164 := box1116 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1116 ||| mask122
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1116 ||| a) eq122
private noncomputable def box1117 : List (Fin 31) := [1,2,7,10,18,25,30]
private noncomputable def pos165 := box1117 :: pos122
private noncomputable def neg165 := box1117 :: neg164
private noncomputable def mask165 := fullMask 1 box1117 ||| mask122
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1117 ||| a) eq122
private noncomputable def box1118 : List (Fin 31) := [4,6,14,15,21,22,29]
private noncomputable def box1119 : List (Fin 31) := [5,6,12,15,21,23,28]
private noncomputable def box1120 : List (Fin 31) := [5,9,12,15,16,23,29]
private noncomputable def box1121 : List (Fin 31) := [4,9,13,15,19,23,27]
private noncomputable def box1122 : List (Fin 31) := [5,9,12,17,21,22,26]
private noncomputable def box1123 : List (Fin 31) := [5,8,15,16,19,23,26]
private noncomputable def box1124 : List (Fin 31) := [5,8,13,15,22,23,26]
private noncomputable def box1125 : List (Fin 31) := [5,7,11,14,20,22,29]
private noncomputable def box1126 : List (Fin 31) := [5,9,11,14,17,23,29]
private noncomputable def box1127 : List (Fin 31) := [5,8,9,15,21,24,28]
private noncomputable def box1128 : List (Fin 31) := [4,8,9,15,20,24,29]
private noncomputable def box1129 : List (Fin 31) := [5,8,14,17,20,21,27]
private noncomputable def leaf166 : SignCertificate.Tree 31 := .leaf [(651,box1117),(372,box1116),(31,box1118),(62,box1119),(62,box1120),(558,box8),(248,box1121),(124,box1122),(310,box866),(31,box1123),(124,box1124),(62,box1125),(124,box1126),(31,box1127),(62,box1128),(31,box1129)] [] 651
private theorem checked166 : leaf166.checkCount tally 6 593775 mask122 pos122 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 30 6 pos122 neg165 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf166 thresholdOK eq122 checked166
private noncomputable def box1130 : List (Fin 31) := [2,6,9,14,18,20,24]
private noncomputable def pos167 := box1130 :: pos165
private noncomputable def neg167 := box1130 :: neg164
private noncomputable def mask167 := fullMask 1 box1130 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1130 ||| a) eq165
private noncomputable def box1131 : List (Fin 31) := [5,8,11,12,17,28,29]
private noncomputable def box1132 : List (Fin 31) := [3,5,10,12,22,29,30]
private noncomputable def box1133 : List (Fin 31) := [1,5,12,15,23,29,30]
private noncomputable def box1134 : List (Fin 31) := [1,5,11,16,23,28,30]
private noncomputable def box1135 : List (Fin 31) := [5,7,10,13,22,23,29]
private noncomputable def box1136 : List (Fin 31) := [4,8,11,12,16,28,30]
private noncomputable def leaf168 : SignCertificate.Tree 31 := .leaf [(186,box1116),(372,box1130),(31,box1131),(31,box1132),(93,box1133),(31,box1134),(124,box8),(31,box114),(31,box1135),(31,box1136)] [] 217
private theorem checked168 : leaf168.checkCount tally 6 593775 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 30 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1137 : List (Fin 31) := [2,5,8,10,14,23,30]
private noncomputable def pos169 := box1137 :: pos167
private noncomputable def neg169 := box1137 :: neg164
private noncomputable def mask169 : Nat := unionDigits% 31 1 1 seedMask [0,8,13,14,18,23,27] [1,3,8,13,20,23,27] [1,3,5,10,14,23,30] [2,7,9,13,15,20,25] [0,4,8,16,20,25,29] [1,2,7,10,18,25,30] [2,6,9,14,18,20,24] [2,5,8,10,14,23,30]
private theorem cached169 : fullMask 1 box1137 ||| mask167 = mask169 := by decide +kernel
private theorem eq169 : fullUnion 1 pos169 = mask169 := (congrArg (fun a => fullMask 1 box1137 ||| a) eq167).trans cached169
private noncomputable def box1138 : List (Fin 31) := [8,9,14,17,19,22,25]
private noncomputable def box1139 : List (Fin 31) := [6,9,11,17,21,24,25]
private noncomputable def box1140 : List (Fin 31) := [4,9,13,17,21,22,26]
private noncomputable def box1141 : List (Fin 31) := [6,7,9,12,20,27,29]
private noncomputable def box1142 : List (Fin 31) := [4,12,16,18,19,23,25]
private noncomputable def box1143 : List (Fin 31) := [4,10,12,15,18,22,28]
private noncomputable def box1144 : List (Fin 31) := [3,9,12,15,19,22,29]
private noncomputable def box1145 : List (Fin 31) := [4,7,11,15,19,22,29]
private noncomputable def box1146 : List (Fin 31) := [4,7,9,15,20,24,29]
private noncomputable def box1147 : List (Fin 31) := [4,8,12,17,18,21,29]
private noncomputable def box1148 : List (Fin 31) := [6,7,9,17,18,24,29]
private noncomputable def leaf170 : SignCertificate.Tree 31 := .leaf [(837,box1138),(589,box1139),(93,box1140),(4278,box1116),(31,box1141),(4340,box1137),(403,box1142),(4402,box8),(465,box1143),(62,box1144),(1829,box1145),(1116,box1146),(434,box1147),(341,box1148)] [] 4340
private theorem checked170 : leaf170.checkCount tally 6 593775 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 30 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1149 : List (Fin 31) := [4,8,9,14,15,18,23]
private noncomputable def pos171 := box1149 :: pos169
private noncomputable def neg171 := box1149 :: neg164
private noncomputable def mask171 := fullMask 1 box1149 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1149 ||| a) eq169
private noncomputable def box1150 : List (Fin 31) := [2,5,12,17,21,24,30]
private noncomputable def box1151 : List (Fin 31) := [2,6,7,19,24,27,30]
private noncomputable def box1152 : List (Fin 31) := [5,6,10,12,21,26,29]
private noncomputable def box1153 : List (Fin 31) := [2,7,10,19,21,24,29]
private noncomputable def box1154 : List (Fin 31) := [2,7,10,12,22,28,30]
private noncomputable def box1155 : List (Fin 31) := [2,5,11,18,23,25,29]
private noncomputable def box1156 : List (Fin 31) := [2,5,7,20,23,29,30]
private noncomputable def box1157 : List (Fin 31) := [2,7,12,14,22,25,29]
private noncomputable def box1158 : List (Fin 31) := [1,5,10,19,22,27,30]
private noncomputable def box1159 : List (Fin 31) := [5,7,8,13,21,25,30]
private noncomputable def leaf172 : SignCertificate.Tree 31 := .leaf [(1581,box1116),(1829,box1149),(186,box1150),(31,box1151),(1674,box8),(62,box1152),(31,box1153),(744,box1154),(341,box1155),(155,box1156),(31,box1157),(124,box1158),(279,box1159)] [(341,box9)] 1519
private theorem checked172 : leaf172.checkCount tally 6 593775 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 30 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1160 : List (Fin 31) := [4,5,7,9,14,22,30]
private noncomputable def pos173 := box1160 :: pos171
private noncomputable def neg173 := box1160 :: neg164
private noncomputable def mask173 := fullMask 1 box1160 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1160 ||| a) eq171
private noncomputable def box1161 : List (Fin 31) := [2,9,10,18,21,23,29]
private noncomputable def box1162 : List (Fin 31) := [2,9,12,15,20,23,29]
private noncomputable def box1163 : List (Fin 31) := [7,10,14,15,18,24,25]
private noncomputable def box1164 : List (Fin 31) := [6,10,15,17,18,22,25]
private noncomputable def box1165 : List (Fin 31) := [3,8,12,17,20,25,26]
private noncomputable def box1166 : List (Fin 31) := [6,7,14,17,21,23,25]
private noncomputable def box1167 : List (Fin 31) := [6,7,13,18,21,23,25]
private noncomputable def box1168 : List (Fin 31) := [2,8,12,17,22,24,27]
private noncomputable def box1169 : List (Fin 31) := [2,8,10,18,19,25,29]
private noncomputable def box1170 : List (Fin 31) := [2,8,13,17,18,24,29]
private noncomputable def leaf174 : SignCertificate.Tree 31 := .leaf [(31,box1161),(1147,box1116),(1302,box1160),(1457,box8),(837,box1162),(155,box1163),(93,box1164),(155,box1165),(124,box1166),(31,box1167),(155,box1168),(155,box1169),(124,box1170)] [] 1302
private theorem checked174 : leaf174.checkCount tally 6 593775 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 30 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1171 : List (Fin 31) := [2,5,8,12,15,20,30]
private noncomputable def pos175 := box1171 :: pos173
private noncomputable def neg175 := box1171 :: neg164
private noncomputable def mask175 := fullMask 1 box1171 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1171 ||| a) eq173
private noncomputable def box1172 : List (Fin 31) := [4,6,10,14,19,25,29]
private noncomputable def box1173 : List (Fin 31) := [6,8,9,16,18,23,29]
private noncomputable def box1174 : List (Fin 31) := [4,8,13,17,22,23,25]
private noncomputable def box1175 : List (Fin 31) := [3,7,9,18,21,23,29]
private noncomputable def box1176 : List (Fin 31) := [1,7,10,21,23,25,29]
private noncomputable def box1177 : List (Fin 31) := [4,8,10,14,21,22,29]
private noncomputable def box1178 : List (Fin 31) := [4,8,9,17,18,24,29]
private noncomputable def box1179 : List (Fin 31) := [7,10,13,17,18,22,25]
private noncomputable def box1180 : List (Fin 31) := [5,7,10,14,21,25,27]
private noncomputable def box1181 : List (Fin 31) := [4,7,10,18,22,25,26]
private noncomputable def leaf176 : SignCertificate.Tree 31 := .leaf [(155,box1172),(434,box1171),(403,box1116),(434,box8),(62,box1173),(93,box1174),(31,box1175),(31,box1176),(124,box1177),(31,box1178),(62,box1179),(31,box1180),(31,box1181)] [] 434
private theorem checked176 : leaf176.checkCount tally 6 593775 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 30 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1182 : List (Fin 31) := [4,7,8,10,14,20,29]
private noncomputable def pos177 := box1182 :: pos175
private noncomputable def neg177 := box1182 :: neg164
private noncomputable def mask177 := fullMask 1 box1182 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1182 ||| a) eq175
private noncomputable def box1183 : List (Fin 31) := [1,5,13,18,21,25,30]
private noncomputable def box1184 : List (Fin 31) := [3,9,14,18,21,23,25]
private noncomputable def box1185 : List (Fin 31) := [2,5,12,14,22,25,30]
private noncomputable def box1186 : List (Fin 31) := [2,9,12,17,23,25,26]
private noncomputable def box1187 : List (Fin 31) := [2,9,12,15,18,23,30]
private noncomputable def box1188 : List (Fin 31) := [2,5,12,18,21,23,30]
private noncomputable def leaf178 : SignCertificate.Tree 31 := .leaf [(217,box8),(248,box1182),(31,box1183),(186,box1116),(62,box1184),(62,box1185),(62,box1186),(31,box1187),(62,box1188)] [] 217
private theorem checked178 : leaf178.checkCount tally 6 593775 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 30 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1189 : List (Fin 31) := [3,5,10,13,17,20,25]
private noncomputable def pos179 := box1189 :: pos177
private noncomputable def neg179 := box1189 :: neg164
private noncomputable def mask179 := fullMask 1 box1189 ||| mask177
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1189 ||| a) eq177
private noncomputable def box1190 : List (Fin 31) := [1,6,12,15,20,26,30]
private noncomputable def box1191 : List (Fin 31) := [4,7,9,15,19,24,29]
private noncomputable def box1192 : List (Fin 31) := [2,8,9,15,21,26,29]
private noncomputable def box1193 : List (Fin 31) := [1,8,9,14,23,27,30]
private noncomputable def box1194 : List (Fin 31) := [1,4,9,21,22,29,30]
private noncomputable def box1195 : List (Fin 31) := [2,7,9,12,21,29,30]
private noncomputable def box1196 : List (Fin 31) := [2,6,8,14,22,27,30]
private noncomputable def box1197 : List (Fin 31) := [2,4,8,18,22,28,30]
private noncomputable def box1198 : List (Fin 31) := [2,8,11,15,21,23,29]
private noncomputable def box1199 : List (Fin 31) := [2,7,12,16,20,23,29]
private noncomputable def box1200 : List (Fin 31) := [2,7,14,15,20,23,29]
private noncomputable def leaf180 : SignCertificate.Tree 31 := .leaf [(31,box1190),(186,box1116),(589,box1189),(31,box1191),(62,box1192),(217,box1193),(403,box8),(31,box1194),(93,box1195),(31,box1196),(31,box1197),(93,box1198),(93,box1199),(31,box1200)] [] 434
private theorem checked180 : leaf180.checkCount tally 6 593775 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 30 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1201 : List (Fin 31) := [1,4,7,8,12,29,30]
private noncomputable def pos181 := box1201 :: pos179
private noncomputable def neg181 := box1201 :: neg164
private noncomputable def mask181 := fullMask 1 box1201 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1201 ||| a) eq179
private noncomputable def box1202 : List (Fin 31) := [5,9,13,16,19,22,25]
private noncomputable def box1203 : List (Fin 31) := [5,8,10,14,22,23,27]
private noncomputable def box1204 : List (Fin 31) := [2,9,14,18,19,23,27]
private noncomputable def box1205 : List (Fin 31) := [5,9,14,15,18,22,26]
private noncomputable def box1206 : List (Fin 31) := [5,10,13,15,19,23,25]
private noncomputable def box1207 : List (Fin 31) := [3,10,15,18,21,22,25]
private noncomputable def box1208 : List (Fin 31) := [3,9,15,18,20,23,25]
private noncomputable def box1209 : List (Fin 31) := [2,10,14,17,21,23,26]
private noncomputable def leaf182 : SignCertificate.Tree 31 := .leaf [(124,box1116),(217,box1201),(62,box1202),(217,box8),(31,box1203),(62,box1204),(62,box1205),(62,box1206),(62,box1207),(31,box1208),(31,box1209)] [] 217
private theorem checked182 : leaf182.checkCount tally 6 593775 mask179 pos179 neg181 := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 30 6 pos179 neg181 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf182 thresholdOK eq179 checked182
private noncomputable def box1210 : List (Fin 31) := [0,4,11,17,22,25,27]
private noncomputable def pos183 := box1210 :: pos181
private noncomputable def neg183 := box1210 :: neg164
private noncomputable def mask183 := fullMask 1 box1210 ||| mask181
private theorem eq183 : fullUnion 1 pos183 = mask183 := congrArg (fun a => fullMask 1 box1210 ||| a) eq181
private noncomputable def box1211 : List (Fin 31) := [1,5,8,10,21,25,26]
private noncomputable def pos184 := box1211 :: pos181
private noncomputable def neg184 := box1211 :: neg183
private noncomputable def mask184 := fullMask 1 box1211 ||| mask181
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1211 ||| a) eq181
private noncomputable def box1212 : List (Fin 31) := [2,7,12,17,20,22,29]
private noncomputable def box1213 : List (Fin 31) := [2,4,11,18,20,28,29]
private noncomputable def box1214 : List (Fin 31) := [2,4,10,16,20,27,30]
private noncomputable def box1215 : List (Fin 31) := [3,9,13,15,19,20,30]
private noncomputable def box1216 : List (Fin 31) := [4,7,13,17,18,20,30]
private noncomputable def box1217 : List (Fin 31) := [4,7,14,16,18,20,30]
private noncomputable def box1218 : List (Fin 31) := [4,6,12,15,18,23,29]
private noncomputable def box1219 : List (Fin 31) := [3,8,12,15,17,23,29]
private noncomputable def box1220 : List (Fin 31) := [4,9,11,14,17,23,29]
private noncomputable def box1221 : List (Fin 31) := [2,7,11,15,18,24,30]
private noncomputable def box1222 : List (Fin 31) := [2,9,13,15,17,23,30]
private noncomputable def box1223 : List (Fin 31) := [2,6,14,18,20,23,28]
private noncomputable def box1224 : List (Fin 31) := [2,7,12,14,20,23,30]
private noncomputable def box1225 : List (Fin 31) := [3,7,9,15,20,24,29]
private noncomputable def box1226 : List (Fin 31) := [3,7,13,16,18,22,29]
private noncomputable def box1227 : List (Fin 31) := [3,9,12,14,17,22,30]
private noncomputable def box1228 : List (Fin 31) := [3,7,13,15,18,24,28]
private noncomputable def box1229 : List (Fin 31) := [4,8,12,14,19,22,28]
private noncomputable def box1230 : List (Fin 31) := [2,9,14,16,18,22,29]
private noncomputable def leaf185 : SignCertificate.Tree 31 := .leaf [(403,box1212),(6510,box1211),(3162,box1116),(372,box1213),(186,box1214),(4030,box8),(930,box1215),(310,box1216),(992,box1217),(2077,box1218),(403,box1219),(1023,box1220),(899,box1221),(1116,box1222),(403,box1223),(1984,box1224),(930,box1225),(837,box1226),(93,box1227),(155,box1228),(1550,box1229),(465,box1230)] [] 6510
private theorem checked185 : leaf185.checkCount tally 6 593775 mask181 pos181 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 30 6 pos181 neg184 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf185 thresholdOK eq181 checked185
private noncomputable def box1231 : List (Fin 31) := [5,8,10,12,16,19,23]
private noncomputable def pos186 := box1231 :: pos184
private noncomputable def neg186 := box1231 :: neg183
private noncomputable def mask186 : Nat := unionDigits% 31 1 1 mask169 [4,8,9,14,15,18,23] [4,5,7,9,14,22,30] [2,5,8,12,15,20,30] [4,7,8,10,14,20,29] [3,5,10,13,17,20,25] [1,4,7,8,12,29,30] [1,5,8,10,21,25,26] [5,8,10,12,16,19,23]
private theorem cached186 : fullMask 1 box1231 ||| mask184 = mask186 := by decide +kernel
private theorem eq186 : fullUnion 1 pos186 = mask186 := (congrArg (fun a => fullMask 1 box1231 ||| a) eq184).trans cached186
private noncomputable def box1232 : List (Fin 31) := [1,6,9,13,25,29,30]
private noncomputable def box1233 : List (Fin 31) := [2,6,9,15,19,26,30]
private noncomputable def box1234 : List (Fin 31) := [2,7,8,14,20,28,30]
private noncomputable def box1235 : List (Fin 31) := [2,4,9,15,21,29,30]
private noncomputable def box1236 : List (Fin 31) := [2,6,7,15,22,28,30]
private noncomputable def box1237 : List (Fin 31) := [4,7,9,14,20,24,29]
private noncomputable def box1238 : List (Fin 31) := [4,7,9,15,18,25,29]
private noncomputable def box1239 : List (Fin 31) := [2,9,12,14,18,25,29]
private noncomputable def box1240 : List (Fin 31) := [2,6,12,15,20,24,29]
private noncomputable def box1241 : List (Fin 31) := [1,6,13,15,22,24,30]
private noncomputable def box1242 : List (Fin 31) := [3,6,9,14,19,25,30]
private noncomputable def box1243 : List (Fin 31) := [2,7,9,14,23,24,30]
private noncomputable def leaf187 : SignCertificate.Tree 31 := .leaf [(620,box1116),(651,box1231),(31,box1232),(31,box1233),(62,box1234),(155,box1235),(124,box1236),(93,box1237),(155,box1238),(248,box8),(248,box1210),(31,box1239),(31,box1240),(155,box172),(155,box1241),(31,box1242),(62,box1243)] [] 651
private theorem checked187 : leaf187.checkCount tally 6 593775 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 30 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1244 : List (Fin 31) := [1,3,9,12,18,24,30]
private noncomputable def pos188 := box1244 :: pos186
private noncomputable def neg188 := box1244 :: neg183
private noncomputable def mask188 := fullMask 1 box1244 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1244 ||| a) eq186
private noncomputable def box1245 : List (Fin 31) := [2,7,14,16,21,23,27]
private noncomputable def box1246 : List (Fin 31) := [2,8,13,16,20,22,28]
private noncomputable def box1247 : List (Fin 31) := [5,6,11,14,20,23,28]
private noncomputable def box1248 : List (Fin 31) := [2,6,11,15,19,25,29]
private noncomputable def box1249 : List (Fin 31) := [2,8,13,17,19,22,28]
private noncomputable def box1250 : List (Fin 31) := [5,7,10,15,17,23,29]
private noncomputable def box1251 : List (Fin 31) := [2,8,10,14,20,25,29]
private noncomputable def box1252 : List (Fin 31) := [2,7,10,14,19,26,29]
private noncomputable def box1253 : List (Fin 31) := [4,6,10,14,20,23,29]
private noncomputable def box1254 : List (Fin 31) := [5,7,13,15,21,22,26]
private noncomputable def box1255 : List (Fin 31) := [4,8,13,15,20,22,26]
private noncomputable def box1256 : List (Fin 31) := [5,8,9,15,19,23,28]
private noncomputable def box1257 : List (Fin 31) := [5,8,13,16,19,21,26]
private noncomputable def box1258 : List (Fin 31) := [5,7,11,15,20,22,27]
private noncomputable def box1259 : List (Fin 31) := [5,6,8,15,21,26,28]
private noncomputable def leaf189 : SignCertificate.Tree 31 := .leaf [(124,box1116),(434,box1244),(124,box1245),(62,box1246),(31,box1247),(31,box1248),(62,box1249),(124,box1210),(186,box8),(124,box1250),(93,box1251),(62,box1252),(124,box1253),(62,box1254),(62,box1255),(31,box1256),(62,box1257),(62,box1258),(62,box1259)] [] 434
private theorem checked189 : leaf189.checkCount tally 6 593775 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 30 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1260 : List (Fin 31) := [1,2,5,13,22,26,30]
private noncomputable def pos190 := box1260 :: pos188
private noncomputable def neg190 := box1260 :: neg183
private noncomputable def mask190 := fullMask 1 box1260 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1260 ||| a) eq188
private noncomputable def box1261 : List (Fin 31) := [3,9,13,15,21,24,25]
private noncomputable def box1262 : List (Fin 31) := [4,10,14,17,19,21,25]
private noncomputable def box1263 : List (Fin 31) := [4,7,9,14,20,23,29]
private noncomputable def box1264 : List (Fin 31) := [7,8,12,14,17,21,28]
private noncomputable def box1265 : List (Fin 31) := [5,9,12,16,17,21,27]
private noncomputable def box1266 : List (Fin 31) := [7,9,10,15,17,23,27]
private noncomputable def box1267 : List (Fin 31) := [8,10,12,15,17,20,27]
private noncomputable def box1268 : List (Fin 31) := [3,6,10,16,18,24,29]
private noncomputable def box1269 : List (Fin 31) := [4,9,12,16,18,21,27]
private noncomputable def box1270 : List (Fin 31) := [4,8,10,15,18,25,27]
private noncomputable def box1271 : List (Fin 31) := [3,8,11,15,19,21,29]
private noncomputable def box1272 : List (Fin 31) := [3,8,12,15,19,23,27]
private noncomputable def box1273 : List (Fin 31) := [3,7,9,14,19,25,29]
private noncomputable def box1274 : List (Fin 31) := [3,7,12,14,18,23,29]
private noncomputable def box1275 : List (Fin 31) := [3,8,10,13,21,23,29]
private noncomputable def box1276 : List (Fin 31) := [8,9,12,17,18,21,25]
private noncomputable def leaf191 : SignCertificate.Tree 31 := .leaf [(31,box1116),(651,box1260),(589,box8),(31,box1261),(31,box1210),(124,box1262),(155,box359),(155,box1263),(62,box1264),(31,box1265),(62,box1266),(31,box1267),(31,box1268),(124,box1269),(217,box1270),(62,box1271),(93,box1272),(93,box1273),(124,box1274),(31,box1275),(155,box1276)] [] 651
private theorem checked191 : leaf191.checkCount tally 6 593775 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 30 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1277 : List (Fin 31) := [1,4,12,15,17,20,29]
private noncomputable def pos192 := box1277 :: pos190
private noncomputable def neg192 := box1277 :: neg183
private noncomputable def mask192 := fullMask 1 box1277 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1277 ||| a) eq190
private noncomputable def box1278 : List (Fin 31) := [2,6,11,14,20,23,30]
private noncomputable def box1279 : List (Fin 31) := [6,7,10,13,19,25,27]
private noncomputable def box1280 : List (Fin 31) := [3,7,9,16,21,25,27]
private noncomputable def box1281 : List (Fin 31) := [2,7,10,16,21,25,27]
private noncomputable def box1282 : List (Fin 31) := [3,6,11,16,19,24,27]
private noncomputable def box1283 : List (Fin 31) := [2,7,9,17,19,23,30]
private noncomputable def box1284 : List (Fin 31) := [5,7,10,14,22,24,26]
private noncomputable def box1285 : List (Fin 31) := [3,7,9,14,21,25,28]
private noncomputable def box1286 : List (Fin 31) := [3,8,10,13,18,23,30]
private noncomputable def box1287 : List (Fin 31) := [5,8,10,14,18,24,27]
private noncomputable def box1288 : List (Fin 31) := [5,8,9,13,19,24,28]
private noncomputable def box1289 : List (Fin 31) := [2,6,8,13,22,27,30]
private noncomputable def box1290 : List (Fin 31) := [2,6,9,13,23,25,30]
private noncomputable def box1291 : List (Fin 31) := [2,5,8,14,22,27,30]
private noncomputable def box1292 : List (Fin 31) := [5,8,10,16,20,22,26]
private noncomputable def box1293 : List (Fin 31) := [5,7,10,16,20,23,26]
private noncomputable def box1294 : List (Fin 31) := [2,8,11,19,22,23,26]
private noncomputable def box1295 : List (Fin 31) := [2,8,11,14,19,22,30]
private noncomputable def leaf193 : SignCertificate.Tree 31 := .leaf [(93,box726),(31,box1278),(620,box1116),(3038,box1277),(31,box1279),(341,box1280),(310,box1281),(93,box1282),(1674,box8),(341,box1283),(651,box1284),(1116,box1285),(868,box1286),(465,box1287),(155,box1288),(31,box1289),(1085,box1290),(403,box1291),(372,box1292),(248,box1293),(465,box1294),(279,box1295),(744,box1210)] [] 3038
private theorem checked193 : leaf193.checkCount tally 6 593775 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 30 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1296 : List (Fin 31) := [2,5,8,10,18,26,29]
private noncomputable def pos194 := box1296 :: pos192
private noncomputable def neg194 := box1296 :: neg183
private noncomputable def mask194 := fullMask 1 box1296 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1296 ||| a) eq192
private noncomputable def box1297 : List (Fin 31) := [7,9,13,14,15,20,30]
private noncomputable def box1298 : List (Fin 31) := [3,7,12,15,20,21,28]
private noncomputable def box1299 : List (Fin 31) := [3,7,11,14,19,23,28]
private noncomputable def box1300 : List (Fin 31) := [2,7,13,15,21,23,27]
private noncomputable def box1301 : List (Fin 31) := [1,7,12,15,21,23,30]
private noncomputable def box1302 : List (Fin 31) := [4,10,14,15,19,23,24]
private noncomputable def box1303 : List (Fin 31) := [4,9,12,16,20,21,25]
private noncomputable def box1304 : List (Fin 31) := [3,6,9,14,20,23,30]
private noncomputable def box1305 : List (Fin 31) := [3,8,9,14,19,22,30]
private noncomputable def box1306 : List (Fin 31) := [3,9,11,14,17,21,30]
private noncomputable def leaf195 : SignCertificate.Tree 31 := .leaf [(31,box1297),(31,box1116),(186,box8),(155,box1210),(186,box1296),(31,box1298),(31,box1299),(31,box1300),(62,box1301),(31,box1302),(31,box1075),(31,box1303),(62,box1304),(31,box1305),(31,box1306)] [] 217
private theorem checked195 : leaf195.checkCount tally 6 593775 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 30 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1307 : List (Fin 31) := [3,7,12,13,15,21,27]
private noncomputable def pos196 := box1307 :: pos194
private noncomputable def neg196 := box1307 :: neg183
private noncomputable def mask196 := fullMask 1 box1307 ||| mask194
private theorem eq196 : fullUnion 1 pos196 = mask196 := congrArg (fun a => fullMask 1 box1307 ||| a) eq194
private noncomputable def box1308 : List (Fin 31) := [2,5,9,17,22,25,28]
private noncomputable def box1309 : List (Fin 31) := [1,5,13,18,21,23,29]
private noncomputable def box1310 : List (Fin 31) := [4,9,10,15,19,22,26]
private noncomputable def box1311 : List (Fin 31) := [2,8,9,13,19,25,30]
private noncomputable def box1312 : List (Fin 31) := [2,4,9,18,20,25,30]
private noncomputable def box1313 : List (Fin 31) := [2,8,10,14,18,23,30]
private noncomputable def box1314 : List (Fin 31) := [4,5,8,17,19,25,29]
private noncomputable def box1315 : List (Fin 31) := [1,7,10,17,22,23,29]
private noncomputable def box1316 : List (Fin 31) := [1,5,9,17,23,26,29]
private noncomputable def box1317 : List (Fin 31) := [2,6,9,14,20,24,30]
private noncomputable def box1318 : List (Fin 31) := [4,5,10,14,20,22,30]
private noncomputable def box1319 : List (Fin 31) := [1,5,10,15,22,25,30]
private noncomputable def box1320 : List (Fin 31) := [1,8,14,18,20,24,26]
private noncomputable def box1321 : List (Fin 31) := [3,8,12,16,18,22,26]
private noncomputable def box1322 : List (Fin 31) := [4,6,9,14,19,23,29]
private noncomputable def box1323 : List (Fin 31) := [2,8,10,15,20,22,29]
private noncomputable def box1324 : List (Fin 31) := [2,6,8,18,21,24,29]
private noncomputable def box1325 : List (Fin 31) := [1,6,10,16,20,26,29]
private noncomputable def box1326 : List (Fin 31) := [4,6,8,18,20,22,29]
private noncomputable def box1327 : List (Fin 31) := [2,5,10,17,21,22,30]
private noncomputable def box1328 : List (Fin 31) := [2,4,8,18,22,25,30]
private noncomputable def leaf197 : SignCertificate.Tree 31 := .leaf [(186,box1308),(31,box1309),(2728,box8),(1178,box1210),(3720,box1307),(403,box1310),(155,box1311),(682,box1312),(1116,box1313),(155,box1314),(310,box1315),(1984,box1316),(31,box1317),(279,box1318),(248,box1319),(930,box748),(1085,box1320),(186,box1321),(465,box1322),(279,box1323),(62,box1324),(248,box1325),(372,box1326),(93,box1327),(372,box1328)] [] 3906
private theorem checked197 : leaf197.checkCount tally 6 593775 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 30 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1329 : List (Fin 31) := [4,8,9,15,18,23,26]
private noncomputable def pos198 := box1329 :: pos196
private noncomputable def neg198 := box1329 :: neg183
private noncomputable def mask198 := fullMask 1 box1329 ||| mask196
private theorem eq198 : fullUnion 1 pos198 = mask198 := congrArg (fun a => fullMask 1 box1329 ||| a) eq196
private noncomputable def box1330 : List (Fin 31) := [1,5,9,14,22,26,30]
private noncomputable def box1331 : List (Fin 31) := [2,7,10,13,21,23,29]
private noncomputable def box1332 : List (Fin 31) := [4,7,10,14,17,23,28]
private noncomputable def box1333 : List (Fin 31) := [5,8,10,13,16,22,29]
private noncomputable def box1334 : List (Fin 31) := [4,7,12,15,19,22,25]
private noncomputable def box1335 : List (Fin 31) := [3,5,11,14,19,22,30]
private noncomputable def box1336 : List (Fin 31) := [2,6,9,14,18,25,30]
private noncomputable def box1337 : List (Fin 31) := [1,8,11,14,20,24,29]
private noncomputable def box1338 : List (Fin 31) := [1,8,10,14,20,23,30]
private noncomputable def box1339 : List (Fin 31) := [1,8,12,15,20,22,29]
private noncomputable def box1340 : List (Fin 31) := [4,7,11,12,16,23,30]
private noncomputable def box1341 : List (Fin 31) := [4,5,9,15,19,23,29]
private noncomputable def box1342 : List (Fin 31) := [4,5,9,12,19,25,30]
private noncomputable def box1343 : List (Fin 31) := [1,5,13,16,21,23,29]
private noncomputable def box1344 : List (Fin 31) := [4,5,8,13,19,25,30]
private noncomputable def box1345 : List (Fin 31) := [1,5,9,17,20,25,30]
private noncomputable def box1346 : List (Fin 31) := [4,5,11,13,20,23,29]
private noncomputable def box1347 : List (Fin 31) := [3,7,11,12,19,23,29]
private noncomputable def box1348 : List (Fin 31) := [5,7,12,14,17,22,27]
private noncomputable def box1349 : List (Fin 31) := [3,7,10,12,17,24,30]
private noncomputable def box1350 : List (Fin 31) := [3,7,10,14,20,23,27]
private noncomputable def box1351 : List (Fin 31) := [5,7,12,15,18,22,25]
private noncomputable def box1352 : List (Fin 31) := [1,4,10,14,21,27,30]
private noncomputable def box1353 : List (Fin 31) := [4,7,9,13,19,21,30]
private noncomputable def box1354 : List (Fin 31) := [4,7,9,14,20,21,29]
private noncomputable def leaf199 : SignCertificate.Tree 31 := .leaf [(8122,box1330),(21018,box1210),(75423,box1116),(68851,box8),(22692,box1331),(10416,box1332),(6882,box1333),(31,box1334),(4526,box1335),(56575,box1336),(46159,box784),(496,box1337),(6417,box1338),(51832,box1339),(2573,box1340),(41881,box1329),(4712,box1341),(310,box1342),(961,box1343),(17918,box1344),(2604,box1345),(217,box1346),(27745,box1347),(6045,box1348),(9920,box1349),(7812,box1350),(26970,box1351),(15128,box1352),(1333,box1353),(9889,box1354)] [] 125426
private theorem checked199 : leaf199.checkCount tally 6 593775 mask196 pos196 neg198 := by decide +kernel
private theorem ok199 : SignCertificate.Excludes 30 6 pos196 neg198 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf199 thresholdOK eq196 checked199
private noncomputable def box1355 : List (Fin 31) := [1,5,10,13,21,22,29]
private noncomputable def box1356 : List (Fin 31) := [1,5,10,13,15,28,29]
private noncomputable def box1357 : List (Fin 31) := [1,5,10,12,16,28,29]
private noncomputable def box1358 : List (Fin 31) := [1,5,9,19,20,22,26]
private noncomputable def box1359 : List (Fin 31) := [1,5,9,16,17,27,28]
private noncomputable def box1360 : List (Fin 31) := [1,6,7,12,21,25,29]
private noncomputable def box1361 : List (Fin 31) := [2,5,11,14,18,22,28]
private noncomputable def box1362 : List (Fin 31) := [0,5,11,14,17,26,30]
private noncomputable def box1363 : List (Fin 31) := [0,5,11,17,20,24,27]
private noncomputable def box1364 : List (Fin 31) := [2,4,14,15,19,22,25]
private noncomputable def box1365 : List (Fin 31) := [3,4,14,16,17,23,26]
private noncomputable def leaf200 : SignCertificate.Tree 31 := .leaf [(186,box1355),(31,box1356),(31,box1357),(93,box1358),(93,box1359),(62,box1360),(93,box1361),(93,box1362),(124,box1363),(124,box1364),(31,box1365)] [] 217
private theorem checked200 : leaf200.checkCount tally 6 593775 mask198 pos198 neg183 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 30 6 pos198 neg183 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf200 thresholdOK eq198 checked200
private theorem ok198 : SignCertificate.Excludes 30 6 pos196 neg183 := SignCertificate.splitExcludes box1329 (by decide) ok200 ok199
private theorem ok196 : SignCertificate.Excludes 30 6 pos194 neg183 := SignCertificate.splitExcludes box1307 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 30 6 pos192 neg183 := SignCertificate.splitExcludes box1296 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 30 6 pos190 neg183 := SignCertificate.splitExcludes box1277 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 30 6 pos188 neg183 := SignCertificate.splitExcludes box1260 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 30 6 pos186 neg183 := SignCertificate.splitExcludes box1244 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 30 6 pos184 neg183 := SignCertificate.splitExcludes box1231 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 30 6 pos181 neg183 := SignCertificate.splitExcludes box1211 (by decide) ok186 ok185
private noncomputable def box1366 : List (Fin 31) := [2,4,7,12,20,25,27]
private noncomputable def pos201 := box1366 :: pos183
private noncomputable def neg201 := box1366 :: neg164
private noncomputable def mask201 : Nat := unionDigits% 31 1 1 mask169 [4,8,9,14,15,18,23] [4,5,7,9,14,22,30] [2,5,8,12,15,20,30] [4,7,8,10,14,20,29] [3,5,10,13,17,20,25] [1,4,7,8,12,29,30] [0,4,11,17,22,25,27] [2,4,7,12,20,25,27]
private theorem cached201 : fullMask 1 box1366 ||| mask183 = mask201 := by decide +kernel
private theorem eq201 : fullUnion 1 pos201 = mask201 := (congrArg (fun a => fullMask 1 box1366 ||| a) eq183).trans cached201
private noncomputable def box1367 : List (Fin 31) := [5,9,12,15,18,22,26]
private noncomputable def box1368 : List (Fin 31) := [1,10,14,15,20,22,30]
private noncomputable def box1369 : List (Fin 31) := [1,9,10,17,21,23,30]
private noncomputable def box1370 : List (Fin 31) := [3,7,10,14,18,23,30]
private noncomputable def box1371 : List (Fin 31) := [5,8,9,15,17,22,30]
private noncomputable def box1372 : List (Fin 31) := [5,8,10,13,18,23,29]
private noncomputable def box1373 : List (Fin 31) := [3,8,13,15,17,22,29]
private noncomputable def box1374 : List (Fin 31) := [1,8,13,15,20,23,30]
private noncomputable def leaf202 : SignCertificate.Tree 31 := .leaf [(93,box1116),(93,box1367),(248,box1366),(31,box1368),(62,box1369),(217,box8),(62,box1370),(31,box1371),(62,box1372),(31,box1373),(31,box1374)] [] 217
private theorem checked202 : leaf202.checkCount tally 6 593775 mask183 pos183 neg201 := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 30 6 pos183 neg201 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf202 thresholdOK eq183 checked202
private noncomputable def box1375 : List (Fin 31) := [1,7,11,15,18,22,25]
private noncomputable def pos203 := box1375 :: pos201
private noncomputable def neg203 := box1375 :: neg164
private noncomputable def mask203 := fullMask 1 box1375 ||| mask201
private theorem eq203 : fullUnion 1 pos203 = mask203 := congrArg (fun a => fullMask 1 box1375 ||| a) eq201
private noncomputable def box1376 : List (Fin 31) := [4,8,10,16,17,23,28]
private noncomputable def box1377 : List (Fin 31) := [4,6,9,14,19,25,29]
private noncomputable def box1378 : List (Fin 31) := [4,6,11,13,20,23,29]
private noncomputable def box1379 : List (Fin 31) := [3,4,10,14,20,27,30]
private noncomputable def box1380 : List (Fin 31) := [3,5,10,14,20,24,30]
private noncomputable def box1381 : List (Fin 31) := [2,5,8,14,21,28,30]
private noncomputable def box1382 : List (Fin 31) := [4,5,10,13,19,28,29]
private noncomputable def box1383 : List (Fin 31) := [2,9,10,14,20,24,29]
private noncomputable def box1384 : List (Fin 31) := [4,6,10,19,20,23,27]
private noncomputable def box1385 : List (Fin 31) := [3,6,9,17,20,23,29]
private noncomputable def box1386 : List (Fin 31) := [4,7,8,13,20,27,29]
private noncomputable def box1387 : List (Fin 31) := [4,8,9,13,20,22,30]
private noncomputable def box1388 : List (Fin 31) := [2,5,9,13,21,27,30]
private noncomputable def box1389 : List (Fin 31) := [4,8,10,14,21,23,27]
private noncomputable def box1390 : List (Fin 31) := [4,5,8,14,23,26,29]
private noncomputable def leaf204 : SignCertificate.Tree 31 := .leaf [(899,box1116),(2697,box1375),(372,box1376),(155,box1377),(1271,box8),(93,box1378),(341,box1379),(465,box1380),(403,box1381),(186,box1382),(434,box1383),(31,box1384),(620,box1385),(31,box1386),(155,box1387),(806,box1388),(62,box1389),(310,box1390),(279,box248)] [] 2170
private theorem checked204 : leaf204.checkCount tally 6 593775 mask201 pos201 neg203 := by decide +kernel
private theorem ok204 : SignCertificate.Excludes 30 6 pos201 neg203 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf204 thresholdOK eq201 checked204
private noncomputable def box1391 : List (Fin 31) := [1,3,5,14,22,25,30]
private noncomputable def pos205 := box1391 :: pos203
private noncomputable def neg205 := box1391 :: neg164
private noncomputable def mask205 := fullMask 1 box1391 ||| mask203
private theorem eq205 : fullUnion 1 pos205 = mask205 := congrArg (fun a => fullMask 1 box1391 ||| a) eq203
private noncomputable def box1392 : List (Fin 31) := [4,10,12,13,18,23,27]
private noncomputable def box1393 : List (Fin 31) := [6,9,11,13,17,23,27]
private noncomputable def box1394 : List (Fin 31) := [5,8,11,15,16,21,29]
private noncomputable def box1395 : List (Fin 31) := [2,7,9,13,20,27,29]
private noncomputable def box1396 : List (Fin 31) := [2,8,12,17,20,23,27]
private noncomputable def box1397 : List (Fin 31) := [2,7,9,14,20,26,29]
private noncomputable def box1398 : List (Fin 31) := [2,7,9,15,19,26,29]
private noncomputable def box1399 : List (Fin 31) := [6,7,10,17,18,20,29]
private noncomputable def box1400 : List (Fin 31) := [6,8,12,15,18,21,26]
private noncomputable def box1401 : List (Fin 31) := [4,7,12,15,17,21,29]
private noncomputable def box1402 : List (Fin 31) := [4,9,10,13,18,22,29]
private noncomputable def box1403 : List (Fin 31) := [7,9,10,16,17,23,26]
private noncomputable def box1404 : List (Fin 31) := [4,7,9,13,18,23,30]
private noncomputable def box1405 : List (Fin 31) := [4,8,10,13,18,24,28]
private noncomputable def box1406 : List (Fin 31) := [4,10,11,17,19,21,26]
private noncomputable def box1407 : List (Fin 31) := [7,10,11,17,18,21,25]
private noncomputable def box1408 : List (Fin 31) := [4,7,10,16,19,23,27]
private noncomputable def box1409 : List (Fin 31) := [4,9,13,16,18,20,27]
private noncomputable def leaf206 : SignCertificate.Tree 31 := .leaf [(124,box1392),(31,box1393),(1457,box1391),(372,box1116),(62,box1394),(1209,box8),(341,box1395),(434,box192),(527,box1396),(62,box1397),(155,box1398),(31,box1399),(651,box1400),(217,box1401),(217,box1402),(124,box1403),(62,box1404),(310,box1405),(155,box1406),(62,box1407),(62,box1408),(62,box1409)] [] 1519
private theorem checked206 : leaf206.checkCount tally 6 593775 mask203 pos203 neg205 := by decide +kernel
private theorem ok206 : SignCertificate.Excludes 30 6 pos203 neg205 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf206 thresholdOK eq203 checked206
private noncomputable def box1410 : List (Fin 31) := [2,5,9,14,18,22,30]
private noncomputable def pos207 := box1410 :: pos205
private noncomputable def neg207 := box1410 :: neg164
private noncomputable def mask207 := fullMask 1 box1410 ||| mask205
private theorem eq207 : fullUnion 1 pos207 = mask207 := congrArg (fun a => fullMask 1 box1410 ||| a) eq205
private noncomputable def box1411 : List (Fin 31) := [3,6,11,13,20,23,29]
private noncomputable def box1412 : List (Fin 31) := [3,6,8,15,20,23,30]
private noncomputable def box1413 : List (Fin 31) := [4,7,8,11,21,25,30]
private noncomputable def box1414 : List (Fin 31) := [4,8,11,15,21,23,25]
private noncomputable def box1415 : List (Fin 31) := [3,7,10,14,17,24,29]
private noncomputable def box1416 : List (Fin 31) := [4,7,10,12,18,24,29]
private noncomputable def box1417 : List (Fin 31) := [4,8,9,12,20,25,28]
private noncomputable def box1418 : List (Fin 31) := [4,8,12,14,15,23,29]
private noncomputable def box1419 : List (Fin 31) := [4,8,10,12,17,26,28]
private noncomputable def box1420 : List (Fin 31) := [6,8,10,12,15,25,29]
private noncomputable def box1421 : List (Fin 31) := [2,7,10,12,23,25,29]
private noncomputable def box1422 : List (Fin 31) := [1,8,10,16,20,25,29]
private noncomputable def box1423 : List (Fin 31) := [4,7,10,13,18,23,29]
private noncomputable def box1424 : List (Fin 31) := [4,7,12,13,16,23,29]
private noncomputable def box1425 : List (Fin 31) := [1,8,12,16,20,23,29]
private noncomputable def box1426 : List (Fin 31) := [4,7,10,16,20,23,26]
private noncomputable def box1427 : List (Fin 31) := [5,7,12,15,19,23,25]
private noncomputable def box1428 : List (Fin 31) := [4,7,9,12,21,23,29]
private noncomputable def box1429 : List (Fin 31) := [1,8,12,15,20,24,29]
private noncomputable def box1430 : List (Fin 31) := [4,7,10,15,20,22,27]
private noncomputable def leaf208 : SignCertificate.Tree 31 := .leaf [(31,box1411),(1922,box8),(1922,box1116),(217,box1412),(2046,box1410),(124,box1413),(310,box1414),(217,box1415),(62,box1416),(372,box1417),(124,box1418),(93,box1419),(217,box1420),(341,box1421),(155,box1422),(403,box1423),(31,box1424),(62,box1425),(372,box1426),(341,box1427),(31,box1428),(713,box1429),(465,box1430)] [] 2387
private theorem checked208 : leaf208.checkCount tally 6 593775 mask205 pos205 neg207 := by decide +kernel
private theorem ok208 : SignCertificate.Excludes 30 6 pos205 neg207 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf208 thresholdOK eq205 checked208
private noncomputable def box1431 : List (Fin 31) := [4,7,9,12,18,23,29]
private noncomputable def pos209 := box1431 :: pos207
private noncomputable def neg209 := box1431 :: neg164
private noncomputable def mask209 := fullMask 1 box1431 ||| mask207
private theorem eq209 : fullUnion 1 pos209 = mask209 := congrArg (fun a => fullMask 1 box1431 ||| a) eq207
private noncomputable def box1432 : List (Fin 31) := [1,5,9,15,19,28,30]
private noncomputable def box1433 : List (Fin 31) := [1,7,10,16,20,23,30]
private noncomputable def box1434 : List (Fin 31) := [4,7,9,14,19,22,28]
private noncomputable def box1435 : List (Fin 31) := [2,7,8,15,20,24,30]
private noncomputable def box1436 : List (Fin 31) := [2,5,10,14,21,24,30]
private noncomputable def box1437 : List (Fin 31) := [2,5,10,15,20,25,29]
private noncomputable def box1438 : List (Fin 31) := [3,5,8,15,20,25,29]
private noncomputable def box1439 : List (Fin 31) := [3,9,12,14,20,22,25]
private noncomputable def box1440 : List (Fin 31) := [4,8,11,14,20,22,25]
private noncomputable def box1441 : List (Fin 31) := [5,8,11,14,18,22,25]
private noncomputable def box1442 : List (Fin 31) := [2,8,10,15,18,23,29]
private noncomputable def box1443 : List (Fin 31) := [1,6,8,14,22,26,30]
private noncomputable def box1444 : List (Fin 31) := [5,8,9,12,16,22,30]
private noncomputable def box1445 : List (Fin 31) := [4,8,10,14,16,20,30]
private noncomputable def box1446 : List (Fin 31) := [2,8,13,15,19,23,26]
private noncomputable def box1447 : List (Fin 31) := [1,5,10,13,20,27,30]
private noncomputable def box1448 : List (Fin 31) := [3,6,10,15,20,23,27]
private noncomputable def box1449 : List (Fin 31) := [2,6,9,15,21,23,30]
private noncomputable def box1450 : List (Fin 31) := [4,7,9,12,17,23,30]
private noncomputable def box1451 : List (Fin 31) := [3,7,12,15,19,22,26]
private noncomputable def box1452 : List (Fin 31) := [1,4,9,14,22,28,30]
private noncomputable def box1453 : List (Fin 31) := [5,7,12,14,18,22,25]
private noncomputable def box1454 : List (Fin 31) := [4,8,12,16,18,22,24]
private noncomputable def box1455 : List (Fin 31) := [2,8,9,12,19,25,30]
private noncomputable def leaf210 : SignCertificate.Tree 31 := .leaf [(31,box1432),(1085,box1116),(992,box8),(62,box1433),(124,box1434),(434,box1431),(124,box1435),(93,box1436),(496,box1437),(31,box1438),(93,box1439),(186,box1440),(124,box1441),(341,box1442),(124,box1443),(62,box1444),(93,box1445),(62,box1446),(155,box1447),(62,box1448),(124,box1449),(217,box1450),(31,box1451),(155,box1452),(310,box1453),(93,box1454),(62,box1455)] [] 1302
private theorem checked210 : leaf210.checkCount tally 6 593775 mask207 pos207 neg209 := by decide +kernel
private theorem ok210 : SignCertificate.Excludes 30 6 pos207 neg209 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf210 thresholdOK eq207 checked210
private noncomputable def box1456 : List (Fin 31) := [1,3,5,11,21,27,28]
private noncomputable def box1457 : List (Fin 31) := [1,2,10,15,21,25,27]
private noncomputable def box1458 : List (Fin 31) := [0,7,15,16,19,21,23]
private noncomputable def box1459 : List (Fin 31) := [5,7,10,13,15,17,20]
private noncomputable def box1460 : List (Fin 31) := [0,7,13,17,20,21,23]
private noncomputable def leaf211 : SignCertificate.Tree 31 := .leaf [(744,box1456),(868,box1457),(248,box1458),(620,box1459),(403,box1460)] [] 651
private theorem checked211 : leaf211.checkCount tally 6 593775 mask209 pos209 neg164 := by decide +kernel
private theorem ok211 : SignCertificate.Excludes 30 6 pos209 neg164 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf211 thresholdOK eq209 checked211
private theorem ok209 : SignCertificate.Excludes 30 6 pos207 neg164 := SignCertificate.splitExcludes box1431 (by decide) ok211 ok210
private theorem ok207 : SignCertificate.Excludes 30 6 pos205 neg164 := SignCertificate.splitExcludes box1410 (by decide) ok209 ok208
private theorem ok205 : SignCertificate.Excludes 30 6 pos203 neg164 := SignCertificate.splitExcludes box1391 (by decide) ok207 ok206
private theorem ok203 : SignCertificate.Excludes 30 6 pos201 neg164 := SignCertificate.splitExcludes box1375 (by decide) ok205 ok204
private theorem ok201 : SignCertificate.Excludes 30 6 pos183 neg164 := SignCertificate.splitExcludes box1366 (by decide) ok203 ok202
private theorem ok183 : SignCertificate.Excludes 30 6 pos181 neg164 := SignCertificate.splitExcludes box1210 (by decide) ok201 ok184
private theorem ok181 : SignCertificate.Excludes 30 6 pos179 neg164 := SignCertificate.splitExcludes box1201 (by decide) ok183 ok182
private theorem ok179 : SignCertificate.Excludes 30 6 pos177 neg164 := SignCertificate.splitExcludes box1189 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 30 6 pos175 neg164 := SignCertificate.splitExcludes box1182 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 30 6 pos173 neg164 := SignCertificate.splitExcludes box1171 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 30 6 pos171 neg164 := SignCertificate.splitExcludes box1160 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 30 6 pos169 neg164 := SignCertificate.splitExcludes box1149 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 30 6 pos167 neg164 := SignCertificate.splitExcludes box1137 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 30 6 pos165 neg164 := SignCertificate.splitExcludes box1130 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 30 6 pos122 neg164 := SignCertificate.splitExcludes box1117 (by decide) ok167 ok166
private theorem ok164 : SignCertificate.Excludes 30 6 pos122 seedNeg := SignCertificate.splitExcludes box1116 (by decide) region2 ok165
private theorem ok122 : SignCertificate.Excludes 30 6 pos120 seedNeg := SignCertificate.splitExcludes box815 (by decide) ok164 ok123
private theorem ok120 : SignCertificate.Excludes 30 6 pos118 seedNeg := SignCertificate.splitExcludes box805 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 30 6 pos116 seedNeg := SignCertificate.splitExcludes box794 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 30 6 pos0 seedNeg := SignCertificate.splitExcludes box788 (by decide) ok118 ok117
private theorem ok0 : SignCertificate.Excludes 30 6 seedPos seedNeg := SignCertificate.splitExcludes box9 (by decide) ok116 ok1

theorem region3 : SignCertificate.Excludes 30 6 [[3,5,8,10,14,21,26],[1,4,8,12,17,21,29],[2,4,9,13,18,22,26],[0,5,12,14,17,25,28],[0,3,6,10,15,23,29],[0,4,7,15,18,23,26],[1,4,7,11,14,18,21],[0,6,8,12,16,20,27]] [[0,6,11,16,19,24,28]] := ok0

end MMSConjecture.N31K7
