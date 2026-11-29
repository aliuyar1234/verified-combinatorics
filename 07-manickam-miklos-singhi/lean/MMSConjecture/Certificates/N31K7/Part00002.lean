import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N31K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 31) := [0,3,13,17,21,26,27]
private noncomputable def box1 : List (Fin 31) := [0,4,8,16,20,25,29]
private noncomputable def box2 : List (Fin 31) := [2,7,9,13,15,20,25]
private noncomputable def box3 : List (Fin 31) := [1,3,5,10,14,23,30]
private noncomputable def box4 : List (Fin 31) := [1,3,8,13,20,23,27]
private noncomputable def box5 : List (Fin 31) := [0,8,13,14,18,23,27]
private noncomputable def box6 : List (Fin 31) := [3,5,8,10,14,21,26]
private noncomputable def box7 : List (Fin 31) := [1,4,8,12,17,21,29]
private noncomputable def box8 : List (Fin 31) := [2,4,9,13,18,22,26]
private noncomputable def box9 : List (Fin 31) := [0,5,12,14,17,25,28]
private noncomputable def box10 : List (Fin 31) := [0,3,6,10,15,23,29]
private noncomputable def box11 : List (Fin 31) := [0,4,7,15,18,23,26]
private noncomputable def box12 : List (Fin 31) := [1,4,7,11,14,18,21]
private noncomputable def box13 : List (Fin 31) := [0,6,8,12,16,20,27]
private noncomputable def seedPos : List (List (Fin 31)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 31) := [0,6,11,16,19,24,28]
private noncomputable def seedNeg : List (List (Fin 31)) := [box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 31 1 1 zeroMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [0,5,12,14,17,25,28] [2,4,9,13,18,22,26] [1,4,8,12,17,21,29] [3,5,8,10,14,21,26] [0,8,13,14,18,23,27] [1,3,8,13,20,23,27] [1,3,5,10,14,23,30] [2,7,9,13,15,20,25] [0,4,8,16,20,25,29] [0,3,13,17,21,26,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 30 6 ≤ 593775 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1314788 5
private noncomputable def box15 : List (Fin 31) := [0,4,13,17,22,25,28]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 31) := [1,5,7,12,20,24,26]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 31) := [2,10,15,17,18,23,29]
private noncomputable def box18 : List (Fin 31) := [3,9,10,16,18,22,30]
private noncomputable def box19 : List (Fin 31) := [3,9,14,15,16,23,30]
private noncomputable def box20 : List (Fin 31) := [4,9,11,14,17,23,29]
private noncomputable def box21 : List (Fin 31) := [3,10,14,15,19,21,29]
private noncomputable def box22 : List (Fin 31) := [4,10,13,14,18,21,29]
private noncomputable def box23 : List (Fin 31) := [2,9,11,15,19,23,30]
private noncomputable def box24 : List (Fin 31) := [3,8,10,14,19,23,30]
private noncomputable def box25 : List (Fin 31) := [3,8,13,16,18,22,29]
private noncomputable def box26 : List (Fin 31) := [3,8,11,16,18,23,29]
private noncomputable def box27 : List (Fin 31) := [3,8,11,14,18,23,30]
private noncomputable def box28 : List (Fin 31) := [4,8,9,15,18,23,30]
private noncomputable def box29 : List (Fin 31) := [4,8,12,15,17,21,30]
private noncomputable def leaf2 : SignCertificate.Tree 31 := .leaf [(217,box17),(620,box15),(465,box14),(1705,box16),(434,box18),(62,box19),(186,box20),(341,box21),(62,box22),(248,box23),(31,box24),(31,box25),(93,box26),(93,box27),(155,box28),(62,box29)] [] 1085
private theorem checked2 : leaf2.checkCount tally 6 593775 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 30 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box30 : List (Fin 31) := [2,3,8,12,14,20,30]
private noncomputable def pos3 := box30 :: pos1
private noncomputable def neg3 := box30 :: neg0
private noncomputable def mask3 := fullMask 1 box30 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box30 ||| a) eq1
private noncomputable def box31 : List (Fin 31) := [7,9,10,15,18,24,27]
private noncomputable def box32 : List (Fin 31) := [6,8,9,15,22,25,27]
private noncomputable def box33 : List (Fin 31) := [5,9,12,15,20,23,26]
private noncomputable def box34 : List (Fin 31) := [5,7,10,17,21,23,27]
private noncomputable def box35 : List (Fin 31) := [5,9,10,17,20,25,26]
private noncomputable def leaf4 : SignCertificate.Tree 31 := .leaf [(217,box15),(217,box30),(62,box31),(217,box14),(31,box32),(62,box33),(124,box34),(31,box35)] [] 217
private theorem checked4 : leaf4.checkCount tally 6 593775 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 30 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box36 : List (Fin 31) := [3,5,10,14,15,18,23]
private noncomputable def pos5 := box36 :: pos3
private noncomputable def neg5 := box36 :: neg0
private noncomputable def mask5 := fullMask 1 box36 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box36 ||| a) eq3
private noncomputable def box37 : List (Fin 31) := [1,7,9,20,22,26,30]
private noncomputable def box38 : List (Fin 31) := [2,8,10,13,23,27,29]
private noncomputable def box39 : List (Fin 31) := [2,6,8,16,21,27,30]
private noncomputable def box40 : List (Fin 31) := [2,8,12,19,21,26,27]
private noncomputable def box41 : List (Fin 31) := [2,7,11,13,21,25,30]
private noncomputable def box42 : List (Fin 31) := [2,8,9,17,20,27,29]
private noncomputable def box43 : List (Fin 31) := [4,7,9,12,21,27,29]
private noncomputable def leaf6 : SignCertificate.Tree 31 := .leaf [(124,box37),(124,box15),(248,box36),(31,box38),(31,box39),(62,box40),(62,box41),(31,box42),(62,box43),(186,box14)] [] 217
private theorem checked6 : leaf6.checkCount tally 6 593775 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 30 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box44 : List (Fin 31) := [0,4,6,18,22,27,29]
private noncomputable def pos7 := box44 :: pos5
private noncomputable def neg7 := box44 :: neg0
private noncomputable def mask7 := fullMask 1 box44 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box44 ||| a) eq5
private noncomputable def box45 : List (Fin 31) := [3,7,9,12,15,21,26]
private noncomputable def pos8 := box45 :: pos5
private noncomputable def neg8 := box45 :: neg7
private noncomputable def mask8 := fullMask 1 box45 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box45 ||| a) eq5
private noncomputable def box46 : List (Fin 31) := [2,10,11,14,20,23,30]
private noncomputable def box47 : List (Fin 31) := [2,5,10,17,21,25,30]
private noncomputable def box48 : List (Fin 31) := [2,5,14,17,22,23,30]
private noncomputable def box49 : List (Fin 31) := [2,5,12,18,20,24,30]
private noncomputable def leaf9 : SignCertificate.Tree 31 := .leaf [(62,box46),(124,box44),(310,box45),(248,box14),(31,box47),(62,box15),(31,box48),(93,box49)] [] 217
private theorem checked9 : leaf9.checkCount tally 6 593775 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 30 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box50 : List (Fin 31) := [2,8,11,13,16,20,25]
private noncomputable def pos10 := box50 :: pos8
private noncomputable def neg10 := box50 :: neg7
private noncomputable def mask10 := fullMask 1 box50 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box50 ||| a) eq8
private noncomputable def box51 : List (Fin 31) := [1,9,14,15,20,24,30]
private noncomputable def box52 : List (Fin 31) := [5,7,10,15,18,24,28]
private noncomputable def box53 : List (Fin 31) := [2,8,10,15,21,23,30]
private noncomputable def box54 : List (Fin 31) := [1,5,10,21,22,26,30]
private noncomputable def leaf11 : SignCertificate.Tree 31 := .leaf [(310,box44),(403,box50),(62,box51),(93,box52),(31,box53),(31,box14),(31,box54)] [] 217
private theorem checked11 : leaf11.checkCount tally 6 593775 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 30 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box55 : List (Fin 31) := [1,3,9,14,18,22,29]
private noncomputable def pos12 := box55 :: pos10
private noncomputable def neg12 := box55 :: neg7
private noncomputable def mask12 := fullMask 1 box55 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box55 ||| a) eq10
private noncomputable def box56 : List (Fin 31) := [5,8,12,13,19,26,27]
private noncomputable def box57 : List (Fin 31) := [4,7,13,16,21,24,26]
private noncomputable def box58 : List (Fin 31) := [2,7,13,17,22,25,27]
private noncomputable def box59 : List (Fin 31) := [4,7,12,15,21,23,27]
private noncomputable def box60 : List (Fin 31) := [5,8,12,16,17,24,27]
private noncomputable def box61 : List (Fin 31) := [2,6,10,13,21,26,30]
private noncomputable def box62 : List (Fin 31) := [5,8,10,16,21,25,26]
private noncomputable def box63 : List (Fin 31) := [5,8,11,15,21,24,26]
private noncomputable def box64 : List (Fin 31) := [5,6,8,13,20,25,30]
private noncomputable def leaf13 : SignCertificate.Tree 31 := .leaf [(341,box55),(217,box14),(62,box56),(31,box57),(31,box58),(62,box59),(62,box60),(62,box61),(31,box62),(31,box63),(31,box64)] [] 217
private theorem checked13 : leaf13.checkCount tally 6 593775 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 30 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box65 : List (Fin 31) := [1,2,7,10,15,27,30]
private noncomputable def pos14 := box65 :: pos12
private noncomputable def neg14 := box65 :: neg7
private noncomputable def mask14 := fullMask 1 box65 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box65 ||| a) eq12
private noncomputable def box66 : List (Fin 31) := [4,9,14,18,21,22,25]
private noncomputable def box67 : List (Fin 31) := [4,9,12,17,20,22,26]
private noncomputable def box68 : List (Fin 31) := [5,8,13,16,21,23,25]
private noncomputable def box69 : List (Fin 31) := [3,6,9,14,23,25,29]
private noncomputable def box70 : List (Fin 31) := [3,5,13,18,20,23,29]
private noncomputable def box71 : List (Fin 31) := [5,8,12,14,21,24,26]
private noncomputable def box72 : List (Fin 31) := [4,9,13,14,18,21,29]
private noncomputable def box73 : List (Fin 31) := [5,8,12,14,18,21,29]
private noncomputable def box74 : List (Fin 31) := [3,8,11,13,19,25,29]
private noncomputable def box75 : List (Fin 31) := [3,8,12,18,21,24,26]
private noncomputable def box76 : List (Fin 31) := [3,8,14,17,22,23,26]
private noncomputable def leaf15 : SignCertificate.Tree 31 := .leaf [(217,box65),(31,box66),(124,box67),(62,box68),(31,box15),(186,box14),(31,box69),(93,box70),(31,box71),(31,box72),(31,box73),(31,box74),(31,box75),(31,box76)] [] 217
private theorem checked15 : leaf15.checkCount tally 6 593775 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 30 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box77 : List (Fin 31) := [3,5,8,10,13,17,30]
private noncomputable def pos16 := box77 :: pos14
private noncomputable def neg16 := box77 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 31 1 1 seedMask [1,5,7,12,20,24,26] [2,3,8,12,14,20,30] [3,5,10,14,15,18,23] [3,7,9,12,15,21,26] [2,8,11,13,16,20,25] [1,3,9,14,18,22,29] [1,2,7,10,15,27,30] [3,5,8,10,13,17,30]
private theorem cached16 : fullMask 1 box77 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box77 ||| a) eq14).trans cached16
private noncomputable def box78 : List (Fin 31) := [4,9,13,14,20,21,28]
private noncomputable def box79 : List (Fin 31) := [2,9,13,18,22,25,26]
private noncomputable def box80 : List (Fin 31) := [1,9,15,18,23,25,27]
private noncomputable def box81 : List (Fin 31) := [2,8,15,19,21,25,26]
private noncomputable def box82 : List (Fin 31) := [2,11,14,15,20,25,27]
private noncomputable def box83 : List (Fin 31) := [2,9,13,15,21,23,28]
private noncomputable def box84 : List (Fin 31) := [2,12,14,19,21,23,26]
private noncomputable def box85 : List (Fin 31) := [3,11,14,15,22,23,26]
private noncomputable def box86 : List (Fin 31) := [7,9,12,15,20,22,25]
private noncomputable def box87 : List (Fin 31) := [4,7,12,15,21,25,26]
private noncomputable def box88 : List (Fin 31) := [4,8,12,15,20,24,26]
private noncomputable def leaf17 : SignCertificate.Tree 31 := .leaf [(1364,box44),(31,box78),(1953,box77),(2077,box14),(372,box79),(465,box80),(124,box81),(124,box82),(434,box83),(899,box84),(62,box85),(248,box86),(465,box87),(31,box88)] [] 1953
private theorem checked17 : leaf17.checkCount tally 6 593775 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 30 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box89 : List (Fin 31) := [2,3,8,13,17,21,30]
private noncomputable def pos18 := box89 :: pos16
private noncomputable def neg18 := box89 :: neg7
private noncomputable def mask18 := fullMask 1 box89 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box89 ||| a) eq16
private noncomputable def box90 : List (Fin 31) := [5,8,14,15,20,23,25]
private noncomputable def box91 : List (Fin 31) := [5,8,12,15,20,22,26]
private noncomputable def box92 : List (Fin 31) := [4,10,12,14,21,23,26]
private noncomputable def box93 : List (Fin 31) := [1,9,12,14,23,26,29]
private noncomputable def box94 : List (Fin 31) := [5,8,10,13,20,25,27]
private noncomputable def box95 : List (Fin 31) := [5,9,10,14,21,25,26]
private noncomputable def box96 : List (Fin 31) := [5,9,12,15,18,23,26]
private noncomputable def box97 : List (Fin 31) := [4,7,10,15,20,25,27]
private noncomputable def leaf19 : SignCertificate.Tree 31 := .leaf [(124,box44),(248,box14),(217,box89),(62,box90),(31,box91),(31,box92),(62,box93),(31,box94),(31,box95),(62,box96),(62,box97)] [] 217
private theorem checked19 : leaf19.checkCount tally 6 593775 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 30 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box98 : List (Fin 31) := [3,4,12,15,17,20,23]
private noncomputable def pos20 := box98 :: pos18
private noncomputable def neg20 := box98 :: neg7
private noncomputable def mask20 := fullMask 1 box98 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box98 ||| a) eq18
private noncomputable def box99 : List (Fin 31) := [2,8,11,13,22,25,29]
private noncomputable def box100 : List (Fin 31) := [5,9,10,14,18,24,27]
private noncomputable def box101 : List (Fin 31) := [5,8,10,14,18,25,27]
private noncomputable def box102 : List (Fin 31) := [1,7,11,14,23,25,30]
private noncomputable def box103 : List (Fin 31) := [1,8,10,15,24,26,29]
private noncomputable def box104 : List (Fin 31) := [2,7,9,13,21,26,30]
private noncomputable def box105 : List (Fin 31) := [2,5,10,14,21,26,30]
private noncomputable def box106 : List (Fin 31) := [2,7,10,13,20,25,30]
private noncomputable def box107 : List (Fin 31) := [1,8,10,18,22,25,29]
private noncomputable def box108 : List (Fin 31) := [3,9,10,14,22,26,27]
private noncomputable def box109 : List (Fin 31) := [1,7,10,17,22,26,29]
private noncomputable def box110 : List (Fin 31) := [1,9,12,14,22,26,29]
private noncomputable def leaf21 : SignCertificate.Tree 31 := .leaf [(62,box99),(434,box44),(837,box98),(124,box100),(248,box101),(62,box102),(868,box14),(31,box103),(558,box104),(93,box105),(155,box106),(155,box107),(31,box108),(31,box109),(155,box110)] [] 868
private theorem checked21 : leaf21.checkCount tally 6 593775 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 30 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box111 : List (Fin 31) := [1,7,9,15,17,19,27]
private noncomputable def pos22 := box111 :: pos20
private noncomputable def neg22 := box111 :: neg7
private noncomputable def mask22 := fullMask 1 box111 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box111 ||| a) eq20
private noncomputable def box112 : List (Fin 31) := [3,5,12,14,22,24,29]
private noncomputable def box113 : List (Fin 31) := [4,8,12,17,21,23,25]
private noncomputable def box114 : List (Fin 31) := [4,8,11,14,22,25,26]
private noncomputable def box115 : List (Fin 31) := [3,5,8,13,23,26,30]
private noncomputable def box116 : List (Fin 31) := [3,6,10,13,22,23,30]
private noncomputable def box117 : List (Fin 31) := [2,4,12,18,21,26,29]
private noncomputable def box118 : List (Fin 31) := [2,5,11,14,21,25,30]
private noncomputable def box119 : List (Fin 31) := [4,10,12,14,19,24,26]
private noncomputable def box120 : List (Fin 31) := [4,9,13,14,20,23,26]
private noncomputable def box121 : List (Fin 31) := [2,6,9,14,23,26,29]
private noncomputable def box122 : List (Fin 31) := [3,8,9,12,21,26,29]
private noncomputable def box123 : List (Fin 31) := [3,5,9,12,23,26,30]
private noncomputable def leaf23 : SignCertificate.Tree 31 := .leaf [(589,box111),(279,box14),(124,box112),(62,box113),(155,box15),(62,box114),(124,box115),(124,box116),(93,box117),(155,box118),(31,box119),(31,box120),(31,box121),(31,box122),(31,box123)] [] 434
private theorem checked23 : leaf23.checkCount tally 6 593775 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 30 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box124 : List (Fin 31) := [5,7,9,12,14,18,23]
private noncomputable def pos24 := box124 :: pos22
private noncomputable def neg24 := box124 :: neg7
private noncomputable def mask24 := fullMask 1 box124 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box124 ||| a) eq22
private noncomputable def box125 : List (Fin 31) := [2,3,13,16,25,26,30]
private noncomputable def box126 : List (Fin 31) := [2,4,10,18,21,25,30]
private noncomputable def box127 : List (Fin 31) := [3,4,11,16,21,26,29]
private noncomputable def box128 : List (Fin 31) := [2,4,13,15,20,26,30]
private noncomputable def box129 : List (Fin 31) := [3,8,13,16,21,22,27]
private noncomputable def box130 : List (Fin 31) := [2,10,14,17,21,22,27]
private noncomputable def box131 : List (Fin 31) := [2,3,16,19,20,27,30]
private noncomputable def box132 : List (Fin 31) := [2,7,10,15,21,26,28]
private noncomputable def box133 : List (Fin 31) := [3,9,10,15,20,25,27]
private noncomputable def box134 : List (Fin 31) := [1,3,15,19,24,26,30]
private noncomputable def box135 : List (Fin 31) := [1,3,11,21,24,27,30]
private noncomputable def box136 : List (Fin 31) := [1,8,10,14,21,26,30]
private noncomputable def leaf25 : SignCertificate.Tree 31 := .leaf [(217,box44),(744,box124),(155,box125),(496,box14),(310,box15),(31,box126),(62,box127),(31,box128),(62,box129),(62,box130),(155,box131),(217,box132),(62,box133),(62,box134),(93,box135),(124,box136)] [] 651
private theorem checked25 : leaf25.checkCount tally 6 593775 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 30 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box137 : List (Fin 31) := [2,5,9,13,17,25,26]
private noncomputable def pos26 := box137 :: pos24
private noncomputable def neg26 := box137 :: neg7
private noncomputable def mask26 := fullMask 1 box137 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box137 ||| a) eq24
private noncomputable def box138 : List (Fin 31) := [1,10,15,16,19,22,30]
private noncomputable def box139 : List (Fin 31) := [3,7,10,15,21,23,28]
private noncomputable def box140 : List (Fin 31) := [4,10,12,15,19,21,27]
private noncomputable def box141 : List (Fin 31) := [3,4,11,18,21,23,30]
private noncomputable def box142 : List (Fin 31) := [3,9,12,15,19,23,27]
private noncomputable def box143 : List (Fin 31) := [1,9,12,15,21,23,30]
private noncomputable def box144 : List (Fin 31) := [3,7,10,14,19,22,30]
private noncomputable def box145 : List (Fin 31) := [4,8,12,14,21,22,27]
private noncomputable def box146 : List (Fin 31) := [1,7,13,15,20,24,30]
private noncomputable def box147 : List (Fin 31) := [4,7,12,15,16,22,30]
private noncomputable def box148 : List (Fin 31) := [3,8,11,15,18,21,30]
private noncomputable def box149 : List (Fin 31) := [1,7,12,18,20,23,30]
private noncomputable def box150 : List (Fin 31) := [3,6,13,14,19,23,29]
private noncomputable def box151 : List (Fin 31) := [3,8,10,14,19,23,29]
private noncomputable def leaf27 : SignCertificate.Tree 31 := .leaf [(930,box44),(1736,box137),(155,box138),(1519,box14),(217,box139),(186,box140),(62,box141),(62,box142),(279,box143),(93,box144),(496,box145),(279,box146),(62,box147),(496,box148),(310,box149),(62,box150),(744,box151)] [] 1736
private theorem checked27 : leaf27.checkCount tally 6 593775 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 30 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box152 : List (Fin 31) := [2,7,11,14,17,20,26]
private noncomputable def pos28 := box152 :: pos26
private noncomputable def neg28 := box152 :: neg7
private noncomputable def mask28 := fullMask 1 box152 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box152 ||| a) eq26
private noncomputable def box153 : List (Fin 31) := [1,5,10,16,23,25,30]
private noncomputable def box154 : List (Fin 31) := [1,9,10,15,21,24,30]
private noncomputable def box155 : List (Fin 31) := [1,9,12,15,21,24,29]
private noncomputable def box156 : List (Fin 31) := [3,7,10,13,20,24,29]
private noncomputable def box157 : List (Fin 31) := [3,6,9,13,20,24,30]
private noncomputable def box158 : List (Fin 31) := [3,9,10,13,19,22,30]
private noncomputable def box159 : List (Fin 31) := [4,9,10,13,19,23,28]
private noncomputable def box160 : List (Fin 31) := [1,5,9,15,22,28,30]
private noncomputable def box161 : List (Fin 31) := [5,8,13,15,19,23,25]
private noncomputable def box162 : List (Fin 31) := [3,5,9,14,23,25,29]
private noncomputable def box163 : List (Fin 31) := [4,7,9,13,20,22,30]
private noncomputable def box164 : List (Fin 31) := [4,8,10,13,22,24,27]
private noncomputable def box165 : List (Fin 31) := [4,5,8,13,21,25,30]
private noncomputable def box166 : List (Fin 31) := [5,8,9,12,20,23,29]
private noncomputable def leaf29 : SignCertificate.Tree 31 := .leaf [(682,box44),(620,box153),(248,box15),(1860,box152),(124,box154),(93,box155),(155,box156),(186,box157),(124,box158),(217,box159),(682,box14),(155,box160),(93,box161),(279,box162),(31,box163),(62,box164),(62,box165),(93,box166)] [] 1302
private theorem checked29 : leaf29.checkCount tally 6 593775 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 30 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box167 : List (Fin 31) := [1,4,9,12,21,25,27]
private noncomputable def pos30 := box167 :: pos28
private noncomputable def neg30 := box167 :: neg7
private noncomputable def mask30 := fullMask 1 box167 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box167 ||| a) eq28
private noncomputable def box168 : List (Fin 31) := [2,6,15,17,18,22,30]
private noncomputable def box169 : List (Fin 31) := [3,7,10,15,17,23,30]
private noncomputable def box170 : List (Fin 31) := [5,7,8,14,18,23,30]
private noncomputable def box171 : List (Fin 31) := [2,7,13,14,21,23,29]
private noncomputable def box172 : List (Fin 31) := [5,8,12,14,18,20,29]
private noncomputable def box173 : List (Fin 31) := [2,7,10,14,20,23,30]
private noncomputable def box174 : List (Fin 31) := [3,7,8,13,18,26,30]
private noncomputable def box175 : List (Fin 31) := [2,5,13,15,20,25,29]
private noncomputable def box176 : List (Fin 31) := [3,7,10,15,20,22,29]
private noncomputable def box177 : List (Fin 31) := [2,5,8,14,22,26,30]
private noncomputable def box178 : List (Fin 31) := [2,5,10,18,20,23,30]
private noncomputable def box179 : List (Fin 31) := [2,7,14,16,19,22,29]
private noncomputable def box180 : List (Fin 31) := [2,7,12,15,20,23,29]
private noncomputable def box181 : List (Fin 31) := [3,8,11,15,17,23,29]
private noncomputable def box182 : List (Fin 31) := [3,10,14,17,18,23,26]
private noncomputable def box183 : List (Fin 31) := [5,10,13,15,17,22,26]
private noncomputable def leaf31 : SignCertificate.Tree 31 := .leaf [(186,box168),(1736,box14),(1736,box167),(31,box169),(155,box170),(31,box171),(248,box172),(155,box173),(372,box174),(155,box175),(434,box176),(465,box177),(372,box178),(279,box179),(93,box180),(496,box181),(403,box182),(341,box183)] [] 1736
private theorem checked31 : leaf31.checkCount tally 6 593775 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 30 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box184 : List (Fin 31) := [1,5,7,10,17,25,30]
private noncomputable def pos32 := box184 :: pos30
private noncomputable def neg32 := box184 :: neg7
private noncomputable def mask32 : Nat := unionDigits% 31 1 1 mask16 [2,3,8,13,17,21,30] [3,4,12,15,17,20,23] [1,7,9,15,17,19,27] [5,7,9,12,14,18,23] [2,5,9,13,17,25,26] [2,7,11,14,17,20,26] [1,4,9,12,21,25,27] [1,5,7,10,17,25,30]
private theorem cached32 : fullMask 1 box184 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box184 ||| a) eq30).trans cached32
private noncomputable def box185 : List (Fin 31) := [2,6,12,15,20,26,28]
private noncomputable def box186 : List (Fin 31) := [3,8,14,16,21,22,26]
private noncomputable def box187 : List (Fin 31) := [2,8,13,16,21,23,27]
private noncomputable def box188 : List (Fin 31) := [2,9,12,15,18,23,29]
private noncomputable def box189 : List (Fin 31) := [3,8,9,15,19,23,29]
private noncomputable def box190 : List (Fin 31) := [2,8,11,14,19,24,29]
private noncomputable def box191 : List (Fin 31) := [4,11,12,15,20,21,26]
private noncomputable def box192 : List (Fin 31) := [2,4,14,18,21,24,29]
private noncomputable def box193 : List (Fin 31) := [3,8,12,14,20,22,28]
private noncomputable def box194 : List (Fin 31) := [3,8,12,13,18,23,29]
private noncomputable def box195 : List (Fin 31) := [2,11,14,19,20,22,26]
private noncomputable def box196 : List (Fin 31) := [3,11,13,17,20,21,26]
private noncomputable def box197 : List (Fin 31) := [3,6,12,14,19,23,29]
private noncomputable def box198 : List (Fin 31) := [2,9,14,16,20,25,26]
private noncomputable def box199 : List (Fin 31) := [4,9,11,14,21,23,26]
private noncomputable def box200 : List (Fin 31) := [2,9,13,15,20,24,27]
private noncomputable def box201 : List (Fin 31) := [4,9,13,14,20,22,26]
private noncomputable def box202 : List (Fin 31) := [3,9,13,15,18,23,27]
private noncomputable def leaf33 : SignCertificate.Tree 31 := .leaf [(93,box185),(1085,box184),(124,box15),(372,box44),(186,box186),(279,box187),(124,box188),(186,box189),(155,box190),(589,box14),(248,box191),(124,box192),(279,box193),(93,box194),(62,box195),(93,box196),(31,box197),(31,box198),(155,box199),(217,box200),(62,box201),(217,box202)] [] 1085
private theorem checked33 : leaf33.checkCount tally 6 593775 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 30 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box203 : List (Fin 31) := [2,5,8,10,20,26,27]
private noncomputable def pos34 := box203 :: pos32
private noncomputable def neg34 := box203 :: neg7
private noncomputable def mask34 := fullMask 1 box203 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box203 ||| a) eq32
private noncomputable def box204 : List (Fin 31) := [3,6,12,14,18,22,30]
private noncomputable def box205 : List (Fin 31) := [3,7,13,15,18,21,29]
private noncomputable def box206 : List (Fin 31) := [3,7,12,14,17,22,30]
private noncomputable def box207 : List (Fin 31) := [4,7,9,14,18,23,29]
private noncomputable def box208 : List (Fin 31) := [3,7,9,14,18,23,30]
private noncomputable def box209 : List (Fin 31) := [4,9,12,15,19,23,25]
private noncomputable def box210 : List (Fin 31) := [3,11,14,17,18,23,25]
private noncomputable def box211 : List (Fin 31) := [4,9,14,15,18,23,25]
private noncomputable def box212 : List (Fin 31) := [1,9,12,14,21,23,30]
private noncomputable def box213 : List (Fin 31) := [4,9,13,17,19,21,25]
private noncomputable def leaf35 : SignCertificate.Tree 31 := .leaf [(248,box15),(434,box14),(434,box203),(62,box204),(155,box205),(124,box206),(31,box207),(62,box208),(31,box209),(31,box210),(93,box211),(186,box212),(31,box213)] [] 434
private theorem checked35 : leaf35.checkCount tally 6 593775 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 30 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box214 : List (Fin 31) := [1,3,5,10,23,27,30]
private noncomputable def pos36 := box214 :: pos34
private noncomputable def neg36 := box214 :: neg7
private noncomputable def mask36 := fullMask 1 box214 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box214 ||| a) eq34
private noncomputable def box215 : List (Fin 31) := [3,6,12,14,19,22,29]
private noncomputable def box216 : List (Fin 31) := [7,10,12,13,18,21,26]
private noncomputable def box217 : List (Fin 31) := [7,9,13,14,16,22,26]
private noncomputable def box218 : List (Fin 31) := [7,8,14,15,17,22,25]
private noncomputable def box219 : List (Fin 31) := [5,9,12,15,17,22,26]
private noncomputable def box220 : List (Fin 31) := [2,9,11,16,20,21,29]
private noncomputable def box221 : List (Fin 31) := [2,7,13,16,18,21,30]
private noncomputable def box222 : List (Fin 31) := [4,9,15,17,18,20,26]
private noncomputable def box223 : List (Fin 31) := [4,8,11,14,17,21,29]
private noncomputable def box224 : List (Fin 31) := [4,12,14,15,18,21,25]
private noncomputable def box225 : List (Fin 31) := [4,7,12,17,20,22,25]
private noncomputable def box226 : List (Fin 31) := [2,7,14,19,20,22,27]
private noncomputable def box227 : List (Fin 31) := [4,8,13,17,18,22,25]
private noncomputable def box228 : List (Fin 31) := [2,8,13,15,20,22,28]
private noncomputable def box229 : List (Fin 31) := [2,7,9,14,21,25,29]
private noncomputable def box230 : List (Fin 31) := [3,8,13,17,19,22,26]
private noncomputable def box231 : List (Fin 31) := [6,9,12,15,18,20,26]
private noncomputable def box232 : List (Fin 31) := [7,8,11,14,18,22,26]
private noncomputable def box233 : List (Fin 31) := [4,8,13,15,18,22,26]
private noncomputable def box234 : List (Fin 31) := [2,9,13,17,20,23,26]
private noncomputable def leaf37 : SignCertificate.Tree 31 := .leaf [(31,box215),(62,box216),(1240,box214),(1364,box14),(31,box217),(31,box218),(62,box219),(124,box220),(62,box221),(62,box222),(310,box223),(217,box224),(124,box225),(62,box226),(124,box227),(248,box228),(527,box229),(31,box230),(217,box231),(93,box232),(465,box233),(279,box234)] [] 1302
private theorem checked37 : leaf37.checkCount tally 6 593775 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 30 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box235 : List (Fin 31) := [2,4,9,15,22,23,26]
private noncomputable def pos38 := box235 :: pos36
private noncomputable def neg38 := box235 :: neg7
private noncomputable def mask38 := fullMask 1 box235 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box235 ||| a) eq36
private noncomputable def box236 : List (Fin 31) := [2,7,8,18,20,24,29]
private noncomputable def box237 : List (Fin 31) := [1,5,10,17,23,25,29]
private noncomputable def box238 : List (Fin 31) := [5,7,10,13,17,21,29]
private noncomputable def box239 : List (Fin 31) := [3,8,11,14,18,21,29]
private noncomputable def box240 : List (Fin 31) := [3,7,13,14,18,21,29]
private noncomputable def box241 : List (Fin 31) := [2,3,10,18,20,27,30]
private noncomputable def box242 : List (Fin 31) := [1,6,10,17,19,24,30]
private noncomputable def box243 : List (Fin 31) := [1,7,10,18,19,23,30]
private noncomputable def box244 : List (Fin 31) := [1,7,8,17,19,27,30]
private noncomputable def box245 : List (Fin 31) := [1,8,9,15,20,25,30]
private noncomputable def box246 : List (Fin 31) := [5,8,10,13,17,24,27]
private noncomputable def box247 : List (Fin 31) := [1,10,12,13,18,25,30]
private noncomputable def box248 : List (Fin 31) := [1,8,13,16,21,25,27]
private noncomputable def box249 : List (Fin 31) := [3,7,10,16,20,25,26]
private noncomputable def box250 : List (Fin 31) := [3,7,10,13,20,21,30]
private noncomputable def box251 : List (Fin 31) := [1,5,11,14,20,27,30]
private noncomputable def box252 : List (Fin 31) := [3,5,12,16,20,24,27]
private noncomputable def box253 : List (Fin 31) := [3,6,8,14,18,25,30]
private noncomputable def leaf39 : SignCertificate.Tree 31 := .leaf [(124,box236),(155,box237),(3007,box235),(248,box44),(3255,box14),(1023,box238),(1395,box239),(310,box240),(124,box241),(124,box242),(93,box243),(310,box244),(248,box245),(496,box246),(589,box247),(310,box248),(434,box249),(217,box250),(1178,box251),(403,box252),(372,box253)] [] 3255
private theorem checked39 : leaf39.checkCount tally 6 593775 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 30 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box254 : List (Fin 31) := [2,5,11,17,19,23,26]
private noncomputable def pos40 := box254 :: pos38
private noncomputable def neg40 := box254 :: neg7
private noncomputable def mask40 := fullMask 1 box254 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box254 ||| a) eq38
private noncomputable def box255 : List (Fin 31) := [1,7,10,15,18,25,30]
private noncomputable def box256 : List (Fin 31) := [3,8,12,13,15,24,29]
private noncomputable def box257 : List (Fin 31) := [1,7,9,14,21,25,30]
private noncomputable def box258 : List (Fin 31) := [4,8,10,14,17,21,28]
private noncomputable def box259 : List (Fin 31) := [1,4,12,14,21,27,30]
private noncomputable def box260 : List (Fin 31) := [3,8,10,13,20,22,28]
private noncomputable def box261 : List (Fin 31) := [3,8,10,13,16,24,29]
private noncomputable def box262 : List (Fin 31) := [4,8,9,13,15,25,29]
private noncomputable def box263 : List (Fin 31) := [4,9,12,14,16,22,27]
private noncomputable def box264 : List (Fin 31) := [3,9,13,14,19,21,27]
private noncomputable def box265 : List (Fin 31) := [3,7,14,15,18,22,27]
private noncomputable def leaf41 : SignCertificate.Tree 31 := .leaf [(124,box14),(62,box255),(217,box254),(93,box44),(31,box256),(124,box257),(31,box258),(31,box259),(62,box260),(62,box261),(31,box262),(31,box263),(31,box264),(31,box265)] [] 217
private theorem checked41 : leaf41.checkCount tally 6 593775 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 30 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box266 : List (Fin 31) := [3,4,7,17,22,25,29]
private noncomputable def box267 : List (Fin 31) := [2,3,9,14,23,26,30]
private noncomputable def box268 : List (Fin 31) := [3,5,9,14,18,24,29]
private noncomputable def box269 : List (Fin 31) := [2,8,10,15,19,23,28]
private noncomputable def box270 : List (Fin 31) := [2,7,10,13,19,23,29]
private noncomputable def box271 : List (Fin 31) := [2,7,10,14,23,25,27]
private noncomputable def box272 : List (Fin 31) := [1,8,13,19,21,23,26]
private noncomputable def box273 : List (Fin 31) := [5,8,12,13,15,24,26]
private noncomputable def box274 : List (Fin 31) := [5,8,10,13,17,22,26]
private noncomputable def box275 : List (Fin 31) := [5,8,11,12,17,23,26]
private noncomputable def box276 : List (Fin 31) := [1,5,12,13,19,26,30]
private noncomputable def box277 : List (Fin 31) := [4,9,13,15,17,20,25]
private noncomputable def box278 : List (Fin 31) := [2,8,12,15,17,21,29]
private noncomputable def box279 : List (Fin 31) := [1,7,12,15,19,21,30]
private noncomputable def box280 : List (Fin 31) := [2,8,10,12,15,25,30]
private noncomputable def box281 : List (Fin 31) := [4,7,11,15,17,21,27]
private noncomputable def box282 : List (Fin 31) := [4,8,12,16,17,21,25]
private noncomputable def box283 : List (Fin 31) := [3,8,11,13,20,22,27]
private noncomputable def box284 : List (Fin 31) := [1,3,10,15,22,27,30]
private noncomputable def box285 : List (Fin 31) := [2,5,11,16,20,25,28]
private noncomputable def box286 : List (Fin 31) := [2,7,13,15,18,25,27]
private noncomputable def box287 : List (Fin 31) := [1,7,12,18,20,25,27]
private noncomputable def box288 : List (Fin 31) := [1,5,12,18,21,25,28]
private noncomputable def leaf42 : SignCertificate.Tree 31 := .leaf [(465,box266),(14012,box267),(11563,box268),(13640,box44),(24273,box14),(5084,box269),(8680,box270),(2697,box271),(2914,box272),(124,box273),(11935,box274),(1333,box275),(4402,box276),(9145,box277),(372,box278),(9982,box279),(1209,box280),(3286,box281),(8184,box282),(3565,box283),(5115,box284),(2263,box285),(403,box286),(6014,box287),(3100,box288)] [] 34720
private theorem checked42 : leaf42.checkCount tally 6 593775 mask40 pos40 neg7 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 30 6 pos40 neg7 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf42 thresholdOK eq40 checked42
private theorem ok40 : SignCertificate.Excludes 30 6 pos38 neg7 := SignCertificate.splitExcludes box254 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 30 6 pos36 neg7 := SignCertificate.splitExcludes box235 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 30 6 pos34 neg7 := SignCertificate.splitExcludes box214 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 30 6 pos32 neg7 := SignCertificate.splitExcludes box203 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 30 6 pos30 neg7 := SignCertificate.splitExcludes box184 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 30 6 pos28 neg7 := SignCertificate.splitExcludes box167 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 30 6 pos26 neg7 := SignCertificate.splitExcludes box152 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 30 6 pos24 neg7 := SignCertificate.splitExcludes box137 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 30 6 pos22 neg7 := SignCertificate.splitExcludes box124 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 30 6 pos20 neg7 := SignCertificate.splitExcludes box111 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 30 6 pos18 neg7 := SignCertificate.splitExcludes box98 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 30 6 pos16 neg7 := SignCertificate.splitExcludes box89 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 30 6 pos14 neg7 := SignCertificate.splitExcludes box77 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 30 6 pos12 neg7 := SignCertificate.splitExcludes box65 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 30 6 pos10 neg7 := SignCertificate.splitExcludes box55 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 30 6 pos8 neg7 := SignCertificate.splitExcludes box50 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 30 6 pos5 neg7 := SignCertificate.splitExcludes box45 (by decide) ok10 ok9
private noncomputable def box289 : List (Fin 31) := [1,7,11,14,17,20,24]
private noncomputable def pos43 := box289 :: pos7
private noncomputable def neg43 := box289 :: neg0
private noncomputable def mask43 := fullMask 1 box289 ||| mask7
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box289 ||| a) eq7
private noncomputable def box290 : List (Fin 31) := [2,6,9,13,22,27,30]
private noncomputable def box291 : List (Fin 31) := [4,5,9,12,23,26,30]
private noncomputable def box292 : List (Fin 31) := [4,5,10,12,20,27,30]
private noncomputable def box293 : List (Fin 31) := [4,6,10,13,19,23,30]
private noncomputable def box294 : List (Fin 31) := [5,8,10,15,19,23,27]
private noncomputable def box295 : List (Fin 31) := [3,5,10,16,23,27,28]
private noncomputable def box296 : List (Fin 31) := [3,5,9,16,21,27,29]
private noncomputable def box297 : List (Fin 31) := [3,8,10,15,19,23,29]
private noncomputable def box298 : List (Fin 31) := [2,5,10,17,23,26,29]
private noncomputable def box299 : List (Fin 31) := [2,5,9,16,21,26,30]
private noncomputable def box300 : List (Fin 31) := [3,5,8,17,23,27,29]
private noncomputable def box301 : List (Fin 31) := [3,6,8,13,22,26,30]
private noncomputable def box302 : List (Fin 31) := [3,6,8,15,23,26,29]
private noncomputable def box303 : List (Fin 31) := [3,8,10,16,21,25,27]
private noncomputable def box304 : List (Fin 31) := [4,6,10,16,22,25,27]
private noncomputable def box305 : List (Fin 31) := [3,4,10,15,21,27,30]
private noncomputable def leaf44 : SignCertificate.Tree 31 := .leaf [(2480,box15),(5580,box289),(1860,box14),(1581,box290),(682,box291),(558,box292),(155,box293),(310,box294),(93,box295),(1147,box296),(2015,box297),(589,box298),(930,box299),(31,box300),(124,box301),(465,box302),(155,box303),(155,box304),(310,box305)] [] 4340
private theorem checked44 : leaf44.checkCount tally 6 593775 mask7 pos7 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 30 6 pos7 neg43 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf44 thresholdOK eq7 checked44
private noncomputable def box306 : List (Fin 31) := [1,5,10,15,18,22,25]
private noncomputable def pos45 := box306 :: pos43
private noncomputable def neg45 := box306 :: neg0
private noncomputable def mask45 := fullMask 1 box306 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box306 ||| a) eq43
private noncomputable def box307 : List (Fin 31) := [4,8,12,13,18,21,30]
private noncomputable def box308 : List (Fin 31) := [3,7,11,14,20,23,29]
private noncomputable def box309 : List (Fin 31) := [3,7,9,12,19,26,30]
private noncomputable def box310 : List (Fin 31) := [2,6,9,14,20,27,30]
private noncomputable def box311 : List (Fin 31) := [3,6,9,14,21,26,29]
private noncomputable def box312 : List (Fin 31) := [2,4,9,17,21,29,30]
private noncomputable def box313 : List (Fin 31) := [4,8,11,13,17,24,29]
private noncomputable def box314 : List (Fin 31) := [3,4,12,14,21,26,30]
private noncomputable def box315 : List (Fin 31) := [3,7,8,13,20,26,30]
private noncomputable def leaf46 : SignCertificate.Tree 31 := .leaf [(62,box15),(341,box306),(31,box307),(31,box308),(31,box309),(155,box14),(62,box310),(93,box311),(31,box312),(62,box313),(31,box314),(31,box315)] [] 217
private theorem checked46 : leaf46.checkCount tally 6 593775 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 30 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box316 : List (Fin 31) := [1,3,5,10,17,26,30]
private noncomputable def pos47 := box316 :: pos45
private noncomputable def neg47 := box316 :: neg0
private noncomputable def mask47 := fullMask 1 box316 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box316 ||| a) eq45
private noncomputable def box317 : List (Fin 31) := [2,9,12,14,22,23,29]
private noncomputable def box318 : List (Fin 31) := [2,6,13,17,21,23,29]
private noncomputable def box319 : List (Fin 31) := [6,8,13,15,18,21,27]
private noncomputable def box320 : List (Fin 31) := [4,8,13,16,20,21,27]
private noncomputable def box321 : List (Fin 31) := [4,8,13,15,20,23,26]
private noncomputable def box322 : List (Fin 31) := [4,7,9,14,19,24,29]
private noncomputable def box323 : List (Fin 31) := [2,7,12,15,19,25,29]
private noncomputable def box324 : List (Fin 31) := [4,9,12,17,21,23,25]
private noncomputable def box325 : List (Fin 31) := [7,9,12,15,21,22,25]
private noncomputable def box326 : List (Fin 31) := [2,8,14,17,20,25,27]
private noncomputable def box327 : List (Fin 31) := [4,7,11,14,19,22,29]
private noncomputable def leaf48 : SignCertificate.Tree 31 := .leaf [(31,box15),(186,box14),(217,box316),(93,box317),(31,box318),(62,box319),(31,box320),(62,box321),(31,box322),(31,box323),(31,box324),(62,box325),(62,box326),(31,box327)] [] 217
private theorem checked48 : leaf48.checkCount tally 6 593775 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 30 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box328 : List (Fin 31) := [2,4,8,9,14,23,30]
private noncomputable def pos49 := box328 :: pos47
private noncomputable def neg49 := box328 :: neg0
private noncomputable def mask49 : Nat := unionDigits% 31 1 1 seedMask [1,5,7,12,20,24,26] [2,3,8,12,14,20,30] [3,5,10,14,15,18,23] [0,4,6,18,22,27,29] [1,7,11,14,17,20,24] [1,5,10,15,18,22,25] [1,3,5,10,17,26,30] [2,4,8,9,14,23,30]
private theorem cached49 : fullMask 1 box328 ||| mask47 = mask49 := by decide +kernel
private theorem eq49 : fullUnion 1 pos49 = mask49 := (congrArg (fun a => fullMask 1 box328 ||| a) eq47).trans cached49
private noncomputable def box329 : List (Fin 31) := [1,7,12,18,20,27,29]
private noncomputable def box330 : List (Fin 31) := [3,5,14,18,21,26,27]
private noncomputable def box331 : List (Fin 31) := [3,7,12,15,20,25,27]
private noncomputable def box332 : List (Fin 31) := [5,9,12,15,18,21,27]
private noncomputable def box333 : List (Fin 31) := [3,8,10,15,21,25,27]
private noncomputable def box334 : List (Fin 31) := [5,7,12,17,20,22,26]
private noncomputable def box335 : List (Fin 31) := [3,10,13,17,21,22,26]
private noncomputable def leaf50 : SignCertificate.Tree 31 := .leaf [(93,box15),(217,box328),(31,box329),(310,box14),(31,box330),(62,box331),(62,box332),(31,box333),(31,box334),(93,box335)] [] 217
private theorem checked50 : leaf50.checkCount tally 6 593775 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 30 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box336 : List (Fin 31) := [1,3,8,14,18,21,30]
private noncomputable def pos51 := box336 :: pos49
private noncomputable def neg51 := box336 :: neg0
private noncomputable def mask51 := fullMask 1 box336 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box336 ||| a) eq49
private noncomputable def box337 : List (Fin 31) := [4,7,11,15,20,23,27]
private noncomputable def box338 : List (Fin 31) := [2,5,10,16,23,26,29]
private noncomputable def box339 : List (Fin 31) := [5,9,10,15,17,24,27]
private noncomputable def box340 : List (Fin 31) := [2,9,12,15,22,25,27]
private noncomputable def box341 : List (Fin 31) := [5,7,12,13,21,23,27]
private noncomputable def box342 : List (Fin 31) := [5,9,12,13,19,22,27]
private noncomputable def box343 : List (Fin 31) := [4,7,13,17,20,22,26]
private noncomputable def box344 : List (Fin 31) := [2,7,13,15,20,23,29]
private noncomputable def box345 : List (Fin 31) := [5,7,9,12,20,24,29]
private noncomputable def box346 : List (Fin 31) := [4,6,9,13,20,25,29]
private noncomputable def box347 : List (Fin 31) := [5,7,10,12,17,26,29]
private noncomputable def box348 : List (Fin 31) := [5,7,10,13,20,26,27]
private noncomputable def box349 : List (Fin 31) := [4,10,11,15,19,23,26]
private noncomputable def box350 : List (Fin 31) := [4,7,10,16,20,23,27]
private noncomputable def box351 : List (Fin 31) := [2,10,12,17,23,25,26]
private noncomputable def leaf52 : SignCertificate.Tree 31 := .leaf [(93,box15),(434,box336),(62,box337),(341,box14),(155,box338),(62,box339),(186,box340),(31,box341),(31,box342),(93,box343),(62,box344),(62,box345),(93,box346),(62,box347),(31,box348),(62,box349),(31,box350),(31,box351)] [] 434
private theorem checked52 : leaf52.checkCount tally 6 593775 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 30 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box352 : List (Fin 31) := [3,8,10,12,15,20,22]
private noncomputable def pos53 := box352 :: pos51
private noncomputable def neg53 := box352 :: neg0
private noncomputable def mask53 := fullMask 1 box352 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box352 ||| a) eq51
private noncomputable def box353 : List (Fin 31) := [2,5,9,18,19,27,30]
private noncomputable def box354 : List (Fin 31) := [2,5,7,17,25,27,30]
private noncomputable def box355 : List (Fin 31) := [1,7,12,14,21,26,30]
private noncomputable def box356 : List (Fin 31) := [2,8,9,14,21,27,29]
private noncomputable def box357 : List (Fin 31) := [5,7,9,18,21,25,26]
private noncomputable def leaf54 : SignCertificate.Tree 31 := .leaf [(341,box15),(558,box352),(434,box14),(62,box353),(279,box354),(93,box355),(93,box356),(62,box357)] [] 434
private theorem checked54 : leaf54.checkCount tally 6 593775 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 30 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box358 : List (Fin 31) := [2,5,8,12,18,23,27]
private noncomputable def pos55 := box358 :: pos53
private noncomputable def neg55 := box358 :: neg0
private noncomputable def mask55 := fullMask 1 box358 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box358 ||| a) eq53
private noncomputable def box359 : List (Fin 31) := [4,7,10,17,20,25,26]
private noncomputable def box360 : List (Fin 31) := [4,10,14,15,19,21,26]
private noncomputable def box361 : List (Fin 31) := [4,8,10,14,17,21,30]
private noncomputable def box362 : List (Fin 31) := [3,9,10,14,20,21,30]
private noncomputable def box363 : List (Fin 31) := [1,5,14,15,22,26,30]
private noncomputable def box364 : List (Fin 31) := [1,7,13,15,21,24,30]
private noncomputable def box365 : List (Fin 31) := [3,7,10,15,21,22,29]
private noncomputable def leaf56 : SignCertificate.Tree 31 := .leaf [(155,box15),(310,box358),(31,box359),(217,box14),(31,box360),(31,box361),(93,box362),(62,box363),(31,box364),(31,box365)] [(31,box44)] 217
private theorem checked56 : leaf56.checkCount tally 6 593775 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 30 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box366 : List (Fin 31) := [1,4,9,14,21,25,26]
private noncomputable def pos57 := box366 :: pos55
private noncomputable def neg57 := box366 :: neg0
private noncomputable def mask57 := fullMask 1 box366 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box366 ||| a) eq55
private noncomputable def box367 : List (Fin 31) := [3,7,10,16,18,23,29]
private noncomputable def box368 : List (Fin 31) := [2,8,10,17,20,23,29]
private noncomputable def box369 : List (Fin 31) := [5,7,12,13,18,20,30]
private noncomputable def box370 : List (Fin 31) := [3,8,11,14,17,22,30]
private noncomputable def box371 : List (Fin 31) := [3,7,11,13,20,23,29]
private noncomputable def box372 : List (Fin 31) := [2,7,11,17,18,23,30]
private noncomputable def box373 : List (Fin 31) := [2,8,13,15,20,22,29]
private noncomputable def leaf58 : SignCertificate.Tree 31 := .leaf [(310,box366),(93,box367),(31,box368),(217,box14),(93,box369),(62,box370),(31,box371),(31,box115),(31,box372),(62,box373)] [] 217
private theorem checked58 : leaf58.checkCount tally 6 593775 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 30 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box374 : List (Fin 31) := [1,2,9,13,20,25,30]
private noncomputable def pos59 := box374 :: pos57
private noncomputable def neg59 := box374 :: neg0
private noncomputable def mask59 := fullMask 1 box374 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box374 ||| a) eq57
private noncomputable def box375 : List (Fin 31) := [5,8,12,16,18,21,26]
private noncomputable def box376 : List (Fin 31) := [4,6,13,15,19,23,27]
private noncomputable def box377 : List (Fin 31) := [3,6,11,17,21,24,27]
private noncomputable def box378 : List (Fin 31) := [5,7,12,15,18,22,27]
private noncomputable def box379 : List (Fin 31) := [3,7,10,15,21,26,27]
private noncomputable def box380 : List (Fin 31) := [4,7,10,15,17,22,29]
private noncomputable def box381 : List (Fin 31) := [5,6,8,15,18,26,29]
private noncomputable def box382 : List (Fin 31) := [3,5,10,15,22,24,29]
private noncomputable def box383 : List (Fin 31) := [5,6,8,12,21,26,29]
private noncomputable def box384 : List (Fin 31) := [5,7,8,14,21,23,29]
private noncomputable def box385 : List (Fin 31) := [5,8,12,14,19,22,26]
private noncomputable def box386 : List (Fin 31) := [4,8,12,14,18,23,27]
private noncomputable def box387 : List (Fin 31) := [3,8,12,15,18,21,29]
private noncomputable def box388 : List (Fin 31) := [3,7,10,13,18,26,29]
private noncomputable def box389 : List (Fin 31) := [3,5,10,17,22,23,29]
private noncomputable def box390 : List (Fin 31) := [3,5,11,17,20,23,29]
private noncomputable def box391 : List (Fin 31) := [3,7,13,15,20,23,27]
private noncomputable def box392 : List (Fin 31) := [3,6,8,18,21,24,29]
private noncomputable def box393 : List (Fin 31) := [3,7,12,18,21,23,26]
private noncomputable def leaf60 : SignCertificate.Tree 31 := .leaf [(899,box15),(5642,box374),(1581,box375),(217,box376),(186,box377),(4743,box14),(496,box378),(1643,box379),(2015,box380),(155,box381),(465,box382),(93,box383),(310,box384),(682,box385),(2511,box386),(62,box387),(434,box388),(1085,box389),(775,box390),(589,box391),(248,box392),(155,box393)] [] 5642
private theorem checked60 : leaf60.checkCount tally 6 593775 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 30 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box394 : List (Fin 31) := [2,6,8,10,15,21,29]
private noncomputable def pos61 := box394 :: pos59
private noncomputable def neg61 := box394 :: neg0
private noncomputable def mask61 := fullMask 1 box394 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box394 ||| a) eq59
private noncomputable def box395 : List (Fin 31) := [1,8,12,19,23,26,27]
private noncomputable def box396 : List (Fin 31) := [1,9,12,18,23,26,27]
private noncomputable def box397 : List (Fin 31) := [3,5,14,18,20,24,27]
private noncomputable def box398 : List (Fin 31) := [3,5,14,16,20,26,27]
private noncomputable def box399 : List (Fin 31) := [5,7,12,17,19,20,27]
private noncomputable def box400 : List (Fin 31) := [1,6,12,18,20,24,30]
private noncomputable def box401 : List (Fin 31) := [3,11,12,16,20,23,25]
private noncomputable def box402 : List (Fin 31) := [5,9,12,14,18,21,26]
private noncomputable def box403 : List (Fin 31) := [5,9,11,14,20,21,26]
private noncomputable def box404 : List (Fin 31) := [1,8,12,14,19,26,30]
private noncomputable def leaf62 : SignCertificate.Tree 31 := .leaf [(434,box15),(558,box394),(93,box395),(31,box396),(217,box397),(31,box398),(62,box399),(31,box400),(217,box14),(62,box401),(93,box402),(31,box403),(62,box404)] [] 434
private theorem checked62 : leaf62.checkCount tally 6 593775 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 30 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box405 : List (Fin 31) := [1,5,10,12,17,23,29]
private noncomputable def pos63 := box405 :: pos61
private noncomputable def neg63 := box405 :: neg0
private noncomputable def mask63 := fullMask 1 box405 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box405 ||| a) eq61
private noncomputable def box406 : List (Fin 31) := [2,7,9,14,20,25,30]
private noncomputable def box407 : List (Fin 31) := [3,6,14,16,21,22,27]
private noncomputable def box408 : List (Fin 31) := [3,7,9,18,21,24,27]
private noncomputable def box409 : List (Fin 31) := [3,4,9,15,20,27,30]
private noncomputable def box410 : List (Fin 31) := [2,8,13,17,20,25,26]
private noncomputable def box411 : List (Fin 31) := [4,8,11,15,19,22,26]
private noncomputable def box412 : List (Fin 31) := [2,7,8,14,21,26,30]
private noncomputable def box413 : List (Fin 31) := [3,8,12,15,18,24,27]
private noncomputable def box414 : List (Fin 31) := [2,7,13,15,21,25,27]
private noncomputable def box415 : List (Fin 31) := [2,8,9,14,18,26,30]
private noncomputable def box416 : List (Fin 31) := [3,7,13,17,21,22,26]
private noncomputable def box417 : List (Fin 31) := [4,8,12,15,20,21,26]
private noncomputable def leaf64 : SignCertificate.Tree 31 := .leaf [(93,box406),(62,box15),(217,box405),(62,box407),(31,box408),(62,box409),(155,box14),(31,box410),(62,box411),(31,box412),(31,box413),(31,box414),(31,box415),(31,box416),(31,box417)] [] 217
private theorem checked64 : leaf64.checkCount tally 6 593775 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 30 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box418 : List (Fin 31) := [1,2,4,10,25,29,30]
private noncomputable def pos65 := box418 :: pos63
private noncomputable def neg65 := box418 :: neg0
private noncomputable def mask65 : Nat := unionDigits% 31 1 1 mask49 [1,3,8,14,18,21,30] [3,8,10,12,15,20,22] [2,5,8,12,18,23,27] [1,4,9,14,21,25,26] [1,2,9,13,20,25,30] [2,6,8,10,15,21,29] [1,5,10,12,17,23,29] [1,2,4,10,25,29,30]
private theorem cached65 : fullMask 1 box418 ||| mask63 = mask65 := by decide +kernel
private theorem eq65 : fullUnion 1 pos65 = mask65 := (congrArg (fun a => fullMask 1 box418 ||| a) eq63).trans cached65
private noncomputable def box419 : List (Fin 31) := [5,8,12,15,17,21,26]
private noncomputable def box420 : List (Fin 31) := [8,9,14,15,19,22,23]
private noncomputable def box421 : List (Fin 31) := [3,7,12,14,21,23,27]
private noncomputable def box422 : List (Fin 31) := [3,9,12,15,20,22,26]
private noncomputable def box423 : List (Fin 31) := [3,8,11,14,20,23,27]
private noncomputable def box424 : List (Fin 31) := [8,9,13,17,18,22,23]
private noncomputable def box425 : List (Fin 31) := [5,8,12,14,18,20,27]
private noncomputable def box426 : List (Fin 31) := [5,9,14,18,20,21,23]
private noncomputable def box427 : List (Fin 31) := [3,7,11,18,19,22,27]
private noncomputable def box428 : List (Fin 31) := [5,7,12,15,17,21,27]
private noncomputable def box429 : List (Fin 31) := [3,9,13,16,18,22,26]
private noncomputable def box430 : List (Fin 31) := [5,7,13,15,17,22,26]
private noncomputable def box431 : List (Fin 31) := [6,7,9,14,19,23,27]
private noncomputable def leaf66 : SignCertificate.Tree 31 := .leaf [(217,box418),(217,box14),(93,box419),(31,box420),(62,box421),(31,box422),(31,box423),(31,box424),(31,box425),(31,box426),(31,box427),(31,box428),(62,box429),(31,box430),(31,box431)] [] 217
private theorem checked66 : leaf66.checkCount tally 6 593775 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 30 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box432 : List (Fin 31) := [1,3,11,16,21,25,26]
private noncomputable def pos67 := box432 :: pos65
private noncomputable def neg67 := box432 :: neg0
private noncomputable def mask67 := fullMask 1 box432 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box432 ||| a) eq65
private noncomputable def box433 : List (Fin 31) := [4,5,13,15,18,22,29]
private noncomputable def box434 : List (Fin 31) := [4,8,9,13,18,22,29]
private noncomputable def box435 : List (Fin 31) := [4,7,10,13,18,22,29]
private noncomputable def box436 : List (Fin 31) := [5,8,10,13,15,23,29]
private noncomputable def box437 : List (Fin 31) := [2,8,9,15,20,23,30]
private noncomputable def box438 : List (Fin 31) := [2,7,12,14,18,23,30]
private noncomputable def box439 : List (Fin 31) := [5,7,10,13,15,24,29]
private noncomputable def box440 : List (Fin 31) := [4,7,10,14,20,22,27]
private noncomputable def box441 : List (Fin 31) := [5,7,9,15,18,23,27]
private noncomputable def box442 : List (Fin 31) := [2,5,9,14,21,26,30]
private noncomputable def box443 : List (Fin 31) := [2,5,10,13,20,27,30]
private noncomputable def box444 : List (Fin 31) := [4,6,9,14,19,23,29]
private noncomputable def box445 : List (Fin 31) := [2,6,8,14,20,27,30]
private noncomputable def leaf68 : SignCertificate.Tree 31 := .leaf [(62,box433),(403,box14),(434,box432),(124,box434),(93,box435),(93,box436),(155,box437),(62,box438),(31,box439),(93,box440),(93,box441),(31,box442),(124,box443),(31,box15),(31,box444),(62,box445)] [] 434
private theorem checked68 : leaf68.checkCount tally 6 593775 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 30 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box446 : List (Fin 31) := [2,4,7,14,20,23,29]
private noncomputable def pos69 := box446 :: pos67
private noncomputable def neg69 := box446 :: neg0
private noncomputable def mask69 := fullMask 1 box446 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box446 ||| a) eq67
private noncomputable def box447 : List (Fin 31) := [1,10,12,17,21,25,27]
private noncomputable def box448 : List (Fin 31) := [3,5,12,16,20,25,27]
private noncomputable def box449 : List (Fin 31) := [3,8,9,13,16,25,30]
private noncomputable def box450 : List (Fin 31) := [5,7,9,13,18,25,27]
private noncomputable def box451 : List (Fin 31) := [3,9,11,13,18,25,27]
private noncomputable def box452 : List (Fin 31) := [3,8,12,13,18,26,27]
private noncomputable def box453 : List (Fin 31) := [3,10,12,15,20,21,26]
private noncomputable def box454 : List (Fin 31) := [3,9,10,17,21,22,26]
private noncomputable def box455 : List (Fin 31) := [5,8,10,15,17,21,27]
private noncomputable def box456 : List (Fin 31) := [5,8,11,13,18,22,26]
private noncomputable def box457 : List (Fin 31) := [5,8,11,15,17,21,26]
private noncomputable def box458 : List (Fin 31) := [1,8,10,15,19,26,30]
private noncomputable def box459 : List (Fin 31) := [1,8,9,15,22,25,30]
private noncomputable def box460 : List (Fin 31) := [1,5,9,18,22,26,30]
private noncomputable def box461 : List (Fin 31) := [1,5,11,15,22,26,30]
private noncomputable def box462 : List (Fin 31) := [3,6,10,13,17,24,30]
private noncomputable def box463 : List (Fin 31) := [3,9,12,15,18,21,27]
private noncomputable def box464 : List (Fin 31) := [3,8,13,16,18,22,26]
private noncomputable def leaf70 : SignCertificate.Tree 31 := .leaf [(279,box447),(31,box448),(868,box446),(682,box14),(186,box15),(93,box449),(31,box450),(93,box451),(31,box452),(31,box453),(62,box454),(124,box455),(186,box456),(31,box457),(186,box458),(124,box459),(186,box460),(93,box461),(186,box462),(279,box463),(62,box464)] [] 868
private theorem checked70 : leaf70.checkCount tally 6 593775 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 30 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box465 : List (Fin 31) := [4,7,9,13,14,21,25]
private noncomputable def pos71 := box465 :: pos69
private noncomputable def neg71 := box465 :: neg0
private noncomputable def mask71 := fullMask 1 box465 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box465 ||| a) eq69
private noncomputable def box466 : List (Fin 31) := [1,3,13,20,22,26,30]
private noncomputable def box467 : List (Fin 31) := [2,3,12,19,22,27,29]
private noncomputable def box468 : List (Fin 31) := [2,3,10,16,23,27,30]
private noncomputable def box469 : List (Fin 31) := [2,3,10,19,22,26,30]
private noncomputable def box470 : List (Fin 31) := [2,3,13,19,22,26,29]
private noncomputable def box471 : List (Fin 31) := [2,8,12,15,18,22,29]
private noncomputable def box472 : List (Fin 31) := [2,5,8,18,22,26,29]
private noncomputable def box473 : List (Fin 31) := [1,5,10,17,21,26,30]
private noncomputable def box474 : List (Fin 31) := [1,8,13,17,19,23,29]
private noncomputable def box475 : List (Fin 31) := [1,10,13,17,18,23,29]
private noncomputable def box476 : List (Fin 31) := [3,8,10,16,18,23,27]
private noncomputable def box477 : List (Fin 31) := [1,5,11,17,23,26,29]
private noncomputable def box478 : List (Fin 31) := [1,5,11,15,20,27,30]
private noncomputable def leaf72 : SignCertificate.Tree 31 := .leaf [(434,box465),(434,box14),(31,box466),(31,box467),(31,box468),(124,box469),(31,box470),(124,box471),(93,box472),(62,box473),(31,box474),(31,box475),(186,box476),(93,box477),(186,box478)] [] 434
private theorem checked72 : leaf72.checkCount tally 6 593775 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 30 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box479 : List (Fin 31) := [1,3,12,17,20,23,30]
private noncomputable def pos73 := box479 :: pos71
private noncomputable def neg73 := box479 :: neg0
private noncomputable def mask73 := fullMask 1 box479 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box479 ||| a) eq71
private noncomputable def box480 : List (Fin 31) := [3,5,10,15,21,25,27]
private noncomputable def box481 : List (Fin 31) := [2,5,10,14,18,26,30]
private noncomputable def box482 : List (Fin 31) := [5,8,10,14,17,21,27]
private noncomputable def box483 : List (Fin 31) := [1,7,10,14,21,26,29]
private noncomputable def box484 : List (Fin 31) := [5,7,10,13,20,22,26]
private noncomputable def box485 : List (Fin 31) := [3,7,12,15,17,22,27]
private noncomputable def box486 : List (Fin 31) := [4,7,12,15,16,22,27]
private noncomputable def box487 : List (Fin 31) := [4,9,11,14,18,22,25]
private noncomputable def box488 : List (Fin 31) := [4,8,13,14,17,21,26]
private noncomputable def box489 : List (Fin 31) := [4,8,10,15,18,22,26]
private noncomputable def box490 : List (Fin 31) := [4,8,12,13,18,22,26]
private noncomputable def box491 : List (Fin 31) := [4,6,10,14,18,24,27]
private noncomputable def box492 : List (Fin 31) := [2,8,13,15,18,23,27]
private noncomputable def box493 : List (Fin 31) := [4,7,9,13,18,25,27]
private noncomputable def box494 : List (Fin 31) := [4,5,9,14,19,22,30]
private noncomputable def box495 : List (Fin 31) := [2,7,9,13,21,25,29]
private noncomputable def box496 : List (Fin 31) := [2,5,9,12,20,27,30]
private noncomputable def box497 : List (Fin 31) := [2,6,9,13,21,26,29]
private noncomputable def box498 : List (Fin 31) := [2,5,9,15,19,25,30]
private noncomputable def box499 : List (Fin 31) := [2,5,12,15,22,23,29]
private noncomputable def box500 : List (Fin 31) := [2,5,8,15,22,27,29]
private noncomputable def box501 : List (Fin 31) := [4,7,9,14,16,23,29]
private noncomputable def box502 : List (Fin 31) := [5,8,9,14,20,22,26]
private noncomputable def box503 : List (Fin 31) := [2,7,9,15,18,25,29]
private noncomputable def box504 : List (Fin 31) := [3,5,8,14,21,25,29]
private noncomputable def box505 : List (Fin 31) := [5,7,9,15,19,22,26]
private noncomputable def box506 : List (Fin 31) := [5,7,9,13,15,24,29]
private noncomputable def leaf74 : SignCertificate.Tree 31 := .leaf [(5952,box479),(806,box15),(7440,box14),(1674,box480),(775,box481),(403,box482),(2294,box483),(558,box484),(124,box485),(248,box486),(806,box487),(961,box488),(1798,box489),(775,box490),(744,box491),(1488,box492),(1178,box493),(372,box494),(2356,box495),(899,box496),(62,box497),(248,box498),(248,box499),(1488,box500),(558,box501),(837,box502),(682,box503),(496,box504),(186,box505),(62,box506)] [] 8246
private theorem checked74 : leaf74.checkCount tally 6 593775 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 30 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box507 : List (Fin 31) := [2,3,8,17,23,26,30]
private noncomputable def box508 : List (Fin 31) := [3,6,11,16,20,22,25]
private noncomputable def box509 : List (Fin 31) := [2,5,12,13,21,24,29]
private noncomputable def box510 : List (Fin 31) := [1,9,13,15,21,22,27]
private noncomputable def box511 : List (Fin 31) := [1,4,12,15,22,27,29]
private noncomputable def box512 : List (Fin 31) := [4,6,9,14,18,20,29]
private noncomputable def box513 : List (Fin 31) := [4,6,8,15,18,21,29]
private noncomputable def box514 : List (Fin 31) := [5,7,10,13,17,22,26]
private noncomputable def box515 : List (Fin 31) := [3,5,10,13,19,23,29]
private noncomputable def box516 : List (Fin 31) := [3,5,12,14,19,23,27]
private noncomputable def box517 : List (Fin 31) := [3,5,9,13,18,23,30]
private noncomputable def box518 : List (Fin 31) := [1,5,10,14,20,26,30]
private noncomputable def box519 : List (Fin 31) := [3,6,8,10,18,25,30]
private noncomputable def box520 : List (Fin 31) := [3,7,10,15,19,24,25]
private noncomputable def box521 : List (Fin 31) := [2,7,9,15,20,25,27]
private noncomputable def box522 : List (Fin 31) := [2,7,10,13,17,25,29]
private noncomputable def box523 : List (Fin 31) := [3,7,8,12,17,25,29]
private noncomputable def box524 : List (Fin 31) := [2,8,12,15,18,23,26]
private noncomputable def box525 : List (Fin 31) := [2,10,12,17,18,21,25]
private noncomputable def leaf75 : SignCertificate.Tree 31 := .leaf [(19499,box507),(6231,box508),(4588,box509),(21421,box510),(8401,box511),(17329,box512),(5952,box513),(9393,box15),(49538,box14),(5425,box514),(5828,box515),(15655,box516),(6727,box517),(22785,box518),(6758,box519),(1643,box520),(10292,box521),(2387,box522),(8122,box523),(8060,box524),(10943,box525)] [] 55769
private theorem checked75 : leaf75.checkCount tally 6 593775 mask73 pos73 neg0 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 30 6 pos73 neg0 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf75 thresholdOK eq73 checked75
private theorem ok73 : SignCertificate.Excludes 30 6 pos71 neg0 := SignCertificate.splitExcludes box479 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 30 6 pos69 neg0 := SignCertificate.splitExcludes box465 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 30 6 pos67 neg0 := SignCertificate.splitExcludes box446 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 30 6 pos65 neg0 := SignCertificate.splitExcludes box432 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 30 6 pos63 neg0 := SignCertificate.splitExcludes box418 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 30 6 pos61 neg0 := SignCertificate.splitExcludes box405 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 30 6 pos59 neg0 := SignCertificate.splitExcludes box394 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 30 6 pos57 neg0 := SignCertificate.splitExcludes box374 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 30 6 pos55 neg0 := SignCertificate.splitExcludes box366 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 30 6 pos53 neg0 := SignCertificate.splitExcludes box358 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 30 6 pos51 neg0 := SignCertificate.splitExcludes box352 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 30 6 pos49 neg0 := SignCertificate.splitExcludes box336 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 30 6 pos47 neg0 := SignCertificate.splitExcludes box328 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 30 6 pos45 neg0 := SignCertificate.splitExcludes box316 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 30 6 pos43 neg0 := SignCertificate.splitExcludes box306 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 30 6 pos7 neg0 := SignCertificate.splitExcludes box289 (by decide) ok45 ok44
private theorem ok7 : SignCertificate.Excludes 30 6 pos5 neg0 := SignCertificate.splitExcludes box44 (by decide) ok43 ok8
private theorem ok5 : SignCertificate.Excludes 30 6 pos3 neg0 := SignCertificate.splitExcludes box36 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 30 6 pos1 neg0 := SignCertificate.splitExcludes box30 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 30 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box526 : List (Fin 31) := [0,7,9,13,20,26,29]
private noncomputable def pos76 := box526 :: pos0
private noncomputable def neg76 := box526 :: seedNeg
private noncomputable def mask76 := fullMask 1 box526 ||| mask0
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box526 ||| a) eq0
private noncomputable def box527 : List (Fin 31) := [3,5,10,14,17,21,25]
private noncomputable def pos77 := box527 :: pos0
private noncomputable def neg77 := box527 :: neg76
private noncomputable def mask77 := fullMask 1 box527 ||| mask0
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box527 ||| a) eq0
private noncomputable def box528 : List (Fin 31) := [2,4,12,17,20,27,30]
private noncomputable def box529 : List (Fin 31) := [2,6,8,15,21,27,30]
private noncomputable def box530 : List (Fin 31) := [2,8,12,16,18,23,30]
private noncomputable def box531 : List (Fin 31) := [2,8,13,18,21,23,28]
private noncomputable def box532 : List (Fin 31) := [2,7,12,15,19,23,30]
private noncomputable def box533 : List (Fin 31) := [2,4,14,21,22,24,30]
private noncomputable def box534 : List (Fin 31) := [1,4,12,21,23,27,30]
private noncomputable def leaf78 : SignCertificate.Tree 31 := .leaf [(310,box527),(186,box14),(62,box528),(217,box526),(31,box529),(31,box530),(31,box531),(31,box532),(31,box533),(31,box534)] [] 217
private theorem checked78 : leaf78.checkCount tally 6 593775 mask0 pos0 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 30 6 pos0 neg77 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf78 thresholdOK eq0 checked78
private noncomputable def box535 : List (Fin 31) := [1,2,4,17,18,25,30]
private noncomputable def pos79 := box535 :: pos77
private noncomputable def neg79 := box535 :: neg76
private noncomputable def mask79 := fullMask 1 box535 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box535 ||| a) eq77
private noncomputable def box536 : List (Fin 31) := [5,8,12,15,19,22,27]
private noncomputable def box537 : List (Fin 31) := [3,5,12,14,21,26,29]
private noncomputable def box538 : List (Fin 31) := [6,7,10,14,20,23,28]
private noncomputable def box539 : List (Fin 31) := [5,8,10,13,18,23,29]
private noncomputable def box540 : List (Fin 31) := [6,7,9,13,22,23,29]
private noncomputable def box541 : List (Fin 31) := [3,7,10,13,21,25,29]
private noncomputable def box542 : List (Fin 31) := [3,10,12,14,21,24,27]
private noncomputable def box543 : List (Fin 31) := [3,8,14,15,22,23,27]
private noncomputable def box544 : List (Fin 31) := [5,9,11,14,17,23,28]
private noncomputable def box545 : List (Fin 31) := [5,9,12,15,17,23,27]
private noncomputable def box546 : List (Fin 31) := [5,9,13,14,20,23,26]
private noncomputable def box547 : List (Fin 31) := [5,8,10,16,17,22,29]
private noncomputable def box548 : List (Fin 31) := [3,8,10,16,22,23,28]
private noncomputable def box549 : List (Fin 31) := [4,8,12,15,21,22,27]
private noncomputable def box550 : List (Fin 31) := [6,10,11,14,17,22,28]
private noncomputable def box551 : List (Fin 31) := [3,6,13,17,20,22,29]
private noncomputable def box552 : List (Fin 31) := [5,8,14,15,21,22,26]
private noncomputable def box553 : List (Fin 31) := [3,10,11,14,21,23,28]
private noncomputable def box554 : List (Fin 31) := [3,7,13,15,20,23,28]
private noncomputable def leaf80 : SignCertificate.Tree 31 := .leaf [(310,box536),(868,box14),(62,box537),(1085,box535),(62,box538),(31,box539),(31,box540),(341,box541),(217,box542),(62,box543),(31,box544),(155,box545),(341,box546),(558,box526),(31,box547),(186,box548),(341,box549),(93,box550),(31,box551),(124,box552),(93,box553),(93,box554)] [(341,box15)] 1085
private theorem checked80 : leaf80.checkCount tally 6 593775 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 30 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box555 : List (Fin 31) := [1,3,7,10,14,26,30]
private noncomputable def pos81 := box555 :: pos79
private noncomputable def neg81 := box555 :: neg76
private noncomputable def mask81 := fullMask 1 box555 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box555 ||| a) eq79
private noncomputable def box556 : List (Fin 31) := [4,5,12,17,20,23,29]
private noncomputable def box557 : List (Fin 31) := [5,8,14,17,21,22,25]
private noncomputable def box558 : List (Fin 31) := [4,7,9,12,21,25,29]
private noncomputable def box559 : List (Fin 31) := [2,9,13,18,21,23,27]
private noncomputable def box560 : List (Fin 31) := [4,9,12,16,18,22,27]
private noncomputable def box561 : List (Fin 31) := [2,9,12,15,19,23,29]
private noncomputable def box562 : List (Fin 31) := [2,8,13,18,20,25,27]
private noncomputable def box563 : List (Fin 31) := [2,5,13,18,22,24,29]
private noncomputable def box564 : List (Fin 31) := [2,8,12,15,18,25,29]
private noncomputable def box565 : List (Fin 31) := [4,8,13,15,19,22,27]
private noncomputable def leaf82 : SignCertificate.Tree 31 := .leaf [(217,box555),(217,box14),(93,box556),(93,box557),(31,box558),(93,box559),(31,box560),(31,box561),(31,box562),(31,box563),(31,box564),(62,box565)] [] 217
private theorem checked82 : leaf82.checkCount tally 6 593775 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 30 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box566 : List (Fin 31) := [2,4,8,12,15,25,27]
private noncomputable def pos83 := box566 :: pos81
private noncomputable def neg83 := box566 :: neg76
private noncomputable def mask83 := fullMask 1 box566 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box566 ||| a) eq81
private noncomputable def box567 : List (Fin 31) := [1,7,14,19,20,23,30]
private noncomputable def box568 : List (Fin 31) := [3,7,10,15,20,23,29]
private noncomputable def box569 : List (Fin 31) := [3,9,10,13,18,23,30]
private noncomputable def box570 : List (Fin 31) := [5,10,14,16,21,23,24]
private noncomputable def box571 : List (Fin 31) := [1,8,10,19,21,24,30]
private noncomputable def box572 : List (Fin 31) := [1,10,13,18,21,22,30]
private noncomputable def box573 : List (Fin 31) := [5,7,13,17,20,22,26]
private noncomputable def box574 : List (Fin 31) := [5,9,14,15,18,22,26]
private noncomputable def box575 : List (Fin 31) := [3,7,15,18,22,23,26]
private noncomputable def box576 : List (Fin 31) := [4,9,10,19,21,23,26]
private noncomputable def box577 : List (Fin 31) := [3,5,14,16,21,23,29]
private noncomputable def box578 : List (Fin 31) := [5,6,9,17,18,22,30]
private noncomputable def box579 : List (Fin 31) := [3,5,11,18,21,22,30]
private noncomputable def leaf84 : SignCertificate.Tree 31 := .leaf [(62,box567),(589,box14),(713,box566),(93,box568),(124,box569),(31,box570),(31,box571),(279,box572),(93,box573),(62,box574),(341,box526),(62,box575),(31,box576),(248,box577),(62,box578),(62,box579)] [] 651
private theorem checked84 : leaf84.checkCount tally 6 593775 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 30 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box580 : List (Fin 31) := [1,4,8,11,17,21,30]
private noncomputable def pos85 := box580 :: pos83
private noncomputable def neg85 := box580 :: neg76
private noncomputable def mask85 := fullMask 1 box580 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box580 ||| a) eq83
private noncomputable def box581 : List (Fin 31) := [3,6,10,15,22,23,29]
private noncomputable def box582 : List (Fin 31) := [3,7,13,14,22,25,27]
private noncomputable def box583 : List (Fin 31) := [2,5,13,15,23,25,29]
private noncomputable def box584 : List (Fin 31) := [3,9,14,15,20,22,27]
private noncomputable def box585 : List (Fin 31) := [2,5,10,17,22,26,29]
private noncomputable def box586 : List (Fin 31) := [3,7,10,14,21,25,28]
private noncomputable def box587 : List (Fin 31) := [3,7,15,18,21,23,26]
private noncomputable def box588 : List (Fin 31) := [3,7,14,16,18,23,28]
private noncomputable def box589 : List (Fin 31) := [2,10,15,16,20,23,27]
private noncomputable def box590 : List (Fin 31) := [3,9,12,16,22,23,26]
private noncomputable def box591 : List (Fin 31) := [5,6,10,18,22,23,27]
private noncomputable def box592 : List (Fin 31) := [5,9,10,14,18,25,27]
private noncomputable def box593 : List (Fin 31) := [3,10,12,15,19,23,27]
private noncomputable def box594 : List (Fin 31) := [3,7,14,17,19,23,27]
private noncomputable def box595 : List (Fin 31) := [3,7,13,15,20,24,27]
private noncomputable def box596 : List (Fin 31) := [5,10,12,14,20,22,26]
private noncomputable def box597 : List (Fin 31) := [2,10,14,18,20,25,26]
private noncomputable def leaf86 : SignCertificate.Tree 31 := .leaf [(1643,box14),(1953,box580),(775,box526),(62,box581),(62,box582),(775,box583),(434,box584),(341,box585),(279,box586),(248,box587),(31,box588),(62,box589),(217,box590),(248,box591),(527,box592),(62,box593),(248,box594),(310,box595),(62,box596),(310,box597)] [] 1953
private theorem checked86 : leaf86.checkCount tally 6 593775 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 30 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box598 : List (Fin 31) := [2,4,5,10,17,25,30]
private noncomputable def pos87 := box598 :: pos85
private noncomputable def neg87 := box598 :: neg76
private noncomputable def mask87 := fullMask 1 box598 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box598 ||| a) eq85
private noncomputable def box599 : List (Fin 31) := [3,11,12,15,20,22,27]
private noncomputable def box600 : List (Fin 31) := [3,7,14,15,21,23,27]
private noncomputable def box601 : List (Fin 31) := [8,11,14,18,20,22,23]
private noncomputable def box602 : List (Fin 31) := [3,11,13,17,18,22,27]
private noncomputable def leaf88 : SignCertificate.Tree 31 := .leaf [(217,box598),(217,box14),(217,box526),(31,box599),(124,box600),(93,box601),(62,box602)] [] 217
private theorem checked88 : leaf88.checkCount tally 6 593775 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 30 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box603 : List (Fin 31) := [1,3,4,7,21,28,30]
private noncomputable def pos89 := box603 :: pos87
private noncomputable def neg89 := box603 :: neg76
private noncomputable def mask89 : Nat := unionDigits% 31 1 1 seedMask [0,4,13,17,22,25,28] [3,5,10,14,17,21,25] [1,2,4,17,18,25,30] [1,3,7,10,14,26,30] [2,4,8,12,15,25,27] [1,4,8,11,17,21,30] [2,4,5,10,17,25,30] [1,3,4,7,21,28,30]
private theorem cached89 : fullMask 1 box603 ||| mask87 = mask89 := by decide +kernel
private theorem eq89 : fullUnion 1 pos89 = mask89 := (congrArg (fun a => fullMask 1 box603 ||| a) eq87).trans cached89
private noncomputable def box604 : List (Fin 31) := [2,8,12,18,22,23,27]
private noncomputable def box605 : List (Fin 31) := [2,10,14,17,19,23,27]
private noncomputable def box606 : List (Fin 31) := [5,10,11,15,17,24,26]
private noncomputable def box607 : List (Fin 31) := [8,10,11,15,18,23,25]
private noncomputable def box608 : List (Fin 31) := [5,11,13,15,18,22,25]
private noncomputable def box609 : List (Fin 31) := [6,9,12,14,19,24,25]
private noncomputable def box610 : List (Fin 31) := [5,8,12,16,20,22,25]
private noncomputable def box611 : List (Fin 31) := [5,9,12,14,17,22,27]
private noncomputable def box612 : List (Fin 31) := [6,8,12,17,18,23,25]
private noncomputable def box613 : List (Fin 31) := [6,8,13,15,17,23,26]
private noncomputable def box614 : List (Fin 31) := [2,8,13,15,21,25,27]
private noncomputable def box615 : List (Fin 31) := [5,9,14,15,18,23,25]
private noncomputable def box616 : List (Fin 31) := [4,10,13,15,18,22,26]
private noncomputable def box617 : List (Fin 31) := [2,10,13,17,20,25,26]
private noncomputable def box618 : List (Fin 31) := [2,8,12,16,22,24,27]
private noncomputable def box619 : List (Fin 31) := [7,11,12,15,17,23,25]
private noncomputable def leaf90 : SignCertificate.Tree 31 := .leaf [(1519,box603),(496,box526),(1364,box14),(310,box604),(403,box605),(31,box606),(93,box607),(217,box608),(31,box609),(186,box610),(558,box611),(31,box612),(93,box613),(155,box614),(527,box615),(341,box616),(558,box617),(93,box618),(62,box619)] [(341,box15)] 1519
private theorem checked90 : leaf90.checkCount tally 6 593775 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 30 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box620 : List (Fin 31) := [2,3,10,12,17,22,30]
private noncomputable def pos91 := box620 :: pos89
private noncomputable def neg91 := box620 :: neg76
private noncomputable def mask91 := fullMask 1 box620 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box620 ||| a) eq89
private noncomputable def box621 : List (Fin 31) := [4,7,12,14,18,25,27]
private noncomputable def box622 : List (Fin 31) := [4,8,13,15,21,23,25]
private noncomputable def box623 : List (Fin 31) := [4,5,15,18,21,23,27]
private noncomputable def box624 : List (Fin 31) := [5,7,8,16,23,25,27]
private noncomputable def leaf92 : SignCertificate.Tree 31 := .leaf [(62,box621),(217,box620),(217,box14),(217,box526),(93,box622),(124,box623),(31,box624)] [] 217
private theorem checked92 : leaf92.checkCount tally 6 593775 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 30 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box625 : List (Fin 31) := [1,4,9,15,21,25,26]
private noncomputable def pos93 := box625 :: pos91
private noncomputable def neg93 := box625 :: neg76
private noncomputable def mask93 := fullMask 1 box625 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box625 ||| a) eq91
private noncomputable def box626 : List (Fin 31) := [3,7,11,14,18,23,29]
private noncomputable def box627 : List (Fin 31) := [3,8,13,14,19,22,28]
private noncomputable def box628 : List (Fin 31) := [5,8,12,13,18,20,29]
private noncomputable def box629 : List (Fin 31) := [3,7,11,13,18,23,30]
private noncomputable def box630 : List (Fin 31) := [3,5,12,14,21,23,30]
private noncomputable def box631 : List (Fin 31) := [2,5,14,17,19,23,30]
private noncomputable def box632 : List (Fin 31) := [2,8,13,17,18,21,30]
private noncomputable def box633 : List (Fin 31) := [2,5,8,17,21,26,30]
private noncomputable def box634 : List (Fin 31) := [5,7,12,13,17,23,28]
private noncomputable def box635 : List (Fin 31) := [3,5,12,17,18,23,30]
private noncomputable def box636 : List (Fin 31) := [4,8,10,14,17,22,29]
private noncomputable def leaf94 : SignCertificate.Tree 31 := .leaf [(93,box526),(217,box14),(310,box625),(62,box626),(62,box627),(31,box628),(31,box629),(31,box630),(31,box631),(62,box632),(31,box633),(31,box634),(31,box635),(31,box636)] [(93,box15)] 217
private theorem checked94 : leaf94.checkCount tally 6 593775 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 30 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box637 : List (Fin 31) := [4,7,8,12,17,20,22]
private noncomputable def pos95 := box637 :: pos93
private noncomputable def neg95 := box637 :: neg76
private noncomputable def mask95 := fullMask 1 box637 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box637 ||| a) eq93
private noncomputable def box638 : List (Fin 31) := [1,5,13,14,24,26,30]
private noncomputable def box639 : List (Fin 31) := [1,5,12,15,22,26,30]
private noncomputable def box640 : List (Fin 31) := [2,3,14,18,22,26,30]
private noncomputable def box641 : List (Fin 31) := [1,3,13,18,25,27,30]
private noncomputable def box642 : List (Fin 31) := [2,3,10,18,25,27,30]
private noncomputable def box643 : List (Fin 31) := [2,5,11,15,23,25,29]
private noncomputable def box644 : List (Fin 31) := [2,5,10,15,21,27,29]
private noncomputable def box645 : List (Fin 31) := [3,9,14,15,21,24,25]
private noncomputable def box646 : List (Fin 31) := [3,10,12,15,18,22,27]
private noncomputable def leaf96 : SignCertificate.Tree 31 := .leaf [(248,box637),(31,box638),(31,box639),(217,box14),(93,box526),(62,box640),(62,box641),(31,box642),(31,box643),(93,box644),(31,box645),(31,box646)] [] 217
private theorem checked96 : leaf96.checkCount tally 6 593775 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 30 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box647 : List (Fin 31) := [1,5,8,13,17,23,30]
private noncomputable def pos97 := box647 :: pos95
private noncomputable def neg97 := box647 :: neg76
private noncomputable def mask97 := fullMask 1 box647 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box647 ||| a) eq95
private noncomputable def box648 : List (Fin 31) := [3,4,14,15,22,25,29]
private noncomputable def box649 : List (Fin 31) := [3,8,10,15,18,22,29]
private noncomputable def box650 : List (Fin 31) := [2,7,12,15,21,25,27]
private noncomputable def box651 : List (Fin 31) := [2,7,14,18,21,22,27]
private noncomputable def box652 : List (Fin 31) := [2,10,12,16,20,22,27]
private noncomputable def box653 : List (Fin 31) := [2,10,12,18,19,22,27]
private noncomputable def box654 : List (Fin 31) := [3,9,10,16,21,22,27]
private noncomputable def box655 : List (Fin 31) := [3,7,10,14,19,24,28]
private noncomputable def box656 : List (Fin 31) := [3,7,10,15,20,25,27]
private noncomputable def box657 : List (Fin 31) := [3,4,10,17,22,26,29]
private noncomputable def box658 : List (Fin 31) := [2,4,11,18,22,26,29]
private noncomputable def box659 : List (Fin 31) := [3,9,14,15,19,22,26]
private noncomputable def box660 : List (Fin 31) := [3,6,9,14,19,25,29]
private noncomputable def box661 : List (Fin 31) := [4,9,12,15,20,22,25]
private noncomputable def box662 : List (Fin 31) := [4,7,11,14,21,24,26]
private noncomputable def box663 : List (Fin 31) := [4,9,11,14,18,24,26]
private noncomputable def box664 : List (Fin 31) := [4,8,10,14,18,22,28]
private noncomputable def leaf98 : SignCertificate.Tree 31 := .leaf [(651,box647),(31,box648),(124,box526),(31,box649),(186,box650),(527,box14),(62,box651),(31,box652),(62,box653),(93,box654),(31,box655),(217,box656),(31,box657),(279,box117),(31,box658),(93,box659),(124,box660),(93,box661),(31,box662),(62,box663),(93,box664)] [] 651
private theorem checked98 : leaf98.checkCount tally 6 593775 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 30 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box665 : List (Fin 31) := [1,7,10,12,20,23,26]
private noncomputable def pos99 := box665 :: pos97
private noncomputable def neg99 := box665 :: neg76
private noncomputable def mask99 := fullMask 1 box665 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box665 ||| a) eq97
private noncomputable def box666 : List (Fin 31) := [4,8,11,15,17,22,27]
private noncomputable def box667 : List (Fin 31) := [2,8,13,16,18,21,29]
private noncomputable def box668 : List (Fin 31) := [4,8,9,14,18,21,30]
private noncomputable def box669 : List (Fin 31) := [3,8,13,14,19,22,27]
private noncomputable def box670 : List (Fin 31) := [2,9,13,15,18,22,28]
private noncomputable def box671 : List (Fin 31) := [3,6,9,13,18,25,30]
private noncomputable def box672 : List (Fin 31) := [2,4,9,17,20,27,30]
private noncomputable def box673 : List (Fin 31) := [3,5,9,13,21,25,30]
private noncomputable def box674 : List (Fin 31) := [2,4,9,15,22,27,30]
private noncomputable def box675 : List (Fin 31) := [3,5,13,16,18,22,30]
private noncomputable def box676 : List (Fin 31) := [3,5,8,14,21,27,29]
private noncomputable def box677 : List (Fin 31) := [4,8,12,15,17,21,27]
private noncomputable def box678 : List (Fin 31) := [3,5,13,15,18,24,29]
private noncomputable def box679 : List (Fin 31) := [2,4,13,17,22,25,29]
private noncomputable def box680 : List (Fin 31) := [3,4,13,17,18,25,30]
private noncomputable def box681 : List (Fin 31) := [3,4,8,18,22,25,30]
private noncomputable def box682 : List (Fin 31) := [2,5,9,18,22,25,29]
private noncomputable def box683 : List (Fin 31) := [2,8,13,14,17,24,29]
private noncomputable def leaf100 : SignCertificate.Tree 31 := .leaf [(31,box526),(620,box14),(31,box666),(651,box665),(93,box667),(31,box668),(31,box669),(31,box670),(31,box671),(31,box672),(155,box673),(217,box674),(124,box675),(93,box676),(217,box677),(155,box678),(62,box679),(31,box680),(31,box681),(124,box682),(93,box683)] [] 651
private theorem checked100 : leaf100.checkCount tally 6 593775 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 30 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box684 : List (Fin 31) := [2,3,5,18,22,23,30]
private noncomputable def pos101 := box684 :: pos99
private noncomputable def neg101 := box684 :: neg76
private noncomputable def mask101 := fullMask 1 box684 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box684 ||| a) eq99
private noncomputable def box685 : List (Fin 31) := [4,10,12,15,17,21,26]
private noncomputable def box686 : List (Fin 31) := [1,10,13,17,20,25,27]
private noncomputable def box687 : List (Fin 31) := [3,8,13,15,21,23,25]
private noncomputable def box688 : List (Fin 31) := [4,8,14,15,18,22,25]
private noncomputable def box689 : List (Fin 31) := [4,8,12,15,18,23,25]
private noncomputable def box690 : List (Fin 31) := [4,8,11,14,21,24,25]
private noncomputable def box691 : List (Fin 31) := [2,8,10,14,17,27,29]
private noncomputable def box692 : List (Fin 31) := [2,8,11,14,22,25,27]
private noncomputable def box693 : List (Fin 31) := [2,8,12,14,17,24,29]
private noncomputable def box694 : List (Fin 31) := [2,8,14,15,18,25,27]
private noncomputable def box695 : List (Fin 31) := [4,8,12,14,16,21,28]
private noncomputable def box696 : List (Fin 31) := [4,9,10,14,17,24,27]
private noncomputable def box697 : List (Fin 31) := [1,7,10,15,21,25,30]
private noncomputable def box698 : List (Fin 31) := [4,8,10,14,15,22,30]
private noncomputable def box699 : List (Fin 31) := [3,4,8,14,21,27,30]
private noncomputable def box700 : List (Fin 31) := [3,8,12,17,18,21,27]
private noncomputable def box701 : List (Fin 31) := [5,8,11,14,17,21,27]
private noncomputable def leaf102 : SignCertificate.Tree 31 := .leaf [(5456,box684),(2573,box685),(62,box686),(6293,box526),(7099,box14),(806,box687),(806,box688),(899,box689),(186,box690),(93,box691),(465,box692),(775,box693),(372,box694),(403,box463),(62,box695),(1798,box696),(868,box697),(434,box698),(403,box699),(93,box700),(1767,box701)] [] 7161
private theorem checked102 : leaf102.checkCount tally 6 593775 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 30 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box702 : List (Fin 31) := [1,3,5,10,25,29,30]
private noncomputable def pos103 := box702 :: pos101
private noncomputable def neg103 := box702 :: neg76
private noncomputable def mask103 := fullMask 1 box702 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box702 ||| a) eq101
private noncomputable def box703 : List (Fin 31) := [4,8,9,14,16,24,28]
private noncomputable def box704 : List (Fin 31) := [3,8,12,17,19,22,25]
private noncomputable def box705 : List (Fin 31) := [3,6,12,15,20,21,28]
private noncomputable def box706 : List (Fin 31) := [2,8,10,18,21,23,27]
private noncomputable def box707 : List (Fin 31) := [2,8,12,15,19,23,27]
private noncomputable def box708 : List (Fin 31) := [4,7,11,14,18,22,27]
private noncomputable def box709 : List (Fin 31) := [3,9,14,17,20,21,24]
private noncomputable def box710 : List (Fin 31) := [2,7,13,17,21,23,26]
private noncomputable def box711 : List (Fin 31) := [4,9,13,16,18,21,24]
private noncomputable def box712 : List (Fin 31) := [2,9,13,18,20,21,26]
private noncomputable def box713 : List (Fin 31) := [3,9,10,15,17,22,28]
private noncomputable def box714 : List (Fin 31) := [4,8,10,13,15,21,30]
private noncomputable def box715 : List (Fin 31) := [4,9,10,13,20,23,26]
private noncomputable def box716 : List (Fin 31) := [4,8,15,17,20,22,23]
private noncomputable def box717 : List (Fin 31) := [4,6,9,15,18,23,28]
private noncomputable def box718 : List (Fin 31) := [4,7,14,15,17,22,26]
private noncomputable def box719 : List (Fin 31) := [3,9,14,15,17,22,26]
private noncomputable def box720 : List (Fin 31) := [2,8,13,17,20,22,26]
private noncomputable def box721 : List (Fin 31) := [5,8,12,15,17,21,25]
private noncomputable def box722 : List (Fin 31) := [2,6,10,14,20,23,30]
private noncomputable def box723 : List (Fin 31) := [1,7,14,16,18,23,30]
private noncomputable def box724 : List (Fin 31) := [1,9,11,14,21,23,30]
private noncomputable def box725 : List (Fin 31) := [1,9,14,17,21,23,27]
private noncomputable def leaf104 : SignCertificate.Tree 31 := .leaf [(31,box703),(1023,box702),(279,box526),(31,box704),(62,box705),(1023,box14),(62,box706),(465,box707),(651,box708),(62,box709),(186,box710),(186,box711),(186,box712),(31,box713),(62,box714),(62,box715),(31,box716),(155,box717),(124,box718),(93,box719),(341,box720),(279,box721),(62,box722),(62,box723),(93,box724),(124,box725)] [] 1302
private theorem checked104 : leaf104.checkCount tally 6 593775 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 30 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box726 : List (Fin 31) := [1,4,10,18,19,25,30]
private noncomputable def pos105 := box726 :: pos103
private noncomputable def neg105 := box726 :: neg76
private noncomputable def mask105 : Nat := unionDigits% 31 1 1 mask89 [2,3,10,12,17,22,30] [1,4,9,15,21,25,26] [4,7,8,12,17,20,22] [1,5,8,13,17,23,30] [1,7,10,12,20,23,26] [2,3,5,18,22,23,30] [1,3,5,10,25,29,30] [1,4,10,18,19,25,30]
private theorem cached105 : fullMask 1 box726 ||| mask103 = mask105 := by decide +kernel
private theorem eq105 : fullUnion 1 pos105 = mask105 := (congrArg (fun a => fullMask 1 box726 ||| a) eq103).trans cached105
private noncomputable def box727 : List (Fin 31) := [2,6,10,16,21,23,28]
private noncomputable def box728 : List (Fin 31) := [3,8,11,14,17,23,27]
private noncomputable def box729 : List (Fin 31) := [2,5,11,15,21,23,29]
private noncomputable def box730 : List (Fin 31) := [1,5,12,15,23,25,29]
private noncomputable def box731 : List (Fin 31) := [1,4,12,16,20,26,30]
private noncomputable def box732 : List (Fin 31) := [2,8,13,16,18,23,26]
private noncomputable def box733 : List (Fin 31) := [4,7,10,14,16,24,27]
private noncomputable def box734 : List (Fin 31) := [5,8,10,14,16,23,26]
private noncomputable def box735 : List (Fin 31) := [5,8,12,14,16,22,25]
private noncomputable def box736 : List (Fin 31) := [4,7,12,15,16,23,26]
private noncomputable def box737 : List (Fin 31) := [4,6,9,14,20,23,27]
private noncomputable def box738 : List (Fin 31) := [3,5,10,14,17,24,30]
private noncomputable def box739 : List (Fin 31) := [3,5,10,14,21,24,28]
private noncomputable def box740 : List (Fin 31) := [3,6,8,14,21,24,28]
private noncomputable def box741 : List (Fin 31) := [3,5,9,15,21,24,28]
private noncomputable def box742 : List (Fin 31) := [2,5,12,17,18,22,30]
private noncomputable def box743 : List (Fin 31) := [3,6,12,15,17,22,28]
private noncomputable def box744 : List (Fin 31) := [2,7,12,15,21,22,27]
private noncomputable def box745 : List (Fin 31) := [2,5,9,12,21,26,30]
private noncomputable def box746 : List (Fin 31) := [2,6,10,17,21,24,27]
private noncomputable def box747 : List (Fin 31) := [2,5,9,16,22,24,29]
private noncomputable def box748 : List (Fin 31) := [2,5,8,13,22,26,30]
private noncomputable def box749 : List (Fin 31) := [3,5,12,16,20,23,27]
private noncomputable def box750 : List (Fin 31) := [4,8,12,14,15,22,27]
private noncomputable def box751 : List (Fin 31) := [2,5,14,17,20,22,28]
private noncomputable def box752 : List (Fin 31) := [1,5,13,17,21,24,29]
private noncomputable def leaf106 : SignCertificate.Tree 31 := .leaf [(2325,box727),(66495,box526),(45415,box14),(43710,box728),(17856,box729),(3565,box730),(1767,box731),(83173,box726),(20739,box732),(4743,box733),(3565,box734),(20243,box735),(1302,box736),(12555,box737),(5859,box738),(589,box739),(9083,box740),(15500,box741),(3069,box742),(30876,box743),(34441,box744),(6913,box745),(6727,box746),(5518,box747),(6200,box748),(1364,box749),(3441,box750),(3193,box751),(13547,box752)] [] 106981
private theorem checked106 : leaf106.checkCount tally 6 593775 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 30 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box753 : List (Fin 31) := [1,8,11,15,18,21,29]
private noncomputable def box754 : List (Fin 31) := [1,8,11,14,16,25,29]
private noncomputable def box755 : List (Fin 31) := [1,7,11,18,20,22,27]
private noncomputable def box756 : List (Fin 31) := [2,7,12,15,20,21,25]
private noncomputable def box757 : List (Fin 31) := [3,4,6,17,23,26,28]
private noncomputable def box758 : List (Fin 31) := [3,4,6,15,23,27,28]
private noncomputable def box759 : List (Fin 31) := [3,4,6,14,20,26,30]
private noncomputable def box760 : List (Fin 31) := [0,7,9,14,22,26,30]
private noncomputable def box761 : List (Fin 31) := [0,7,9,18,22,24,30]
private noncomputable def box762 : List (Fin 31) := [3,9,10,13,15,17,30]
private noncomputable def box763 : List (Fin 31) := [3,10,12,14,17,19,24]
private noncomputable def box764 : List (Fin 31) := [2,11,15,16,17,19,24]
private noncomputable def box765 : List (Fin 31) := [3,12,15,16,17,19,22]
private noncomputable def box766 : List (Fin 31) := [0,2,10,19,24,29,30]
private noncomputable def box767 : List (Fin 31) := [2,4,5,21,25,27,29]
private noncomputable def box768 : List (Fin 31) := [0,5,11,18,23,26,29]
private noncomputable def box769 : List (Fin 31) := [4,5,11,13,19,23,26]
private noncomputable def box770 : List (Fin 31) := [4,5,10,13,19,25,26]
private noncomputable def box771 : List (Fin 31) := [5,6,8,12,14,24,28]
private noncomputable def box772 : List (Fin 31) := [2,6,10,13,16,26,28]
private noncomputable def box773 : List (Fin 31) := [5,6,9,10,16,23,28]
private noncomputable def box774 : List (Fin 31) := [1,6,9,13,24,26,28]
private noncomputable def box775 : List (Fin 31) := [1,6,13,16,18,23,28]
private noncomputable def leaf107 : SignCertificate.Tree 31 := .leaf [(2418,box753),(7688,box754),(62527,box755),(56885,box756),(7750,box757),(19344,box758),(22568,box759),(58094,box760),(5983,box761),(38471,box762),(38471,box763),(9486,box764),(12059,box765),(13547,box766),(56792,box767),(8897,box768),(14911,box769),(17298,box770),(11842,box771),(1953,box772),(28923,box773),(7192,box774),(58838,box775),(52142,box14)] [] 138663
private theorem checked107 : leaf107.checkCount tally 6 593775 mask105 pos105 neg76 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 30 6 pos105 neg76 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 30 6 pos103 neg76 := SignCertificate.splitExcludes box726 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 30 6 pos101 neg76 := SignCertificate.splitExcludes box702 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 30 6 pos99 neg76 := SignCertificate.splitExcludes box684 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 30 6 pos97 neg76 := SignCertificate.splitExcludes box665 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 30 6 pos95 neg76 := SignCertificate.splitExcludes box647 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 30 6 pos93 neg76 := SignCertificate.splitExcludes box637 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 30 6 pos91 neg76 := SignCertificate.splitExcludes box625 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 30 6 pos89 neg76 := SignCertificate.splitExcludes box620 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 30 6 pos87 neg76 := SignCertificate.splitExcludes box603 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 30 6 pos85 neg76 := SignCertificate.splitExcludes box598 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 30 6 pos83 neg76 := SignCertificate.splitExcludes box580 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 30 6 pos81 neg76 := SignCertificate.splitExcludes box566 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 30 6 pos79 neg76 := SignCertificate.splitExcludes box555 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 30 6 pos77 neg76 := SignCertificate.splitExcludes box535 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 30 6 pos0 neg76 := SignCertificate.splitExcludes box527 (by decide) ok79 ok78
private noncomputable def box776 : List (Fin 31) := [1,3,7,9,17,25,30]
private noncomputable def pos108 := box776 :: pos76
private noncomputable def neg108 := box776 :: seedNeg
private noncomputable def mask108 := fullMask 1 box776 ||| mask76
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box776 ||| a) eq76
private noncomputable def box777 : List (Fin 31) := [4,9,13,14,18,23,27]
private noncomputable def box778 : List (Fin 31) := [4,8,13,14,19,23,27]
private noncomputable def box779 : List (Fin 31) := [4,8,12,15,21,23,26]
private noncomputable def box780 : List (Fin 31) := [4,9,14,15,20,22,26]
private noncomputable def box781 : List (Fin 31) := [2,4,13,18,22,27,29]
private noncomputable def box782 : List (Fin 31) := [2,5,12,16,20,27,29]
private noncomputable def box783 : List (Fin 31) := [2,4,15,18,22,26,29]
private noncomputable def box784 : List (Fin 31) := [2,8,13,15,20,23,29]
private noncomputable def box785 : List (Fin 31) := [5,8,10,15,18,21,29]
private noncomputable def box786 : List (Fin 31) := [5,8,12,15,18,22,27]
private noncomputable def box787 : List (Fin 31) := [2,10,13,18,21,23,27]
private noncomputable def box788 : List (Fin 31) := [2,5,13,19,21,24,29]
private noncomputable def box789 : List (Fin 31) := [5,10,12,14,21,22,26]
private noncomputable def leaf109 : SignCertificate.Tree 31 := .leaf [(651,box14),(651,box776),(62,box777),(186,box778),(124,box779),(93,box780),(93,box781),(155,box782),(93,box783),(186,box784),(93,box785),(62,box786),(93,box787),(31,box788),(310,box789)] [] 651
private theorem checked109 : leaf109.checkCount tally 6 593775 mask76 pos76 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 30 6 pos76 neg108 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf109 thresholdOK eq76 checked109
private noncomputable def box790 : List (Fin 31) := [1,7,10,13,17,22,26]
private noncomputable def pos110 := box790 :: pos108
private noncomputable def neg110 := box790 :: seedNeg
private noncomputable def mask110 := fullMask 1 box790 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box790 ||| a) eq108
private noncomputable def box791 : List (Fin 31) := [4,5,8,14,22,25,30]
private noncomputable def box792 : List (Fin 31) := [3,5,12,15,19,25,29]
private noncomputable def box793 : List (Fin 31) := [3,5,9,18,21,25,29]
private noncomputable def box794 : List (Fin 31) := [3,4,13,19,21,23,30]
private noncomputable def box795 : List (Fin 31) := [4,5,9,15,20,27,29]
private noncomputable def box796 : List (Fin 31) := [3,5,9,15,21,24,30]
private noncomputable def leaf111 : SignCertificate.Tree 31 := .leaf [(31,box791),(217,box14),(372,box790),(62,box792),(31,box793),(62,box794),(62,box312),(62,box795),(62,box796)] [] 217
private theorem checked111 : leaf111.checkCount tally 6 593775 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 30 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box797 : List (Fin 31) := [2,4,9,15,18,22,25]
private noncomputable def pos112 := box797 :: pos110
private noncomputable def neg112 := box797 :: seedNeg
private noncomputable def mask112 := fullMask 1 box797 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box797 ||| a) eq110
private noncomputable def box798 : List (Fin 31) := [1,7,10,17,21,26,30]
private noncomputable def box799 : List (Fin 31) := [5,8,10,14,16,23,29]
private noncomputable def box800 : List (Fin 31) := [3,5,12,14,17,26,30]
private noncomputable def box801 : List (Fin 31) := [1,9,13,14,19,27,30]
private noncomputable def box802 : List (Fin 31) := [3,7,8,13,19,27,30]
private noncomputable def box803 : List (Fin 31) := [3,7,12,13,21,23,29]
private noncomputable def box804 : List (Fin 31) := [1,8,13,14,21,26,30]
private noncomputable def box805 : List (Fin 31) := [1,6,12,14,23,27,30]
private noncomputable def box806 : List (Fin 31) := [5,7,9,11,21,27,29]
private noncomputable def box807 : List (Fin 31) := [4,5,10,12,21,25,30]
private noncomputable def box808 : List (Fin 31) := [4,5,10,13,21,27,29]
private noncomputable def box809 : List (Fin 31) := [3,8,10,12,20,26,29]
private noncomputable def leaf113 : SignCertificate.Tree 31 := .leaf [(93,box798),(930,box799),(372,box800),(6510,box797),(5828,box14),(124,box801),(775,box802),(1023,box803),(2418,box804),(713,box805),(682,box806),(62,box807),(279,box808),(434,box809)] [(62,box15)] 4557
private theorem checked113 : leaf113.checkCount tally 6 593775 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 30 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box810 : List (Fin 31) := [0,4,8,14,21,26,30]
private noncomputable def pos114 := box810 :: pos112
private noncomputable def neg114 := box810 :: seedNeg
private noncomputable def mask114 := fullMask 1 box810 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box810 ||| a) eq112
private noncomputable def box811 : List (Fin 31) := [3,7,10,13,18,22,23]
private noncomputable def pos115 := box811 :: pos112
private noncomputable def neg115 := box811 :: neg114
private noncomputable def mask115 := fullMask 1 box811 ||| mask112
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box811 ||| a) eq112
private noncomputable def box812 : List (Fin 31) := [2,9,10,17,21,23,29]
private noncomputable def box813 : List (Fin 31) := [2,9,11,18,20,26,27]
private noncomputable def box814 : List (Fin 31) := [3,6,8,16,20,27,29]
private noncomputable def box815 : List (Fin 31) := [5,7,11,15,17,25,27]
private noncomputable def box816 : List (Fin 31) := [5,7,16,17,19,23,25]
private noncomputable def box817 : List (Fin 31) := [2,6,12,15,20,25,29]
private noncomputable def box818 : List (Fin 31) := [2,5,14,18,20,27,28]
private noncomputable def box819 : List (Fin 31) := [2,5,9,17,23,27,29]
private noncomputable def box820 : List (Fin 31) := [2,5,12,17,19,27,29]
private noncomputable def leaf116 : SignCertificate.Tree 31 := .leaf [(31,box812),(31,box813),(31,box814),(1953,box810),(744,box815),(93,box816),(1922,box811),(775,box817),(1953,box14),(155,box818),(248,box819),(713,box820)] [] 1953
private theorem checked116 : leaf116.checkCount tally 6 593775 mask112 pos112 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 30 6 pos112 neg115 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf116 thresholdOK eq112 checked116
private noncomputable def box821 : List (Fin 31) := [3,8,9,13,15,18,27]
private noncomputable def pos117 := box821 :: pos115
private noncomputable def neg117 := box821 :: neg114
private noncomputable def mask117 := fullMask 1 box821 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box821 ||| a) eq115
private noncomputable def box822 : List (Fin 31) := [2,7,12,18,20,23,28]
private noncomputable def box823 : List (Fin 31) := [4,7,14,17,22,23,25]
private noncomputable def box824 : List (Fin 31) := [5,7,13,16,21,23,25]
private noncomputable def box825 : List (Fin 31) := [2,5,12,18,21,22,30]
private noncomputable def box826 : List (Fin 31) := [2,5,12,15,21,25,29]
private noncomputable def box827 : List (Fin 31) := [2,5,10,17,22,25,29]
private noncomputable def box828 : List (Fin 31) := [3,5,12,17,19,23,29]
private noncomputable def box829 : List (Fin 31) := [5,7,10,18,21,23,26]
private noncomputable def box830 : List (Fin 31) := [2,7,11,17,23,25,27]
private noncomputable def leaf118 : SignCertificate.Tree 31 := .leaf [(186,box810),(186,box821),(62,box822),(248,box14),(31,box823),(31,box824),(31,box825),(31,box826),(62,box827),(31,box828),(31,box829),(31,box830)] [] 217
private theorem checked118 : leaf118.checkCount tally 6 593775 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 30 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box831 : List (Fin 31) := [1,2,8,14,20,23,30]
private noncomputable def pos119 := box831 :: pos117
private noncomputable def neg119 := box831 :: neg114
private noncomputable def mask119 : Nat := unionDigits% 31 1 1 seedMask [0,4,13,17,22,25,28] [0,7,9,13,20,26,29] [1,3,7,9,17,25,30] [1,7,10,13,17,22,26] [2,4,9,15,18,22,25] [3,7,10,13,18,22,23] [3,8,9,13,15,18,27] [1,2,8,14,20,23,30]
private theorem cached119 : fullMask 1 box831 ||| mask117 = mask119 := by decide +kernel
private theorem eq119 : fullUnion 1 pos119 = mask119 := (congrArg (fun a => fullMask 1 box831 ||| a) eq117).trans cached119
private noncomputable def box832 : List (Fin 31) := [5,9,10,17,18,24,26]
private noncomputable def box833 : List (Fin 31) := [4,7,10,15,18,22,29]
private noncomputable def box834 : List (Fin 31) := [4,9,12,13,18,25,27]
private noncomputable def box835 : List (Fin 31) := [3,5,9,14,21,26,29]
private noncomputable def box836 : List (Fin 31) := [4,10,11,15,21,22,26]
private noncomputable def box837 : List (Fin 31) := [5,8,12,15,17,22,27]
private noncomputable def box838 : List (Fin 31) := [3,5,10,17,18,26,29]
private noncomputable def box839 : List (Fin 31) := [3,7,10,15,22,26,27]
private noncomputable def box840 : List (Fin 31) := [3,7,13,17,21,22,27]
private noncomputable def box841 : List (Fin 31) := [4,7,11,15,21,24,26]
private noncomputable def box842 : List (Fin 31) := [5,7,10,12,17,25,29]
private noncomputable def box843 : List (Fin 31) := [5,6,10,13,17,25,29]
private noncomputable def box844 : List (Fin 31) := [4,7,13,17,21,23,25]
private noncomputable def leaf120 : SignCertificate.Tree 31 := .leaf [(62,box832),(868,box831),(868,box14),(155,box833),(403,box834),(310,box835),(186,box836),(93,box837),(186,box838),(62,box839),(310,box840),(62,box841),(124,box842),(93,box843),(62,box844)] [] 868
private theorem checked120 : leaf120.checkCount tally 6 593775 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 30 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box845 : List (Fin 31) := [1,3,12,15,19,22,29]
private noncomputable def pos121 := box845 :: pos119
private noncomputable def neg121 := box845 :: neg114
private noncomputable def mask121 := fullMask 1 box845 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box845 ||| a) eq119
private noncomputable def box846 : List (Fin 31) := [2,7,9,16,23,25,28]
private noncomputable def box847 : List (Fin 31) := [5,9,13,15,17,24,25]
private noncomputable def box848 : List (Fin 31) := [6,8,10,14,18,23,27]
private noncomputable def box849 : List (Fin 31) := [6,9,12,14,18,24,25]
private noncomputable def box850 : List (Fin 31) := [5,9,10,13,18,25,27]
private noncomputable def box851 : List (Fin 31) := [5,7,10,13,17,25,28]
private noncomputable def box852 : List (Fin 31) := [4,7,10,13,18,25,28]
private noncomputable def box853 : List (Fin 31) := [5,7,10,17,20,23,26]
private noncomputable def box854 : List (Fin 31) := [5,7,10,16,18,23,27]
private noncomputable def box855 : List (Fin 31) := [5,7,11,16,22,23,25]
private noncomputable def box856 : List (Fin 31) := [4,9,11,16,18,23,26]
private noncomputable def box857 : List (Fin 31) := [2,7,13,16,20,25,27]
private noncomputable def box858 : List (Fin 31) := [5,9,12,13,17,23,27]
private noncomputable def box859 : List (Fin 31) := [2,8,13,17,20,23,27]
private noncomputable def box860 : List (Fin 31) := [2,9,10,17,21,25,27]
private noncomputable def box861 : List (Fin 31) := [2,7,9,13,20,25,30]
private noncomputable def box862 : List (Fin 31) := [2,6,9,13,21,25,30]
private noncomputable def leaf122 : SignCertificate.Tree 31 := .leaf [(155,box846),(961,box810),(124,box847),(1085,box845),(868,box14),(31,box848),(93,box849),(217,box850),(31,box851),(248,box852),(31,box853),(403,box854),(124,box855),(93,box856),(62,box857),(155,box858),(93,box859),(124,box860),(31,box861),(93,box862)] [(217,box15)] 1085
private theorem checked122 : leaf122.checkCount tally 6 593775 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 30 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box863 : List (Fin 31) := [2,5,10,13,17,23,29]
private noncomputable def pos123 := box863 :: pos121
private noncomputable def neg123 := box863 :: neg114
private noncomputable def mask123 := fullMask 1 box863 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box863 ||| a) eq121
private noncomputable def box864 : List (Fin 31) := [3,8,10,15,20,24,27]
private noncomputable def box865 : List (Fin 31) := [3,9,14,18,20,22,25]
private noncomputable def box866 : List (Fin 31) := [3,7,12,17,21,22,27]
private noncomputable def box867 : List (Fin 31) := [5,7,9,15,19,24,27]
private noncomputable def box868 : List (Fin 31) := [6,7,12,15,18,21,27]
private noncomputable def box869 : List (Fin 31) := [7,9,12,17,18,20,25]
private noncomputable def leaf124 : SignCertificate.Tree 31 := .leaf [(217,box14),(217,box810),(93,box864),(217,box863),(62,box865),(62,box866),(31,box867),(31,box868),(31,box869)] [] 217
private theorem checked124 : leaf124.checkCount tally 6 593775 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 30 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box870 : List (Fin 31) := [3,7,9,12,17,23,29]
private noncomputable def pos125 := box870 :: pos123
private noncomputable def neg125 := box870 :: neg114
private noncomputable def mask125 := fullMask 1 box870 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box870 ||| a) eq123
private noncomputable def box871 : List (Fin 31) := [1,5,12,18,22,23,30]
private noncomputable def box872 : List (Fin 31) := [5,7,10,17,19,22,25]
private noncomputable def box873 : List (Fin 31) := [2,10,13,15,19,22,27]
private noncomputable def box874 : List (Fin 31) := [2,6,10,18,20,26,27]
private noncomputable def box875 : List (Fin 31) := [5,8,11,15,18,21,25]
private noncomputable def box876 : List (Fin 31) := [4,5,13,15,18,25,27]
private noncomputable def box877 : List (Fin 31) := [4,10,11,14,18,23,25]
private noncomputable def box878 : List (Fin 31) := [2,5,13,18,21,24,27]
private noncomputable def box879 : List (Fin 31) := [2,10,15,18,19,22,25]
private noncomputable def box880 : List (Fin 31) := [2,5,9,17,20,26,29]
private noncomputable def box881 : List (Fin 31) := [2,5,9,13,19,27,30]
private noncomputable def box882 : List (Fin 31) := [1,5,13,15,18,27,30]
private noncomputable def box883 : List (Fin 31) := [1,9,12,18,20,24,27]
private noncomputable def box884 : List (Fin 31) := [5,8,9,14,18,23,27]
private noncomputable def box885 : List (Fin 31) := [5,9,10,15,16,22,27]
private noncomputable def box886 : List (Fin 31) := [5,10,13,15,18,19,25]
private noncomputable def box887 : List (Fin 31) := [2,5,10,15,22,25,29]
private noncomputable def box888 : List (Fin 31) := [1,5,14,18,20,27,28]
private noncomputable def box889 : List (Fin 31) := [3,5,12,15,20,25,27]
private noncomputable def leaf126 : SignCertificate.Tree 31 := .leaf [(310,box871),(1302,box872),(12059,box810),(12679,box14),(11873,box870),(217,box706),(4557,box873),(589,box874),(31,box875),(651,box876),(310,box877),(4154,box878),(2294,box879),(372,box880),(62,box881),(589,box882),(62,box883),(310,box884),(341,box885),(2635,box886),(775,box887),(341,box888),(1147,box889)] [] 13020
private theorem checked126 : leaf126.checkCount tally 6 593775 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 30 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box890 : List (Fin 31) := [2,5,11,13,21,26,28]
private noncomputable def box891 : List (Fin 31) := [5,7,8,10,20,26,28]
private noncomputable def box892 : List (Fin 31) := [1,5,7,10,24,29,30]
private noncomputable def box893 : List (Fin 31) := [3,4,7,10,21,28,30]
private noncomputable def box894 : List (Fin 31) := [1,10,15,17,20,21,26]
private noncomputable def box895 : List (Fin 31) := [1,10,14,17,21,22,25]
private noncomputable def box896 : List (Fin 31) := [1,12,13,17,19,21,27]
private noncomputable def box897 : List (Fin 31) := [1,10,14,16,20,21,27]
private noncomputable def box898 : List (Fin 31) := [8,10,11,14,15,19,25]
private noncomputable def box899 : List (Fin 31) := [6,7,14,15,18,19,24]
private noncomputable def box900 : List (Fin 31) := [2,5,8,12,20,25,30]
private noncomputable def box901 : List (Fin 31) := [5,8,12,15,17,21,23]
private noncomputable def box902 : List (Fin 31) := [4,8,9,13,21,22,27]
private noncomputable def box903 : List (Fin 31) := [1,4,9,17,23,26,29]
private noncomputable def box904 : List (Fin 31) := [3,4,8,14,20,27,29]
private noncomputable def box905 : List (Fin 31) := [1,4,10,13,23,28,29]
private noncomputable def box906 : List (Fin 31) := [4,8,9,14,18,23,27]
private noncomputable def box907 : List (Fin 31) := [3,7,8,13,18,27,29]
private noncomputable def box908 : List (Fin 31) := [3,9,12,14,18,22,26]
private noncomputable def box909 : List (Fin 31) := [3,7,12,15,18,22,27]
private noncomputable def box910 : List (Fin 31) := [6,7,9,14,18,21,27]
private noncomputable def box911 : List (Fin 31) := [2,4,7,11,21,27,30]
private noncomputable def box912 : List (Fin 31) := [2,6,10,15,21,23,29]
private noncomputable def box913 : List (Fin 31) := [2,7,10,14,21,23,29]
private noncomputable def leaf127 : SignCertificate.Tree 31 := .leaf [(124,box890),(713,box891),(434,box892),(2697,box893),(2108,box894),(9827,box895),(310,box896),(8246,box897),(4836,box898),(55552,box14),(3100,box899),(49135,box900),(13392,box901),(2108,box902),(38161,box903),(3596,box904),(4712,box905),(992,box906),(5642,box907),(14446,box908),(37417,box909),(2201,box910),(3286,box911),(8246,box810),(2945,box912),(8308,box913)] [] 63798
private theorem checked127 : leaf127.checkCount tally 6 593775 mask125 pos125 neg114 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 30 6 pos125 neg114 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf127 thresholdOK eq125 checked127
private theorem ok125 : SignCertificate.Excludes 30 6 pos123 neg114 := SignCertificate.splitExcludes box870 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 30 6 pos121 neg114 := SignCertificate.splitExcludes box863 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 30 6 pos119 neg114 := SignCertificate.splitExcludes box845 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 30 6 pos117 neg114 := SignCertificate.splitExcludes box831 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 30 6 pos115 neg114 := SignCertificate.splitExcludes box821 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 30 6 pos112 neg114 := SignCertificate.splitExcludes box811 (by decide) ok117 ok116
private noncomputable def box914 : List (Fin 31) := [3,5,7,10,13,20,29]
private noncomputable def pos128 := box914 :: pos114
private noncomputable def neg128 := box914 :: seedNeg
private noncomputable def mask128 := fullMask 1 box914 ||| mask114
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box914 ||| a) eq114
private noncomputable def box915 : List (Fin 31) := [2,9,13,17,23,24,26]
private noncomputable def box916 : List (Fin 31) := [1,4,12,21,23,26,30]
private noncomputable def box917 : List (Fin 31) := [1,4,14,18,23,26,30]
private noncomputable def box918 : List (Fin 31) := [1,12,15,17,22,25,27]
private noncomputable def box919 : List (Fin 31) := [2,9,14,18,21,22,27]
private noncomputable def box920 : List (Fin 31) := [1,9,16,18,22,25,27]
private noncomputable def leaf129 : SignCertificate.Tree 31 := .leaf [(310,box914),(217,box14),(93,box915),(31,box916),(93,box917),(62,box918),(93,box919),(31,box920),(31,box618)] [] 217
private theorem checked129 : leaf129.checkCount tally 6 593775 mask114 pos114 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 30 6 pos114 neg128 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf129 thresholdOK eq114 checked129
private noncomputable def box921 : List (Fin 31) := [0,8,12,17,20,23,27]
private noncomputable def pos130 := box921 :: pos128
private noncomputable def neg130 := box921 :: seedNeg
private noncomputable def mask130 : Nat := unionDigits% 31 1 1 seedMask [0,4,13,17,22,25,28] [0,7,9,13,20,26,29] [1,3,7,9,17,25,30] [1,7,10,13,17,22,26] [2,4,9,15,18,22,25] [0,4,8,14,21,26,30] [3,5,7,10,13,20,29] [0,8,12,17,20,23,27]
private theorem cached130 : fullMask 1 box921 ||| mask128 = mask130 := by decide +kernel
private theorem eq130 : fullUnion 1 pos130 = mask130 := (congrArg (fun a => fullMask 1 box921 ||| a) eq128).trans cached130
private noncomputable def box922 : List (Fin 31) := [2,5,7,10,14,25,30]
private noncomputable def pos131 := box922 :: pos128
private noncomputable def neg131 := box922 :: neg130
private noncomputable def mask131 : Nat := unionDigits% 31 1 1 seedMask [0,4,13,17,22,25,28] [0,7,9,13,20,26,29] [1,3,7,9,17,25,30] [1,7,10,13,17,22,26] [2,4,9,15,18,22,25] [0,4,8,14,21,26,30] [3,5,7,10,13,20,29] [2,5,7,10,14,25,30]
private theorem cached131 : fullMask 1 box922 ||| mask128 = mask131 := by decide +kernel
private theorem eq131 : fullUnion 1 pos131 = mask131 := (congrArg (fun a => fullMask 1 box922 ||| a) eq128).trans cached131
private noncomputable def box923 : List (Fin 31) := [3,4,11,18,20,26,29]
private noncomputable def box924 : List (Fin 31) := [4,9,12,15,20,21,26]
private noncomputable def box925 : List (Fin 31) := [3,9,14,15,18,22,27]
private noncomputable def box926 : List (Fin 31) := [3,8,9,17,20,22,29]
private noncomputable def leaf132 : SignCertificate.Tree 31 := .leaf [(217,box922),(124,box923),(217,box14),(217,box921),(93,box924),(62,box925),(31,box926)] [] 217
private theorem checked132 : leaf132.checkCount tally 6 593775 mask128 pos128 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 30 6 pos128 neg131 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf132 thresholdOK eq128 checked132
private noncomputable def box927 : List (Fin 31) := [4,7,10,12,15,17,23]
private noncomputable def pos133 := box927 :: pos131
private noncomputable def neg133 := box927 :: neg130
private noncomputable def mask133 := fullMask 1 box927 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box927 ||| a) eq131
private noncomputable def box928 : List (Fin 31) := [2,3,14,20,22,27,29]
private noncomputable def box929 : List (Fin 31) := [1,3,13,19,23,27,30]
private noncomputable def box930 : List (Fin 31) := [2,3,9,20,22,29,30]
private noncomputable def box931 : List (Fin 31) := [2,7,9,14,22,26,29]
private noncomputable def box932 : List (Fin 31) := [2,5,9,18,20,25,30]
private noncomputable def box933 : List (Fin 31) := [1,5,13,18,22,26,29]
private noncomputable def box934 : List (Fin 31) := [3,5,8,14,21,26,30]
private noncomputable def leaf134 : SignCertificate.Tree 31 := .leaf [(217,box927),(217,box14),(62,box928),(31,box929),(31,box930),(62,box931),(62,box932),(62,box933),(93,box934),(124,box921)] [] 217
private theorem checked134 : leaf134.checkCount tally 6 593775 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 30 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box935 : List (Fin 31) := [2,3,9,14,18,25,29]
private noncomputable def pos135 := box935 :: pos133
private noncomputable def neg135 := box935 :: neg130
private noncomputable def mask135 := fullMask 1 box935 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box935 ||| a) eq133
private noncomputable def box936 : List (Fin 31) := [1,5,10,17,22,26,30]
private noncomputable def box937 : List (Fin 31) := [5,7,12,15,18,22,26]
private noncomputable def box938 : List (Fin 31) := [5,7,13,15,20,22,25]
private noncomputable def box939 : List (Fin 31) := [4,7,13,15,19,22,26]
private noncomputable def box940 : List (Fin 31) := [4,5,10,13,20,23,30]
private noncomputable def box941 : List (Fin 31) := [4,5,11,13,21,22,30]
private noncomputable def box942 : List (Fin 31) := [4,7,10,13,15,25,30]
private noncomputable def box943 : List (Fin 31) := [1,7,10,15,21,26,30]
private noncomputable def box944 : List (Fin 31) := [4,8,10,13,17,24,28]
private noncomputable def box945 : List (Fin 31) := [4,6,10,14,17,22,30]
private noncomputable def box946 : List (Fin 31) := [5,7,10,14,20,22,27]
private noncomputable def leaf136 : SignCertificate.Tree 31 := .leaf [(341,box921),(31,box936),(403,box14),(434,box935),(62,box937),(31,box938),(93,box939),(93,box940),(62,box165),(62,box941),(62,box942),(93,box943),(31,box944),(31,box945),(93,box946)] [] 434
private theorem checked136 : leaf136.checkCount tally 6 593775 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 30 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box947 : List (Fin 31) := [2,5,9,13,18,23,29]
private noncomputable def pos137 := box947 :: pos135
private noncomputable def neg137 := box947 :: neg130
private noncomputable def mask137 := fullMask 1 box947 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box947 ||| a) eq135
private noncomputable def box948 : List (Fin 31) := [1,6,11,15,20,26,30]
private noncomputable def box949 : List (Fin 31) := [1,4,14,15,21,27,30]
private noncomputable def box950 : List (Fin 31) := [3,7,12,15,21,22,26]
private noncomputable def box951 : List (Fin 31) := [4,8,10,14,21,22,26]
private noncomputable def box952 : List (Fin 31) := [3,7,10,14,17,22,30]
private noncomputable def box953 : List (Fin 31) := [3,4,8,16,21,26,30]
private noncomputable def box954 : List (Fin 31) := [1,4,10,20,22,26,30]
private noncomputable def box955 : List (Fin 31) := [3,7,10,14,19,25,27]
private noncomputable def box956 : List (Fin 31) := [4,7,12,15,19,23,25]
private noncomputable def box957 : List (Fin 31) := [3,7,11,15,19,24,26]
private noncomputable def box958 : List (Fin 31) := [1,4,10,15,24,27,30]
private noncomputable def leaf138 : SignCertificate.Tree 31 := .leaf [(31,box948),(434,box14),(217,box921),(124,box949),(434,box947),(93,box950),(155,box951),(155,box952),(62,box953),(31,box954),(62,box955),(31,box956),(62,box957),(31,box958)] [] 434
private theorem checked138 : leaf138.checkCount tally 6 593775 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 30 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box959 : List (Fin 31) := [2,8,12,14,18,21,25]
private noncomputable def pos139 := box959 :: pos137
private noncomputable def neg139 := box959 :: neg130
private noncomputable def mask139 := fullMask 1 box959 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box959 ||| a) eq137
private noncomputable def box960 : List (Fin 31) := [3,4,10,14,20,25,30]
private noncomputable def box961 : List (Fin 31) := [1,5,8,15,23,27,30]
private noncomputable def box962 : List (Fin 31) := [1,5,9,15,22,27,30]
private noncomputable def box963 : List (Fin 31) := [4,7,9,13,21,23,27]
private noncomputable def box964 : List (Fin 31) := [1,4,13,16,23,26,29]
private noncomputable def box965 : List (Fin 31) := [1,4,9,15,23,28,30]
private noncomputable def box966 : List (Fin 31) := [4,5,9,11,23,26,29]
private noncomputable def box967 : List (Fin 31) := [3,7,10,15,20,22,27]
private noncomputable def box968 : List (Fin 31) := [1,7,10,15,21,26,29]
private noncomputable def box969 : List (Fin 31) := [3,7,10,13,19,23,29]
private noncomputable def box970 : List (Fin 31) := [4,7,10,13,16,23,29]
private noncomputable def box971 : List (Fin 31) := [4,7,9,16,20,22,26]
private noncomputable def box972 : List (Fin 31) := [2,5,7,15,23,26,30]
private noncomputable def box973 : List (Fin 31) := [3,5,9,13,20,27,29]
private noncomputable def box974 : List (Fin 31) := [3,5,9,15,17,26,30]
private noncomputable def box975 : List (Fin 31) := [3,5,7,15,23,26,29]
private noncomputable def box976 : List (Fin 31) := [3,5,9,12,20,26,30]
private noncomputable def box977 : List (Fin 31) := [1,4,10,18,20,27,30]
private noncomputable def box978 : List (Fin 31) := [1,3,10,17,22,28,30]
private noncomputable def box979 : List (Fin 31) := [1,5,10,16,21,26,30]
private noncomputable def box980 : List (Fin 31) := [1,5,10,17,23,24,30]
private noncomputable def box981 : List (Fin 31) := [3,6,10,17,21,23,26]
private noncomputable def leaf140 : SignCertificate.Tree 31 := .leaf [(62,box960),(31,box921),(1054,box14),(1023,box959),(31,box961),(372,box962),(31,box963),(372,box964),(62,box965),(31,box966),(403,box967),(31,box968),(31,box969),(310,box970),(155,box971),(62,box972),(155,box973),(62,box974),(62,box975),(217,box976),(62,box977),(62,box978),(62,box979),(31,box980),(31,box981)] [] 1085
private theorem checked140 : leaf140.checkCount tally 6 593775 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 30 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box982 : List (Fin 31) := [2,3,10,17,22,24,30]
private noncomputable def box983 : List (Fin 31) := [2,3,10,16,20,26,30]
private noncomputable def box984 : List (Fin 31) := [2,3,10,12,22,28,30]
private noncomputable def box985 : List (Fin 31) := [2,3,9,19,21,25,30]
private noncomputable def box986 : List (Fin 31) := [2,5,8,16,19,25,30]
private noncomputable def box987 : List (Fin 31) := [3,7,10,14,20,23,26]
private noncomputable def box988 : List (Fin 31) := [1,5,14,17,20,23,29]
private noncomputable def box989 : List (Fin 31) := [2,7,9,12,22,23,30]
private noncomputable def box990 : List (Fin 31) := [4,9,11,15,17,21,25]
private noncomputable def box991 : List (Fin 31) := [4,6,12,13,15,22,29]
private noncomputable def box992 : List (Fin 31) := [1,5,10,17,22,24,29]
private noncomputable def box993 : List (Fin 31) := [1,5,10,15,20,27,29]
private noncomputable def box994 : List (Fin 31) := [1,5,9,13,23,26,30]
private noncomputable def box995 : List (Fin 31) := [1,5,10,12,21,27,30]
private noncomputable def box996 : List (Fin 31) := [1,4,10,16,21,27,29]
private noncomputable def box997 : List (Fin 31) := [2,7,13,17,18,23,27]
private noncomputable def box998 : List (Fin 31) := [1,7,13,15,21,25,27]
private noncomputable def box999 : List (Fin 31) := [2,5,14,15,18,25,29]
private noncomputable def box1000 : List (Fin 31) := [2,6,8,14,22,25,29]
private noncomputable def box1001 : List (Fin 31) := [2,4,7,14,25,27,29]
private noncomputable def box1002 : List (Fin 31) := [1,3,13,14,21,27,30]
private noncomputable def box1003 : List (Fin 31) := [4,8,10,14,17,22,26]
private noncomputable def box1004 : List (Fin 31) := [4,8,11,13,18,21,26]
private noncomputable def box1005 : List (Fin 31) := [3,8,12,13,18,22,27]
private noncomputable def box1006 : List (Fin 31) := [4,7,9,15,18,22,26]
private noncomputable def box1007 : List (Fin 31) := [3,7,9,13,18,24,28]
private noncomputable def box1008 : List (Fin 31) := [4,7,10,13,16,20,29]
private noncomputable def box1009 : List (Fin 31) := [3,7,9,12,17,25,29]
private noncomputable def leaf141 : SignCertificate.Tree 31 := .leaf [(4526,box982),(26350,box983),(44020,box984),(67766,box985),(45570,box986),(84351,box987),(54064,box988),(5084,box989),(237553,box14),(154101,box921),(51026,box990),(57877,box991),(39494,box992),(7037,box993),(39742,box994),(76539,box995),(16430,box996),(13547,box997),(35526,box998),(88443,box999),(55459,box1000),(124,box1001),(41292,box1002),(27156,box1003),(62310,box1004),(6293,box1005),(110980,box1006),(69316,box1007),(24986,box1008),(6975,box1009)] [] 350889
private theorem checked141 : leaf141.checkCount tally 6 593775 mask139 pos139 neg130 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 30 6 pos139 neg130 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf141 thresholdOK eq139 checked141
private theorem ok139 : SignCertificate.Excludes 30 6 pos137 neg130 := SignCertificate.splitExcludes box959 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 30 6 pos135 neg130 := SignCertificate.splitExcludes box947 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 30 6 pos133 neg130 := SignCertificate.splitExcludes box935 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 30 6 pos131 neg130 := SignCertificate.splitExcludes box927 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 30 6 pos128 neg130 := SignCertificate.splitExcludes box922 (by decide) ok133 ok132
private noncomputable def box1010 : List (Fin 31) := [2,7,12,13,14,20,25]
private noncomputable def pos142 := box1010 :: pos130
private noncomputable def neg142 := box1010 :: seedNeg
private noncomputable def mask142 := fullMask 1 box1010 ||| mask130
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box1010 ||| a) eq130
private noncomputable def box1011 : List (Fin 31) := [4,5,9,15,20,24,29]
private noncomputable def box1012 : List (Fin 31) := [3,5,10,18,20,23,29]
private noncomputable def box1013 : List (Fin 31) := [3,5,9,20,22,23,29]
private noncomputable def box1014 : List (Fin 31) := [1,4,15,18,21,26,30]
private noncomputable def box1015 : List (Fin 31) := [1,4,9,19,25,27,30]
private noncomputable def box1016 : List (Fin 31) := [1,8,9,18,25,26,29]
private noncomputable def box1017 : List (Fin 31) := [4,8,10,17,18,22,27]
private noncomputable def box1018 : List (Fin 31) := [3,5,8,15,18,27,30]
private noncomputable def box1019 : List (Fin 31) := [3,5,9,15,22,23,30]
private noncomputable def box1020 : List (Fin 31) := [1,5,9,17,23,27,30]
private noncomputable def box1021 : List (Fin 31) := [1,4,10,18,22,28,30]
private noncomputable def box1022 : List (Fin 31) := [4,5,8,16,22,24,29]
private noncomputable def box1023 : List (Fin 31) := [3,4,9,17,23,26,29]
private noncomputable def box1024 : List (Fin 31) := [3,5,8,16,19,25,30]
private noncomputable def box1025 : List (Fin 31) := [1,8,10,19,22,25,29]
private noncomputable def leaf143 : SignCertificate.Tree 31 := .leaf [(1612,box1010),(31,box1011),(310,box1012),(124,box1013),(1302,box14),(62,box1014),(186,box1015),(62,box1016),(496,box1017),(124,box1018),(155,box1019),(496,box1020),(248,box1021),(31,box1022),(248,box1023),(31,box1024),(248,box1025)] [] 1302
private theorem checked143 : leaf143.checkCount tally 6 593775 mask130 pos130 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 30 6 pos130 neg142 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf143 thresholdOK eq130 checked143
private noncomputable def box1026 : List (Fin 31) := [1,5,7,13,18,25,29]
private noncomputable def pos144 := box1026 :: pos142
private noncomputable def neg144 := box1026 :: seedNeg
private noncomputable def mask144 := fullMask 1 box1026 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box1026 ||| a) eq142
private noncomputable def box1027 : List (Fin 31) := [4,8,10,14,20,22,27]
private noncomputable def box1028 : List (Fin 31) := [2,9,12,14,17,23,30]
private noncomputable def box1029 : List (Fin 31) := [3,9,10,17,21,22,27]
private noncomputable def box1030 : List (Fin 31) := [3,8,12,15,21,23,26]
private noncomputable def box1031 : List (Fin 31) := [3,8,10,15,21,23,27]
private noncomputable def box1032 : List (Fin 31) := [2,4,10,17,19,27,30]
private noncomputable def box1033 : List (Fin 31) := [2,4,10,14,22,27,30]
private noncomputable def box1034 : List (Fin 31) := [2,4,9,18,21,26,30]
private noncomputable def box1035 : List (Fin 31) := [2,9,13,15,17,22,30]
private noncomputable def box1036 : List (Fin 31) := [4,9,11,14,20,22,26]
private noncomputable def box1037 : List (Fin 31) := [3,8,14,16,20,22,26]
private noncomputable def leaf145 : SignCertificate.Tree 31 := .leaf [(217,box1026),(217,box14),(31,box1027),(62,box1028),(31,box1029),(93,box1030),(62,box1031),(62,box1032),(31,box1033),(31,box1034),(31,box1035),(62,box1036),(31,box1037)] [] 217
private theorem checked145 : leaf145.checkCount tally 6 593775 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 30 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box1038 : List (Fin 31) := [1,5,10,13,15,22,30]
private noncomputable def pos146 := box1038 :: pos144
private noncomputable def neg146 := box1038 :: seedNeg
private noncomputable def mask146 := fullMask 1 box1038 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box1038 ||| a) eq144
private noncomputable def box1039 : List (Fin 31) := [3,8,12,18,20,23,25]
private noncomputable def box1040 : List (Fin 31) := [2,4,12,17,21,26,29]
private noncomputable def box1041 : List (Fin 31) := [3,4,9,18,21,26,29]
private noncomputable def box1042 : List (Fin 31) := [2,7,11,17,21,25,27]
private noncomputable def box1043 : List (Fin 31) := [4,7,9,14,19,25,27]
private noncomputable def box1044 : List (Fin 31) := [4,8,9,13,19,25,27]
private noncomputable def box1045 : List (Fin 31) := [3,7,12,16,20,23,26]
private noncomputable def box1046 : List (Fin 31) := [4,7,9,18,21,23,26]
private noncomputable def box1047 : List (Fin 31) := [3,7,9,16,21,24,27]
private noncomputable def box1048 : List (Fin 31) := [2,7,8,14,23,27,29]
private noncomputable def box1049 : List (Fin 31) := [2,8,12,14,18,24,29]
private noncomputable def leaf147 : SignCertificate.Tree 31 := .leaf [(217,box1038),(217,box14),(31,box1039),(31,box1040),(93,box1041),(31,box1042),(31,box1043),(31,box1044),(62,box1045),(62,box859),(31,box1046),(31,box1047),(31,box1048),(62,box1049)] [] 217
private theorem checked147 : leaf147.checkCount tally 6 593775 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 30 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box1050 : List (Fin 31) := [3,5,9,13,18,22,26]
private noncomputable def pos148 := box1050 :: pos146
private noncomputable def neg148 := box1050 :: seedNeg
private noncomputable def mask148 := fullMask 1 box1050 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box1050 ||| a) eq146
private noncomputable def box1051 : List (Fin 31) := [2,7,8,15,19,26,30]
private noncomputable def box1052 : List (Fin 31) := [1,8,14,15,21,23,30]
private noncomputable def box1053 : List (Fin 31) := [1,4,9,19,23,27,30]
private noncomputable def box1054 : List (Fin 31) := [4,8,10,14,17,23,27]
private noncomputable def box1055 : List (Fin 31) := [2,8,10,15,17,27,29]
private noncomputable def box1056 : List (Fin 31) := [2,8,10,12,20,27,29]
private noncomputable def box1057 : List (Fin 31) := [2,7,10,14,20,27,28]
private noncomputable def box1058 : List (Fin 31) := [1,8,12,14,21,27,29]
private noncomputable def box1059 : List (Fin 31) := [2,4,12,15,21,25,30]
private noncomputable def box1060 : List (Fin 31) := [2,7,8,12,21,27,30]
private noncomputable def box1061 : List (Fin 31) := [2,7,12,16,18,23,29]
private noncomputable def box1062 : List (Fin 31) := [2,6,10,15,20,25,29]
private noncomputable def box1063 : List (Fin 31) := [2,4,8,18,23,27,29]
private noncomputable def box1064 : List (Fin 31) := [1,7,14,16,21,23,30]
private noncomputable def box1065 : List (Fin 31) := [2,7,13,16,21,23,27]
private noncomputable def box1066 : List (Fin 31) := [4,7,10,14,17,21,29]
private noncomputable def leaf149 : SignCertificate.Tree 31 := .leaf [(31,box1051),(1085,box1050),(1519,box14),(341,box1052),(186,box1053),(403,box1054),(62,box1055),(31,box1056),(93,box1057),(93,box1058),(403,box1059),(93,box1060),(31,box1061),(248,box1062),(31,box1063),(31,box1064),(62,box1065),(62,box1066)] [] 1085
private theorem checked149 : leaf149.checkCount tally 6 593775 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 30 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box1067 : List (Fin 31) := [5,8,10,13,14,20,22]
private noncomputable def pos150 := box1067 :: pos148
private noncomputable def neg150 := box1067 :: seedNeg
private noncomputable def mask150 := fullMask 1 box1067 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box1067 ||| a) eq148
private noncomputable def box1068 : List (Fin 31) := [2,6,7,14,22,26,30]
private noncomputable def box1069 : List (Fin 31) := [2,3,12,17,21,27,29]
private noncomputable def box1070 : List (Fin 31) := [1,3,9,18,23,29,30]
private noncomputable def box1071 : List (Fin 31) := [1,4,9,18,24,26,30]
private noncomputable def box1072 : List (Fin 31) := [1,4,12,17,23,25,30]
private noncomputable def box1073 : List (Fin 31) := [3,7,14,17,18,21,27]
private noncomputable def box1074 : List (Fin 31) := [1,7,12,18,23,26,27]
private noncomputable def box1075 : List (Fin 31) := [2,4,9,17,22,26,29]
private noncomputable def box1076 : List (Fin 31) := [3,7,9,14,21,25,27]
private noncomputable def box1077 : List (Fin 31) := [2,7,14,15,18,22,29]
private noncomputable def box1078 : List (Fin 31) := [2,4,11,15,21,26,29]
private noncomputable def leaf151 : SignCertificate.Tree 31 := .leaf [(31,box1068),(93,box1069),(217,box1067),(217,box14),(31,box1070),(93,box1071),(62,box1072),(31,box1073),(31,box1074),(31,box1075),(62,box1076),(31,box1077),(31,box1078)] [] 217
private theorem checked151 : leaf151.checkCount tally 6 593775 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 30 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1079 : List (Fin 31) := [1,4,7,18,21,25,30]
private noncomputable def pos152 := box1079 :: pos150
private noncomputable def neg152 := box1079 :: seedNeg
private noncomputable def mask152 := fullMask 1 box1079 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1079 ||| a) eq150
private noncomputable def box1080 : List (Fin 31) := [1,8,12,15,21,23,29]
private noncomputable def box1081 : List (Fin 31) := [4,9,10,13,17,23,27]
private noncomputable def box1082 : List (Fin 31) := [3,9,13,14,20,21,26]
private noncomputable def box1083 : List (Fin 31) := [1,3,9,17,23,27,30]
private noncomputable def box1084 : List (Fin 31) := [2,5,10,13,20,26,29]
private noncomputable def box1085 : List (Fin 31) := [3,7,10,14,17,22,29]
private noncomputable def box1086 : List (Fin 31) := [5,7,12,14,17,22,26]
private noncomputable def box1087 : List (Fin 31) := [3,7,10,12,15,25,30]
private noncomputable def box1088 : List (Fin 31) := [2,9,13,15,18,22,27]
private noncomputable def box1089 : List (Fin 31) := [2,8,13,15,20,23,26]
private noncomputable def box1090 : List (Fin 31) := [2,8,12,14,20,23,27]
private noncomputable def box1091 : List (Fin 31) := [1,9,10,15,20,23,30]
private noncomputable def box1092 : List (Fin 31) := [5,9,12,15,17,20,25]
private noncomputable def box1093 : List (Fin 31) := [3,8,9,14,18,22,29]
private noncomputable def box1094 : List (Fin 31) := [3,8,9,12,17,23,30]
private noncomputable def box1095 : List (Fin 31) := [3,5,9,15,23,25,27]
private noncomputable def box1096 : List (Fin 31) := [3,9,10,14,21,23,26]
private noncomputable def box1097 : List (Fin 31) := [3,5,12,15,21,23,27]
private noncomputable def box1098 : List (Fin 31) := [3,4,9,12,20,26,30]
private noncomputable def box1099 : List (Fin 31) := [3,8,13,15,17,21,27]
private noncomputable def box1100 : List (Fin 31) := [1,4,11,15,22,26,30]
private noncomputable def leaf153 : SignCertificate.Tree 31 := .leaf [(155,box1080),(1085,box14),(155,box1081),(31,box1082),(62,box1083),(744,box1079),(465,box1084),(372,box1085),(279,box1086),(31,box1087),(248,box1088),(93,box1089),(279,box1090),(31,box1091),(93,box1092),(93,box1093),(31,box1094),(217,box1095),(31,box1096),(31,box1097),(93,box1098),(93,box1099),(93,box1100)] [] 1085
private theorem checked153 : leaf153.checkCount tally 6 593775 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 30 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1101 : List (Fin 31) := [1,9,15,18,19,22,25]
private noncomputable def box1102 : List (Fin 31) := [1,9,14,17,19,23,25]
private noncomputable def box1103 : List (Fin 31) := [1,9,14,15,21,22,26]
private noncomputable def box1104 : List (Fin 31) := [1,9,13,16,18,24,26]
private noncomputable def box1105 : List (Fin 31) := [2,4,7,12,17,29,30]
private noncomputable def box1106 : List (Fin 31) := [2,9,10,12,20,23,27]
private noncomputable def box1107 : List (Fin 31) := [3,5,8,15,21,24,27]
private noncomputable def box1108 : List (Fin 31) := [3,5,8,14,17,27,28]
private noncomputable def box1109 : List (Fin 31) := [3,5,8,11,21,26,28]
private noncomputable def box1110 : List (Fin 31) := [3,6,7,15,19,24,28]
private noncomputable def box1111 : List (Fin 31) := [0,7,10,16,21,27,30]
private noncomputable def box1112 : List (Fin 31) := [0,7,10,18,25,26,29]
private noncomputable def box1113 : List (Fin 31) := [0,7,11,13,21,29,30]
private noncomputable def box1114 : List (Fin 31) := [5,6,11,14,18,20,26]
private noncomputable def box1115 : List (Fin 31) := [4,6,12,14,16,18,29]
private noncomputable def box1116 : List (Fin 31) := [4,5,8,10,20,23,30]
private noncomputable def box1117 : List (Fin 31) := [3,4,8,13,21,23,30]
private noncomputable def box1118 : List (Fin 31) := [4,5,8,18,22,23,26]
private noncomputable def box1119 : List (Fin 31) := [4,6,12,16,20,22,23]
private noncomputable def box1120 : List (Fin 31) := [3,7,14,16,20,21,23]
private noncomputable def leaf154 : SignCertificate.Tree 31 := .leaf [(930,box1101),(651,box1102),(744,box1103),(496,box1104),(1612,box1105),(1271,box1106),(1085,box1107),(434,box1108),(465,box1109),(62,box1110),(31,box1111),(341,box1112),(589,box1113),(527,box1114),(279,box1115),(1860,box14),(62,box1116),(527,box1117),(248,box1118),(93,box1119),(186,box1120)] [] 2821
private theorem checked154 : leaf154.checkCount tally 6 593775 mask152 pos152 seedNeg := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 30 6 pos152 seedNeg := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf154 thresholdOK eq152 checked154
private theorem ok152 : SignCertificate.Excludes 30 6 pos150 seedNeg := SignCertificate.splitExcludes box1079 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 30 6 pos148 seedNeg := SignCertificate.splitExcludes box1067 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 30 6 pos146 seedNeg := SignCertificate.splitExcludes box1050 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 30 6 pos144 seedNeg := SignCertificate.splitExcludes box1038 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 30 6 pos142 seedNeg := SignCertificate.splitExcludes box1026 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 30 6 pos130 seedNeg := SignCertificate.splitExcludes box1010 (by decide) ok144 ok143
private theorem ok130 : SignCertificate.Excludes 30 6 pos128 seedNeg := SignCertificate.splitExcludes box921 (by decide) ok142 ok131
private theorem ok128 : SignCertificate.Excludes 30 6 pos114 seedNeg := SignCertificate.splitExcludes box914 (by decide) ok130 ok129
private theorem ok114 : SignCertificate.Excludes 30 6 pos112 seedNeg := SignCertificate.splitExcludes box810 (by decide) ok128 ok115
private theorem ok112 : SignCertificate.Excludes 30 6 pos110 seedNeg := SignCertificate.splitExcludes box797 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 30 6 pos108 seedNeg := SignCertificate.splitExcludes box790 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 30 6 pos76 seedNeg := SignCertificate.splitExcludes box776 (by decide) ok110 ok109
private theorem ok76 : SignCertificate.Excludes 30 6 pos0 seedNeg := SignCertificate.splitExcludes box526 (by decide) ok108 ok77
private theorem ok0 : SignCertificate.Excludes 30 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok76 ok1

theorem region2 : SignCertificate.Excludes 30 6 [[0,3,13,17,21,26,27],[0,4,8,16,20,25,29],[2,7,9,13,15,20,25],[1,3,5,10,14,23,30],[1,3,8,13,20,23,27],[0,8,13,14,18,23,27],[3,5,8,10,14,21,26],[1,4,8,12,17,21,29],[2,4,9,13,18,22,26],[0,5,12,14,17,25,28],[0,3,6,10,15,23,29],[0,4,7,15,18,23,26],[1,4,7,11,14,18,21],[0,6,8,12,16,20,27]] [[0,6,11,16,19,24,28]] := ok0

end MMSConjecture.N31K7
