import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N33K7.Part00001
import MMSConjecture.Certificates.N33K7.Part00002
import MMSConjecture.Certificates.N33K7.Part00003

namespace MMSConjecture.N33K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 33) := [1,4,8,12,15,19,23]
private noncomputable def box1 : List (Fin 33) := [0,8,13,15,21,24,28]
private noncomputable def box2 : List (Fin 33) := [0,3,6,11,18,25,31]
private noncomputable def box3 : List (Fin 33) := [0,5,11,14,18,23,28]
private noncomputable def seedPos : List (List (Fin 33)) := [box0,box1,box2,box3]
private noncomputable def seedNeg : List (List (Fin 33)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 33 1 1 zeroMask [0,5,11,14,18,23,28] [0,3,6,11,18,25,31] [0,8,13,15,21,24,28] [1,4,8,12,15,19,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 32 6 ≤ 906192 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 2136024 5
private noncomputable def box4 : List (Fin 33) := [0,3,11,19,23,27,30]
private noncomputable def pos0 := box4 :: seedPos
private noncomputable def neg0 := box4 :: seedNeg
private noncomputable def mask0 := fullMask 1 box4 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box4 ||| a) seedEq
private noncomputable def box5 : List (Fin 33) := [1,6,9,14,18,22,29]
private noncomputable def pos1 := box5 :: seedPos
private noncomputable def neg1 := box5 :: neg0
private noncomputable def mask1 := fullMask 1 box5 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box5 ||| a) seedEq
private noncomputable def box6 : List (Fin 33) := [6,7,13,16,17,26,32]
private noncomputable def box7 : List (Fin 33) := [4,10,13,17,24,26,28]
private noncomputable def box8 : List (Fin 33) := [4,5,15,17,21,25,32]
private noncomputable def box9 : List (Fin 33) := [5,8,12,13,20,25,32]
private noncomputable def box10 : List (Fin 33) := [4,8,12,13,20,26,32]
private noncomputable def box11 : List (Fin 33) := [5,12,13,16,21,27,28]
private noncomputable def box12 : List (Fin 33) := [3,5,12,16,21,28,32]
private noncomputable def box13 : List (Fin 33) := [5,8,15,17,22,26,28]
private noncomputable def leaf2 : SignCertificate.Tree 33 := .leaf [(231,box4),(33,box6),(462,box5),(66,box7),(66,box8),(33,box9),(66,box10),(33,box11),(33,box12),(66,box13)] [] 231
private theorem checked2 : leaf2.checkCount tally 6 906192 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 32 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box14 : List (Fin 33) := [5,7,10,14,16,18,25]
private noncomputable def pos3 := box14 :: pos1
private noncomputable def neg3 := box14 :: neg0
private noncomputable def mask3 := fullMask 1 box14 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box14 ||| a) eq1
private noncomputable def box15 : List (Fin 33) := [2,6,14,18,22,27,31]
private noncomputable def box16 : List (Fin 33) := [2,6,12,14,24,29,32]
private noncomputable def box17 : List (Fin 33) := [2,7,9,17,24,28,32]
private noncomputable def box18 : List (Fin 33) := [2,7,9,19,22,28,32]
private noncomputable def box19 : List (Fin 33) := [2,9,11,17,19,28,32]
private noncomputable def leaf4 : SignCertificate.Tree 33 := .leaf [(33,box15),(33,box16),(462,box4),(396,box14),(33,box17),(99,box18),(33,box19)] [] 231
private theorem checked4 : leaf4.checkCount tally 6 906192 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 32 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box20 : List (Fin 33) := [4,6,9,14,17,21,26]
private noncomputable def pos5 := box20 :: pos3
private noncomputable def neg5 := box20 :: neg0
private noncomputable def mask5 := fullMask 1 box20 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box20 ||| a) eq3
private noncomputable def box21 : List (Fin 33) := [2,11,12,16,20,25,32]
private noncomputable def box22 : List (Fin 33) := [2,8,14,17,18,28,32]
private noncomputable def box23 : List (Fin 33) := [1,11,15,18,23,25,32]
private noncomputable def box24 : List (Fin 33) := [2,8,10,16,23,28,31]
private noncomputable def box25 : List (Fin 33) := [2,8,13,18,22,25,31]
private noncomputable def box26 : List (Fin 33) := [2,8,12,16,22,25,32]
private noncomputable def box27 : List (Fin 33) := [1,8,13,15,25,29,32]
private noncomputable def leaf6 : SignCertificate.Tree 33 := .leaf [(759,box4),(792,box20),(165,box21),(33,box22),(33,box23),(132,box24),(33,box25),(99,box26),(132,box27)] [] 462
private theorem checked6 : leaf6.checkCount tally 6 906192 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 32 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box28 : List (Fin 33) := [1,5,9,12,16,24,31]
private noncomputable def pos7 := box28 :: pos5
private noncomputable def neg7 := box28 :: neg0
private noncomputable def mask7 := fullMask 1 box28 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box28 ||| a) eq5
private noncomputable def box29 : List (Fin 33) := [6,12,15,19,21,22,29]
private noncomputable def box30 : List (Fin 33) := [7,8,13,20,21,25,28]
private noncomputable def box31 : List (Fin 33) := [4,8,15,18,22,26,28]
private noncomputable def box32 : List (Fin 33) := [4,7,13,19,21,26,29]
private noncomputable def box33 : List (Fin 33) := [4,7,14,18,20,28,29]
private noncomputable def box34 : List (Fin 33) := [3,7,15,18,21,28,29]
private noncomputable def leaf8 : SignCertificate.Tree 33 := .leaf [(231,box4),(462,box28),(99,box29),(33,box30),(132,box31),(66,box32),(33,box33),(33,box34)] [] 231
private theorem checked8 : leaf8.checkCount tally 6 906192 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 32 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box35 : List (Fin 33) := [0,5,12,17,22,25,30]
private noncomputable def pos9 := box35 :: pos7
private noncomputable def neg9 := box35 :: neg0
private noncomputable def mask9 := fullMask 1 box35 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box35 ||| a) eq7
private noncomputable def box36 : List (Fin 33) := [1,2,7,11,19,27,31]
private noncomputable def pos10 := box36 :: pos7
private noncomputable def neg10 := box36 :: neg9
private noncomputable def mask10 := fullMask 1 box36 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box36 ||| a) eq7
private noncomputable def box37 : List (Fin 33) := [4,10,13,16,23,24,29]
private noncomputable def box38 : List (Fin 33) := [4,7,9,15,22,26,32]
private noncomputable def box39 : List (Fin 33) := [6,10,15,16,21,24,28]
private noncomputable def box40 : List (Fin 33) := [4,8,13,17,20,26,29]
private noncomputable def box41 : List (Fin 33) := [3,9,14,18,20,26,29]
private noncomputable def box42 : List (Fin 33) := [6,8,13,14,20,23,32]
private noncomputable def box43 : List (Fin 33) := [4,9,14,17,18,23,32]
private noncomputable def leaf11 : SignCertificate.Tree 33 := .leaf [(297,box36),(231,box35),(66,box37),(66,box38),(165,box39),(33,box40),(132,box41),(66,box42),(33,box43)] [] 231
private theorem checked11 : leaf11.checkCount tally 6 906192 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 32 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box44 : List (Fin 33) := [2,6,8,10,15,21,32]
private noncomputable def pos12 := box44 :: pos10
private noncomputable def neg12 := box44 :: neg9
private noncomputable def mask12 := fullMask 1 box44 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box44 ||| a) eq10
private noncomputable def box45 : List (Fin 33) := [6,10,14,17,18,25,29]
private noncomputable def box46 : List (Fin 33) := [5,7,13,16,20,28,29]
private noncomputable def box47 : List (Fin 33) := [4,9,14,16,22,24,29]
private noncomputable def box48 : List (Fin 33) := [4,10,13,16,22,26,28]
private noncomputable def box49 : List (Fin 33) := [4,9,14,17,22,25,28]
private noncomputable def box50 : List (Fin 33) := [4,11,15,17,20,25,28]
private noncomputable def box51 : List (Fin 33) := [7,9,14,16,20,25,28]
private noncomputable def box52 : List (Fin 33) := [7,9,13,18,20,24,28]
private noncomputable def box53 : List (Fin 33) := [4,9,12,17,20,26,29]
private noncomputable def box54 : List (Fin 33) := [4,10,14,17,20,24,29]
private noncomputable def leaf13 : SignCertificate.Tree 33 := .leaf [(693,box4),(693,box44),(99,box45),(198,box46),(693,box35),(198,box47),(33,box48),(165,box49),(99,box50),(165,box51),(33,box52),(132,box53),(66,box54)] [] 693
private theorem checked13 : leaf13.checkCount tally 6 906192 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 32 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box55 : List (Fin 33) := [4,8,12,14,16,20,22]
private noncomputable def pos14 := box55 :: pos12
private noncomputable def neg14 := box55 :: neg9
private noncomputable def mask14 := fullMask 1 box55 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box55 ||| a) eq12
private noncomputable def box56 : List (Fin 33) := [1,7,10,19,26,27,32]
private noncomputable def box57 : List (Fin 33) := [1,6,10,17,26,29,32]
private noncomputable def box58 : List (Fin 33) := [2,6,9,18,25,29,31]
private noncomputable def box59 : List (Fin 33) := [2,6,10,18,23,28,31]
private noncomputable def box60 : List (Fin 33) := [2,6,9,17,23,28,32]
private noncomputable def box61 : List (Fin 33) := [2,7,15,17,20,26,31]
private noncomputable def box62 : List (Fin 33) := [6,7,11,18,25,26,28]
private noncomputable def box63 : List (Fin 33) := [3,7,13,18,21,27,29]
private noncomputable def box64 : List (Fin 33) := [2,7,10,15,24,29,31]
private noncomputable def box65 : List (Fin 33) := [5,7,13,15,21,28,29]
private noncomputable def leaf15 : SignCertificate.Tree 33 := .leaf [(660,box55),(165,box56),(429,box4),(132,box57),(99,box58),(33,box59),(165,box60),(33,box61),(33,box62),(198,box35),(33,box63),(132,box64),(66,box65)] [] 462
private theorem checked15 : leaf15.checkCount tally 6 906192 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 32 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box66 : List (Fin 33) := [1,2,11,14,19,26,29]
private noncomputable def pos16 := box66 :: pos14
private noncomputable def neg16 := box66 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 33 1 1 seedMask [1,6,9,14,18,22,29] [5,7,10,14,16,18,25] [4,6,9,14,17,21,26] [1,5,9,12,16,24,31] [1,2,7,11,19,27,31] [2,6,8,10,15,21,32] [4,8,12,14,16,20,22] [1,2,11,14,19,26,29]
private theorem cached16 : fullMask 1 box66 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box66 ||| a) eq14).trans cached16
private noncomputable def box67 : List (Fin 33) := [6,8,10,16,20,23,32]
private noncomputable def box68 : List (Fin 33) := [5,8,10,14,18,27,32]
private noncomputable def box69 : List (Fin 33) := [4,8,9,17,22,25,31]
private noncomputable def box70 : List (Fin 33) := [6,7,12,16,18,24,32]
private noncomputable def box71 : List (Fin 33) := [6,9,13,16,22,24,28]
private noncomputable def box72 : List (Fin 33) := [7,9,10,16,21,23,31]
private noncomputable def box73 : List (Fin 33) := [3,9,10,18,23,24,31]
private noncomputable def box74 : List (Fin 33) := [4,7,10,15,20,27,31]
private noncomputable def box75 : List (Fin 33) := [4,6,9,16,23,27,31]
private noncomputable def box76 : List (Fin 33) := [4,8,10,15,21,24,32]
private noncomputable def box77 : List (Fin 33) := [5,8,15,18,21,24,28]
private noncomputable def box78 : List (Fin 33) := [5,9,13,18,21,24,28]
private noncomputable def box79 : List (Fin 33) := [4,6,8,17,23,28,31]
private noncomputable def box80 : List (Fin 33) := [3,7,9,16,20,27,32]
private noncomputable def box81 : List (Fin 33) := [7,10,13,17,21,23,28]
private noncomputable def box82 : List (Fin 33) := [4,9,13,16,18,23,32]
private noncomputable def leaf17 : SignCertificate.Tree 33 := .leaf [(495,box67),(132,box68),(4884,box66),(3696,box35),(99,box69),(231,box70),(660,box71),(330,box72),(33,box73),(726,box74),(264,box75),(1386,box76),(528,box77),(858,box78),(1056,box79),(1287,box80),(594,box81),(165,box82)] [] 3696
private theorem checked17 : leaf17.checkCount tally 6 906192 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 32 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box83 : List (Fin 33) := [3,5,7,11,18,21,29]
private noncomputable def pos18 := box83 :: pos16
private noncomputable def neg18 := box83 :: neg9
private noncomputable def mask18 := fullMask 1 box83 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box83 ||| a) eq16
private noncomputable def box84 : List (Fin 33) := [1,9,12,16,24,26,32]
private noncomputable def box85 : List (Fin 33) := [4,9,13,17,20,27,28]
private noncomputable def box86 : List (Fin 33) := [2,8,11,15,20,27,32]
private noncomputable def box87 : List (Fin 33) := [2,9,16,19,24,26,28]
private noncomputable def box88 : List (Fin 33) := [2,8,13,15,20,28,31]
private noncomputable def box89 : List (Fin 33) := [1,9,14,15,23,27,32]
private noncomputable def leaf19 : SignCertificate.Tree 33 := .leaf [(363,box83),(66,box4),(99,box84),(33,box85),(198,box35),(33,box86),(132,box87),(66,box88),(99,box89)] [] 231
private theorem checked19 : leaf19.checkCount tally 6 906192 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 32 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box90 : List (Fin 33) := [1,4,6,9,18,26,32]
private noncomputable def pos20 := box90 :: pos18
private noncomputable def neg20 := box90 :: neg9
private noncomputable def mask20 := fullMask 1 box90 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box90 ||| a) eq18
private noncomputable def box91 : List (Fin 33) := [7,8,13,15,22,24,29]
private noncomputable def box92 : List (Fin 33) := [6,8,12,15,21,25,29]
private noncomputable def box93 : List (Fin 33) := [3,9,15,16,21,25,29]
private noncomputable def box94 : List (Fin 33) := [3,9,14,15,21,28,29]
private noncomputable def box95 : List (Fin 33) := [3,11,15,20,21,24,28]
private noncomputable def box96 : List (Fin 33) := [2,8,13,20,21,24,31]
private noncomputable def box97 : List (Fin 33) := [2,11,14,16,21,24,31]
private noncomputable def box98 : List (Fin 33) := [6,11,14,16,21,23,28]
private noncomputable def box99 : List (Fin 33) := [8,10,14,16,19,24,28]
private noncomputable def box100 : List (Fin 33) := [7,13,14,15,20,24,28]
private noncomputable def box101 : List (Fin 33) := [5,8,13,15,20,23,31]
private noncomputable def box102 : List (Fin 33) := [7,10,12,16,20,23,29]
private noncomputable def box103 : List (Fin 33) := [2,7,10,15,24,28,31]
private noncomputable def box104 : List (Fin 33) := [2,8,11,17,20,27,31]
private noncomputable def box105 : List (Fin 33) := [2,8,11,16,20,28,31]
private noncomputable def box106 : List (Fin 33) := [5,10,13,16,20,25,28]
private noncomputable def box107 : List (Fin 33) := [5,11,13,17,20,24,28]
private noncomputable def box108 : List (Fin 33) := [2,8,14,19,21,27,29]
private noncomputable def box109 : List (Fin 33) := [2,7,13,15,22,27,31]
private noncomputable def box110 : List (Fin 33) := [7,10,13,17,19,24,28]
private noncomputable def box111 : List (Fin 33) := [3,8,13,16,20,24,31]
private noncomputable def leaf21 : SignCertificate.Tree 33 := .leaf [(924,box90),(495,box4),(132,box91),(66,box92),(660,box35),(99,box93),(198,box94),(33,box95),(33,box96),(165,box97),(99,box98),(132,box99),(99,box100),(132,box101),(198,box102),(33,box103),(66,box104),(33,box105),(99,box106),(33,box107),(231,box108),(132,box109),(165,box110),(99,box111)] [] 924
private theorem checked21 : leaf21.checkCount tally 6 906192 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 32 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box112 : List (Fin 33) := [1,4,8,18,20,23,28]
private noncomputable def pos22 := box112 :: pos20
private noncomputable def neg22 := box112 :: neg9
private noncomputable def mask22 := fullMask 1 box112 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box112 ||| a) eq20
private noncomputable def box113 : List (Fin 33) := [2,11,12,15,24,26,30]
private noncomputable def box114 : List (Fin 33) := [5,10,11,14,17,26,32]
private noncomputable def box115 : List (Fin 33) := [6,9,13,14,16,27,32]
private noncomputable def box116 : List (Fin 33) := [6,7,14,15,16,29,32]
private noncomputable def box117 : List (Fin 33) := [3,7,11,14,20,29,31]
private noncomputable def box118 : List (Fin 33) := [3,6,11,15,22,27,31]
private noncomputable def box119 : List (Fin 33) := [3,9,13,15,19,25,31]
private noncomputable def box120 : List (Fin 33) := [2,7,11,15,19,30,32]
private noncomputable def box121 : List (Fin 33) := [2,7,10,16,22,26,32]
private noncomputable def box122 : List (Fin 33) := [3,7,10,16,21,26,31]
private noncomputable def box123 : List (Fin 33) := [6,9,11,14,22,26,29]
private noncomputable def box124 : List (Fin 33) := [3,10,11,15,24,27,29]
private noncomputable def box125 : List (Fin 33) := [2,10,14,15,20,26,31]
private noncomputable def box126 : List (Fin 33) := [2,7,10,15,21,28,32]
private noncomputable def box127 : List (Fin 33) := [2,6,10,15,25,29,31]
private noncomputable def box128 : List (Fin 33) := [2,6,11,14,25,27,32]
private noncomputable def leaf23 : SignCertificate.Tree 33 := .leaf [(792,box113),(363,box4),(6765,box112),(363,box114),(4026,box35),(2541,box115),(462,box116),(264,box117),(165,box118),(1419,box119),(231,box120),(66,box121),(1320,box122),(132,box123),(858,box124),(165,box125),(264,box126),(33,box127),(462,box128)] [] 4389
private theorem checked23 : leaf23.checkCount tally 6 906192 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 32 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box129 : List (Fin 33) := [1,6,8,15,20,24,29]
private noncomputable def pos24 := box129 :: pos22
private noncomputable def neg24 := box129 :: neg9
private noncomputable def mask24 := fullMask 1 box129 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box129 ||| a) eq22
private noncomputable def box130 : List (Fin 33) := [2,11,14,18,22,27,28]
private noncomputable def box131 : List (Fin 33) := [4,7,11,14,18,27,32]
private noncomputable def box132 : List (Fin 33) := [4,9,14,17,18,23,31]
private noncomputable def box133 : List (Fin 33) := [4,10,12,14,18,26,31]
private noncomputable def box134 : List (Fin 33) := [4,8,11,14,18,26,32]
private noncomputable def box135 : List (Fin 33) := [3,9,13,14,18,26,32]
private noncomputable def box136 : List (Fin 33) := [5,10,12,18,19,26,28]
private noncomputable def box137 : List (Fin 33) := [4,10,13,14,16,28,32]
private noncomputable def box138 : List (Fin 33) := [4,10,13,17,20,25,28]
private noncomputable def box139 : List (Fin 33) := [2,4,13,17,22,28,32]
private noncomputable def box140 : List (Fin 33) := [5,10,14,17,21,23,28]
private noncomputable def box141 : List (Fin 33) := [4,9,13,16,21,22,31]
private noncomputable def box142 : List (Fin 33) := [3,5,12,14,22,27,32]
private noncomputable def box143 : List (Fin 33) := [3,10,12,17,21,22,32]
private noncomputable def box144 : List (Fin 33) := [3,10,13,16,23,26,28]
private noncomputable def box145 : List (Fin 33) := [4,9,12,15,19,23,32]
private noncomputable def box146 : List (Fin 33) := [4,7,11,13,19,27,32]
private noncomputable def leaf25 : SignCertificate.Tree 33 := .leaf [(396,box130),(2013,box4),(6567,box129),(363,box131),(363,box132),(693,box133),(231,box134),(528,box135),(891,box136),(396,box137),(66,box138),(726,box139),(2079,box35),(726,box140),(66,box141),(231,box142),(429,box143),(726,box144),(99,box145),(924,box146)] [] 3927
private theorem checked25 : leaf25.checkCount tally 6 906192 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 32 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box147 : List (Fin 33) := [1,4,12,14,17,21,31]
private noncomputable def pos26 := box147 :: pos24
private noncomputable def neg26 := box147 :: neg9
private noncomputable def mask26 := fullMask 1 box147 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box147 ||| a) eq24
private noncomputable def box148 : List (Fin 33) := [6,8,10,16,20,28,29]
private noncomputable def box149 : List (Fin 33) := [5,8,10,16,22,26,29]
private noncomputable def box150 : List (Fin 33) := [2,8,9,20,24,25,32]
private noncomputable def box151 : List (Fin 33) := [7,8,13,16,22,24,28]
private noncomputable def box152 : List (Fin 33) := [6,9,10,16,25,26,28]
private noncomputable def box153 : List (Fin 33) := [7,9,10,16,24,26,28]
private noncomputable def box154 : List (Fin 33) := [6,7,14,19,20,25,28]
private noncomputable def box155 : List (Fin 33) := [5,7,9,18,23,28,29]
private noncomputable def box156 : List (Fin 33) := [7,8,9,17,25,26,29]
private noncomputable def box157 : List (Fin 33) := [6,7,10,18,23,25,29]
private noncomputable def leaf27 : SignCertificate.Tree 33 := .leaf [(231,box4),(429,box147),(33,box148),(66,box149),(33,box150),(33,box151),(66,box152),(33,box153),(33,box154),(33,box155),(66,box156),(33,box157)] [] 231
private theorem checked27 : leaf27.checkCount tally 6 906192 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 32 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box158 : List (Fin 33) := [4,7,10,14,15,20,29]
private noncomputable def pos28 := box158 :: pos26
private noncomputable def neg28 := box158 :: neg9
private noncomputable def mask28 := fullMask 1 box158 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box158 ||| a) eq26
private noncomputable def box159 : List (Fin 33) := [2,6,13,17,21,25,32]
private noncomputable def box160 : List (Fin 33) := [2,8,14,20,25,26,28]
private noncomputable def box161 : List (Fin 33) := [6,9,13,18,21,24,27]
private noncomputable def box162 : List (Fin 33) := [2,6,8,16,26,28,32]
private noncomputable def box163 : List (Fin 33) := [2,8,9,16,24,26,32]
private noncomputable def box164 : List (Fin 33) := [2,8,12,17,18,27,32]
private noncomputable def leaf29 : SignCertificate.Tree 33 := .leaf [(231,box4),(264,box158),(231,box35),(33,box159),(33,box160),(132,box161),(33,box162),(99,box163),(33,box164)] [] 231
private theorem checked29 : leaf29.checkCount tally 6 906192 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 32 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box165 : List (Fin 33) := [1,3,7,15,17,24,32]
private noncomputable def pos30 := box165 :: pos28
private noncomputable def neg30 := box165 :: neg9
private noncomputable def mask30 := fullMask 1 box165 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box165 ||| a) eq28
private noncomputable def box166 : List (Fin 33) := [2,9,13,18,23,27,28]
private noncomputable def box167 : List (Fin 33) := [6,9,13,16,19,25,28]
private noncomputable def box168 : List (Fin 33) := [6,10,13,16,21,22,29]
private noncomputable def box169 : List (Fin 33) := [6,10,12,18,20,23,28]
private noncomputable def box170 : List (Fin 33) := [2,8,12,16,20,26,31]
private noncomputable def box171 : List (Fin 33) := [2,8,11,20,22,28,29]
private noncomputable def box172 : List (Fin 33) := [2,8,10,18,21,26,31]
private noncomputable def box173 : List (Fin 33) := [5,6,12,18,21,26,29]
private noncomputable def box174 : List (Fin 33) := [4,6,10,16,22,25,31]
private noncomputable def box175 : List (Fin 33) := [5,8,11,14,22,27,29]
private noncomputable def box176 : List (Fin 33) := [4,6,11,14,22,26,31]
private noncomputable def box177 : List (Fin 33) := [4,8,13,16,20,25,29]
private noncomputable def box178 : List (Fin 33) := [5,9,13,14,20,26,29]
private noncomputable def box179 : List (Fin 33) := [4,9,12,20,21,23,29]
private noncomputable def box180 : List (Fin 33) := [2,10,14,19,21,27,28]
private noncomputable def box181 : List (Fin 33) := [4,9,13,16,20,26,28]
private noncomputable def box182 : List (Fin 33) := [6,9,12,14,21,25,29]
private noncomputable def box183 : List (Fin 33) := [2,7,10,16,21,28,31]
private noncomputable def box184 : List (Fin 33) := [6,9,14,18,21,23,27]
private noncomputable def leaf31 : SignCertificate.Tree 33 := .leaf [(231,box166),(1023,box167),(2244,box4),(3696,box165),(363,box168),(792,box169),(792,box170),(165,box171),(891,box172),(33,box173),(231,box174),(1650,box35),(693,box175),(594,box176),(231,box177),(1320,box178),(330,box179),(429,box180),(66,box181),(561,box182),(990,box183),(99,box184)] [] 3696
private theorem checked31 : leaf31.checkCount tally 6 906192 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 32 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box185 : List (Fin 33) := [1,7,11,16,19,23,27]
private noncomputable def pos32 := box185 :: pos30
private noncomputable def neg32 := box185 :: neg9
private noncomputable def mask32 : Nat := unionDigits% 33 1 1 mask16 [3,5,7,11,18,21,29] [1,4,6,9,18,26,32] [1,4,8,18,20,23,28] [1,6,8,15,20,24,29] [1,4,12,14,17,21,31] [4,7,10,14,15,20,29] [1,3,7,15,17,24,32] [1,7,11,16,19,23,27]
private theorem cached32 : fullMask 1 box185 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box185 ||| a) eq30).trans cached32
private noncomputable def box186 : List (Fin 33) := [4,5,9,14,25,29,31]
private noncomputable def box187 : List (Fin 33) := [3,5,11,15,21,29,31]
private noncomputable def box188 : List (Fin 33) := [3,6,9,15,22,29,31]
private noncomputable def box189 : List (Fin 33) := [3,8,13,14,18,26,32]
private noncomputable def box190 : List (Fin 33) := [3,9,13,15,20,25,30]
private noncomputable def box191 : List (Fin 33) := [4,6,12,14,21,26,31]
private noncomputable def box192 : List (Fin 33) := [4,9,10,15,25,26,29]
private noncomputable def box193 : List (Fin 33) := [3,6,10,17,21,26,31]
private noncomputable def box194 : List (Fin 33) := [4,6,10,15,18,29,32]
private noncomputable def box195 : List (Fin 33) := [4,8,10,15,21,25,31]
private noncomputable def box196 : List (Fin 33) := [4,6,10,14,19,28,32]
private noncomputable def box197 : List (Fin 33) := [2,9,10,14,21,27,32]
private noncomputable def box198 : List (Fin 33) := [2,8,9,15,21,28,32]
private noncomputable def box199 : List (Fin 33) := [3,4,10,15,24,28,32]
private noncomputable def box200 : List (Fin 33) := [2,5,9,14,26,29,32]
private noncomputable def leaf33 : SignCertificate.Tree 33 := .leaf [(330,box4),(4125,box185),(231,box186),(2211,box35),(66,box187),(561,box188),(462,box189),(132,box190),(660,box191),(231,box192),(594,box193),(231,box194),(297,box195),(495,box196),(297,box197),(627,box198),(396,box199),(33,box200)] [] 2541
private theorem checked33 : leaf33.checkCount tally 6 906192 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 32 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box201 : List (Fin 33) := [3,4,7,10,15,24,31]
private noncomputable def pos34 := box201 :: pos32
private noncomputable def neg34 := box201 :: neg9
private noncomputable def mask34 := fullMask 1 box201 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box201 ||| a) eq32
private noncomputable def box202 : List (Fin 33) := [2,8,13,20,21,26,29]
private noncomputable def box203 : List (Fin 33) := [2,7,14,19,21,27,29]
private noncomputable def box204 : List (Fin 33) := [2,10,15,19,21,26,28]
private noncomputable def box205 : List (Fin 33) := [7,9,13,18,19,23,28]
private noncomputable def box206 : List (Fin 33) := [5,9,14,15,19,27,28]
private noncomputable def box207 : List (Fin 33) := [2,8,14,18,23,27,28]
private noncomputable def box208 : List (Fin 33) := [2,10,13,18,20,27,29]
private noncomputable def box209 : List (Fin 33) := [1,9,14,19,20,27,31]
private noncomputable def box210 : List (Fin 33) := [1,9,15,20,23,27,29]
private noncomputable def box211 : List (Fin 33) := [6,11,13,18,20,22,28]
private noncomputable def box212 : List (Fin 33) := [1,9,13,17,21,26,32]
private noncomputable def box213 : List (Fin 33) := [1,9,14,16,21,26,32]
private noncomputable def leaf35 : SignCertificate.Tree 33 := .leaf [(66,box4),(858,box201),(66,box202),(264,box203),(99,box204),(792,box35),(132,box205),(33,box206),(66,box207),(198,box208),(99,box209),(165,box210),(165,box211),(33,box212),(231,box213)] [] 693
private theorem checked35 : leaf35.checkCount tally 6 906192 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 32 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box214 : List (Fin 33) := [1,3,7,11,21,27,31]
private noncomputable def pos36 := box214 :: pos34
private noncomputable def neg36 := box214 :: neg9
private noncomputable def mask36 := fullMask 1 box214 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box214 ||| a) eq34
private noncomputable def box215 : List (Fin 33) := [2,9,12,16,23,24,31]
private noncomputable def box216 : List (Fin 33) := [4,7,8,15,22,26,32]
private noncomputable def box217 : List (Fin 33) := [2,6,8,15,23,29,32]
private noncomputable def box218 : List (Fin 33) := [4,6,16,18,22,24,29]
private noncomputable def box219 : List (Fin 33) := [2,10,14,18,20,26,29]
private noncomputable def box220 : List (Fin 33) := [5,9,10,18,20,25,29]
private noncomputable def box221 : List (Fin 33) := [4,6,13,16,19,24,32]
private noncomputable def box222 : List (Fin 33) := [2,6,10,17,23,25,32]
private noncomputable def box223 : List (Fin 33) := [7,8,13,15,18,26,29]
private noncomputable def box224 : List (Fin 33) := [4,10,14,18,19,23,29]
private noncomputable def box225 : List (Fin 33) := [6,8,13,15,20,26,28]
private noncomputable def box226 : List (Fin 33) := [4,10,15,16,20,24,28]
private noncomputable def box227 : List (Fin 33) := [6,9,13,15,19,26,28]
private noncomputable def box228 : List (Fin 33) := [2,6,9,18,20,28,32]
private noncomputable def box229 : List (Fin 33) := [2,9,14,16,19,24,32]
private noncomputable def leaf37 : SignCertificate.Tree 33 := .leaf [(396,box215),(33,box216),(132,box217),(165,box218),(2475,box214),(99,box219),(495,box220),(66,box221),(66,box222),(2079,box35),(297,box223),(891,box224),(891,box225),(528,box226),(198,box227),(66,box228),(924,box229)] [] 2079
private theorem checked37 : leaf37.checkCount tally 6 906192 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 32 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box230 : List (Fin 33) := [3,6,9,14,19,23,28]
private noncomputable def pos38 := box230 :: pos36
private noncomputable def neg38 := box230 :: neg9
private noncomputable def mask38 := fullMask 1 box230 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box230 ||| a) eq36
private noncomputable def box231 : List (Fin 33) := [2,7,11,15,21,26,32]
private noncomputable def box232 : List (Fin 33) := [2,8,9,17,21,26,32]
private noncomputable def box233 : List (Fin 33) := [1,10,14,16,21,27,31]
private noncomputable def box234 : List (Fin 33) := [2,8,13,17,21,27,29]
private noncomputable def box235 : List (Fin 33) := [4,8,13,16,18,25,30]
private noncomputable def box236 : List (Fin 33) := [4,8,11,16,18,25,31]
private noncomputable def box237 : List (Fin 33) := [1,8,13,16,20,28,32]
private noncomputable def box238 : List (Fin 33) := [2,9,10,15,18,29,32]
private noncomputable def box239 : List (Fin 33) := [1,11,12,16,20,27,32]
private noncomputable def box240 : List (Fin 33) := [1,8,12,16,24,27,31]
private noncomputable def leaf39 : SignCertificate.Tree 33 := .leaf [(66,box4),(330,box230),(99,box231),(33,box232),(264,box35),(33,box233),(66,box234),(33,box235),(33,box236),(33,box237),(33,box238),(33,box239),(33,box240)] [] 231
private theorem checked39 : leaf39.checkCount tally 6 906192 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 32 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box241 : List (Fin 33) := [6,9,12,14,15,20,24]
private noncomputable def pos40 := box241 :: pos38
private noncomputable def neg40 := box241 :: neg9
private noncomputable def mask40 := fullMask 1 box241 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box241 ||| a) eq38
private noncomputable def box242 : List (Fin 33) := [1,5,13,17,21,28,32]
private noncomputable def box243 : List (Fin 33) := [2,7,10,18,21,26,31]
private noncomputable def box244 : List (Fin 33) := [3,4,8,17,24,28,32]
private noncomputable def box245 : List (Fin 33) := [2,4,8,18,23,29,32]
private noncomputable def box246 : List (Fin 33) := [4,6,10,21,22,26,29]
private noncomputable def box247 : List (Fin 33) := [4,7,10,16,22,27,29]
private noncomputable def box248 : List (Fin 33) := [4,8,11,17,21,27,28]
private noncomputable def box249 : List (Fin 33) := [5,7,10,17,21,26,29]
private noncomputable def box250 : List (Fin 33) := [2,6,8,16,22,28,32]
private noncomputable def box251 : List (Fin 33) := [2,8,10,17,25,28,29]
private noncomputable def box252 : List (Fin 33) := [2,8,14,16,21,28,29]
private noncomputable def box253 : List (Fin 33) := [1,7,10,16,26,28,31]
private noncomputable def box254 : List (Fin 33) := [1,8,10,19,20,28,32]
private noncomputable def box255 : List (Fin 33) := [4,7,8,16,21,28,31]
private noncomputable def leaf41 : SignCertificate.Tree 33 := .leaf [(165,box242),(660,box4),(825,box241),(165,box243),(66,box244),(363,box245),(462,box35),(33,box246),(132,box247),(33,box248),(66,box249),(66,box250),(66,box251),(33,box252),(66,box253),(33,box254),(33,box255)] [] 693
private theorem checked41 : leaf41.checkCount tally 6 906192 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 32 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box256 : List (Fin 33) := [2,8,9,13,18,26,28]
private noncomputable def pos42 := box256 :: pos40
private noncomputable def neg42 := box256 :: neg9
private noncomputable def mask42 := fullMask 1 box256 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box256 ||| a) eq40
private noncomputable def box257 : List (Fin 33) := [4,6,13,15,21,23,32]
private noncomputable def box258 : List (Fin 33) := [4,6,10,16,21,24,32]
private noncomputable def box259 : List (Fin 33) := [3,6,13,16,21,24,31]
private noncomputable def box260 : List (Fin 33) := [1,7,15,19,23,27,29]
private noncomputable def box261 : List (Fin 33) := [1,7,12,15,20,29,32]
private noncomputable def box262 : List (Fin 33) := [6,13,14,16,19,21,29]
private noncomputable def box263 : List (Fin 33) := [4,7,11,14,20,25,31]
private noncomputable def box264 : List (Fin 33) := [7,11,14,15,20,22,28]
private noncomputable def box265 : List (Fin 33) := [4,7,14,17,20,24,29]
private noncomputable def box266 : List (Fin 33) := [5,7,10,16,20,24,31]
private noncomputable def leaf43 : SignCertificate.Tree 33 := .leaf [(165,box4),(198,box35),(264,box256),(33,box257),(132,box258),(33,box259),(33,box260),(66,box261),(33,box262),(33,box263),(33,box264),(33,box265),(33,box266)] [] 231
private theorem checked43 : leaf43.checkCount tally 6 906192 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 32 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box267 : List (Fin 33) := [3,6,9,13,15,21,32]
private noncomputable def pos44 := box267 :: pos42
private noncomputable def neg44 := box267 :: neg9
private noncomputable def mask44 := fullMask 1 box267 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box267 ||| a) eq42
private noncomputable def box268 : List (Fin 33) := [2,7,10,21,24,26,29]
private noncomputable def box269 : List (Fin 33) := [1,7,10,16,24,26,32]
private noncomputable def box270 : List (Fin 33) := [1,7,15,20,23,26,29]
private noncomputable def box271 : List (Fin 33) := [1,10,16,18,20,24,31]
private noncomputable def box272 : List (Fin 33) := [2,8,10,14,24,26,31]
private noncomputable def box273 : List (Fin 33) := [2,10,14,16,22,26,28]
private noncomputable def box274 : List (Fin 33) := [4,10,12,18,19,23,29]
private noncomputable def box275 : List (Fin 33) := [7,8,12,18,19,24,28]
private noncomputable def box276 : List (Fin 33) := [4,8,11,16,20,26,29]
private noncomputable def box277 : List (Fin 33) := [2,7,16,17,24,26,28]
private noncomputable def box278 : List (Fin 33) := [2,7,14,18,20,27,29]
private noncomputable def box279 : List (Fin 33) := [2,8,11,16,23,28,29]
private noncomputable def box280 : List (Fin 33) := [4,9,14,16,20,24,28]
private noncomputable def box281 : List (Fin 33) := [4,8,14,16,20,25,28]
private noncomputable def box282 : List (Fin 33) := [1,5,10,18,24,28,31]
private noncomputable def box283 : List (Fin 33) := [1,6,14,19,24,28,29]
private noncomputable def box284 : List (Fin 33) := [1,10,13,19,22,26,29]
private noncomputable def box285 : List (Fin 33) := [1,8,10,17,23,27,31]
private noncomputable def box286 : List (Fin 33) := [1,7,10,18,23,27,31]
private noncomputable def box287 : List (Fin 33) := [1,8,14,18,23,24,31]
private noncomputable def box288 : List (Fin 33) := [2,7,11,19,23,26,29]
private noncomputable def box289 : List (Fin 33) := [7,10,13,16,20,24,26]
private noncomputable def leaf45 : SignCertificate.Tree 33 := .leaf [(99,box268),(3069,box4),(6138,box267),(99,box269),(132,box270),(5016,box35),(792,box271),(1056,box272),(495,box273),(33,box274),(1188,box275),(1485,box276),(924,box277),(1980,box278),(561,box279),(528,box280),(1221,box281),(1221,box282),(99,box283),(726,box284),(297,box285),(891,box286),(132,box287),(1122,box288),(99,box289)] [] 6237
private theorem checked45 : leaf45.checkCount tally 6 906192 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 32 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box290 : List (Fin 33) := [1,2,6,16,23,28,31]
private noncomputable def pos46 := box290 :: pos44
private noncomputable def neg46 := box290 :: neg9
private noncomputable def mask46 := fullMask 1 box290 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box290 ||| a) eq44
private noncomputable def box291 : List (Fin 33) := [7,9,12,14,19,24,29]
private noncomputable def box292 : List (Fin 33) := [4,8,9,14,19,26,32]
private noncomputable def box293 : List (Fin 33) := [4,9,15,18,20,25,26]
private noncomputable def box294 : List (Fin 33) := [4,9,12,15,20,21,32]
private noncomputable def box295 : List (Fin 33) := [3,7,10,14,20,26,32]
private noncomputable def box296 : List (Fin 33) := [8,10,13,18,20,21,27]
private noncomputable def box297 : List (Fin 33) := [4,7,11,17,19,27,29]
private noncomputable def box298 : List (Fin 33) := [4,8,14,17,21,24,27]
private noncomputable def box299 : List (Fin 33) := [3,7,11,18,21,25,29]
private noncomputable def box300 : List (Fin 33) := [3,8,11,17,21,25,29]
private noncomputable def box301 : List (Fin 33) := [4,10,11,15,21,24,29]
private noncomputable def box302 : List (Fin 33) := [4,8,12,13,19,24,32]
private noncomputable def box303 : List (Fin 33) := [4,9,13,18,22,24,26]
private noncomputable def box304 : List (Fin 33) := [3,8,11,15,22,26,29]
private noncomputable def box305 : List (Fin 33) := [7,11,14,17,18,22,27]
private noncomputable def box306 : List (Fin 33) := [3,10,14,17,20,22,29]
private noncomputable def box307 : List (Fin 33) := [6,11,13,15,18,22,29]
private noncomputable def box308 : List (Fin 33) := [4,9,12,14,21,25,29]
private noncomputable def box309 : List (Fin 33) := [5,9,13,15,18,24,29]
private noncomputable def box310 : List (Fin 33) := [7,10,13,15,19,24,27]
private noncomputable def leaf47 : SignCertificate.Tree 33 := .leaf [(693,box291),(9141,box4),(33495,box290),(24354,box35),(13563,box292),(1452,box293),(5874,box294),(13332,box295),(11880,box296),(2805,box297),(2574,box298),(5313,box299),(2277,box300),(3729,box301),(726,box302),(924,box303),(2475,box304),(528,box305),(957,box306),(4257,box307),(1848,box308),(9141,box309),(6567,box310)] [] 33495
private theorem checked47 : leaf47.checkCount tally 6 906192 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 32 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box311 : List (Fin 33) := [2,3,8,13,23,27,31]
private noncomputable def pos48 := box311 :: pos46
private noncomputable def neg48 := box311 :: neg9
private noncomputable def mask48 : Nat := unionDigits% 33 1 1 mask32 [3,4,7,10,15,24,31] [1,3,7,11,21,27,31] [3,6,9,14,19,23,28] [6,9,12,14,15,20,24] [2,8,9,13,18,26,28] [3,6,9,13,15,21,32] [1,2,6,16,23,28,31] [2,3,8,13,23,27,31]
private theorem cached48 : fullMask 1 box311 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box311 ||| a) eq46).trans cached48
private noncomputable def box312 : List (Fin 33) := [7,9,13,15,19,23,27]
private noncomputable def box313 : List (Fin 33) := [4,6,10,18,20,27,29]
private noncomputable def box314 : List (Fin 33) := [1,6,11,19,21,25,32]
private noncomputable def box315 : List (Fin 33) := [1,6,11,17,21,26,32]
private noncomputable def box316 : List (Fin 33) := [1,6,10,19,21,28,31]
private noncomputable def box317 : List (Fin 33) := [1,6,10,16,20,29,32]
private noncomputable def box318 : List (Fin 33) := [4,8,9,15,19,24,32]
private noncomputable def box319 : List (Fin 33) := [4,10,14,16,20,24,26]
private noncomputable def box320 : List (Fin 33) := [4,10,15,19,20,22,26]
private noncomputable def box321 : List (Fin 33) := [2,7,14,18,21,24,29]
private noncomputable def box322 : List (Fin 33) := [4,7,11,15,21,25,29]
private noncomputable def box323 : List (Fin 33) := [1,4,11,18,21,28,32]
private noncomputable def box324 : List (Fin 33) := [4,7,14,16,19,26,28]
private noncomputable def box325 : List (Fin 33) := [7,9,11,15,19,24,28]
private noncomputable def box326 : List (Fin 33) := [4,7,13,17,20,24,28]
private noncomputable def box327 : List (Fin 33) := [6,13,14,18,19,21,26]
private noncomputable def box328 : List (Fin 33) := [3,9,12,15,19,26,29]
private noncomputable def box329 : List (Fin 33) := [4,7,10,18,21,26,28]
private noncomputable def box330 : List (Fin 33) := [1,9,14,18,21,26,29]
private noncomputable def box331 : List (Fin 33) := [5,8,14,18,19,21,29]
private noncomputable def box332 : List (Fin 33) := [6,11,14,15,18,21,29]
private noncomputable def box333 : List (Fin 33) := [2,6,9,15,20,28,32]
private noncomputable def box334 : List (Fin 33) := [6,9,15,16,19,21,28]
private noncomputable def box335 : List (Fin 33) := [1,6,15,18,20,26,31]
private noncomputable def box336 : List (Fin 33) := [4,7,10,15,19,25,31]
private noncomputable def box337 : List (Fin 33) := [4,7,11,14,18,24,32]
private noncomputable def leaf49 : SignCertificate.Tree 33 := .leaf [(4224,box312),(92367,box311),(96888,box35),(297,box313),(4521,box4),(7029,box314),(858,box315),(198,box316),(49467,box317),(858,box318),(29502,box319),(4818,box320),(1980,box321),(4785,box322),(11946,box323),(4224,box324),(41217,box325),(3663,box326),(1155,box327),(4521,box328),(14883,box329),(25311,box330),(8184,box331),(6864,box332),(7062,box333),(18216,box334),(6600,box335),(2244,box336),(24189,box337)] [] 101409
private theorem checked49 : leaf49.checkCount tally 6 906192 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 32 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box338 : List (Fin 33) := [2,10,13,15,18,20,31]
private noncomputable def pos50 := box338 :: pos48
private noncomputable def neg50 := box338 :: neg9
private noncomputable def mask50 := fullMask 1 box338 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box338 ||| a) eq48
private noncomputable def box339 : List (Fin 33) := [2,5,13,17,23,25,29]
private noncomputable def box340 : List (Fin 33) := [4,6,10,18,21,26,28]
private noncomputable def box341 : List (Fin 33) := [4,7,9,18,23,25,28]
private noncomputable def box342 : List (Fin 33) := [1,8,10,14,21,27,32]
private noncomputable def box343 : List (Fin 33) := [1,7,9,14,21,29,32]
private noncomputable def box344 : List (Fin 33) := [3,8,11,15,18,24,31]
private noncomputable def box345 : List (Fin 33) := [2,8,12,16,20,26,29]
private noncomputable def box346 : List (Fin 33) := [4,7,12,16,19,24,29]
private noncomputable def box347 : List (Fin 33) := [2,7,13,17,21,26,28]
private noncomputable def box348 : List (Fin 33) := [3,7,9,13,20,26,32]
private noncomputable def box349 : List (Fin 33) := [3,7,9,15,20,26,31]
private noncomputable def box350 : List (Fin 33) := [5,8,11,15,19,23,29]
private noncomputable def box351 : List (Fin 33) := [4,8,14,16,19,24,27]
private noncomputable def box352 : List (Fin 33) := [1,5,8,17,23,28,32]
private noncomputable def box353 : List (Fin 33) := [1,6,9,15,22,28,32]
private noncomputable def box354 : List (Fin 33) := [6,8,10,16,20,24,28]
private noncomputable def box355 : List (Fin 33) := [2,6,10,16,21,24,32]
private noncomputable def box356 : List (Fin 33) := [3,6,13,16,21,24,29]
private noncomputable def box357 : List (Fin 33) := [4,8,11,15,22,24,28]
private noncomputable def box358 : List (Fin 33) := [5,9,11,15,19,24,28]
private noncomputable def box359 : List (Fin 33) := [4,6,11,14,18,26,31]
private noncomputable def box360 : List (Fin 33) := [1,7,11,14,24,27,31]
private noncomputable def box361 : List (Fin 33) := [3,7,10,15,22,26,29]
private noncomputable def leaf51 : SignCertificate.Tree 33 := .leaf [(132,box339),(198,box340),(198,box341),(825,box35),(594,box4),(132,box342),(363,box343),(33,box344),(495,box338),(264,box345),(66,box346),(132,box347),(198,box348),(66,box349),(66,box350),(363,box351),(66,box352),(264,box353),(132,box354),(132,box355),(198,box356),(99,box357),(66,box358),(231,box359),(66,box360),(66,box361)] [] 1155
private theorem checked51 : leaf51.checkCount tally 6 906192 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 32 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box362 : List (Fin 33) := [1,14,15,17,19,25,27]
private noncomputable def box363 : List (Fin 33) := [1,13,15,17,18,26,28]
private noncomputable def box364 : List (Fin 33) := [1,12,16,18,20,24,26]
private noncomputable def box365 : List (Fin 33) := [2,3,12,17,22,25,31]
private noncomputable def box366 : List (Fin 33) := [6,9,11,14,20,21,28]
private noncomputable def box367 : List (Fin 33) := [8,9,11,16,18,20,28]
private noncomputable def box368 : List (Fin 33) := [5,7,8,9,19,28,32]
private noncomputable def box369 : List (Fin 33) := [0,6,9,15,24,29,31]
private noncomputable def box370 : List (Fin 33) := [0,6,10,14,19,30,32]
private noncomputable def box371 : List (Fin 33) := [0,6,10,16,21,29,31]
private noncomputable def box372 : List (Fin 33) := [0,6,10,18,22,28,30]
private noncomputable def box373 : List (Fin 33) := [0,6,8,15,22,29,32]
private noncomputable def box374 : List (Fin 33) := [4,5,11,15,21,23,30]
private noncomputable def box375 : List (Fin 33) := [2,5,11,13,24,28,29]
private noncomputable def box376 : List (Fin 33) := [3,5,10,13,22,28,29]
private noncomputable def box377 : List (Fin 33) := [4,5,11,13,21,26,29]
private noncomputable def box378 : List (Fin 33) := [4,5,10,15,23,24,29]
private noncomputable def box379 : List (Fin 33) := [1,7,13,19,22,25,27]
private noncomputable def box380 : List (Fin 33) := [1,7,9,16,18,27,32]
private noncomputable def box381 : List (Fin 33) := [2,7,9,16,21,25,30]
private noncomputable def box382 : List (Fin 33) := [2,7,13,16,19,27,28]
private noncomputable def box383 : List (Fin 33) := [4,8,12,17,18,24,26]
private noncomputable def box384 : List (Fin 33) := [4,7,14,17,18,24,26]
private noncomputable def box385 : List (Fin 33) := [3,8,14,16,18,24,27]
private noncomputable def leaf52 : SignCertificate.Tree 33 := .leaf [(132,box362),(132,box363),(99,box364),(792,box365),(264,box366),(132,box367),(66,box368),(132,box369),(495,box370),(132,box371),(198,box372),(198,box373),(396,box374),(165,box375),(165,box376),(198,box377),(165,box378),(396,box379),(396,box380),(165,box381),(33,box382),(330,box383),(66,box384),(198,box385)] [] 1155
private theorem checked52 : leaf52.checkCount tally 6 906192 mask50 pos50 neg9 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 32 6 pos50 neg9 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf52 thresholdOK eq50 checked52
private theorem ok50 : SignCertificate.Excludes 32 6 pos48 neg9 := SignCertificate.splitExcludes box338 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 32 6 pos46 neg9 := SignCertificate.splitExcludes box311 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 32 6 pos44 neg9 := SignCertificate.splitExcludes box290 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 32 6 pos42 neg9 := SignCertificate.splitExcludes box267 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 32 6 pos40 neg9 := SignCertificate.splitExcludes box256 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 32 6 pos38 neg9 := SignCertificate.splitExcludes box241 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 32 6 pos36 neg9 := SignCertificate.splitExcludes box230 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 32 6 pos34 neg9 := SignCertificate.splitExcludes box214 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 32 6 pos32 neg9 := SignCertificate.splitExcludes box201 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 32 6 pos30 neg9 := SignCertificate.splitExcludes box185 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 32 6 pos28 neg9 := SignCertificate.splitExcludes box165 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 32 6 pos26 neg9 := SignCertificate.splitExcludes box158 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 32 6 pos24 neg9 := SignCertificate.splitExcludes box147 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 32 6 pos22 neg9 := SignCertificate.splitExcludes box129 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 32 6 pos20 neg9 := SignCertificate.splitExcludes box112 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 32 6 pos18 neg9 := SignCertificate.splitExcludes box90 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 32 6 pos16 neg9 := SignCertificate.splitExcludes box83 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 32 6 pos14 neg9 := SignCertificate.splitExcludes box66 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 32 6 pos12 neg9 := SignCertificate.splitExcludes box55 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 32 6 pos10 neg9 := SignCertificate.splitExcludes box44 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 32 6 pos7 neg9 := SignCertificate.splitExcludes box36 (by decide) ok12 ok11
private noncomputable def box386 : List (Fin 33) := [4,5,7,10,14,22,29]
private noncomputable def pos53 := box386 :: pos9
private noncomputable def neg53 := box386 :: neg0
private noncomputable def mask53 := fullMask 1 box386 ||| mask9
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box386 ||| a) eq9
private noncomputable def box387 : List (Fin 33) := [9,14,15,19,20,24,26]
private noncomputable def box388 : List (Fin 33) := [1,8,15,17,20,28,32]
private noncomputable def box389 : List (Fin 33) := [1,9,15,17,21,30,31]
private noncomputable def box390 : List (Fin 33) := [1,9,16,17,21,26,32]
private noncomputable def box391 : List (Fin 33) := [2,8,15,18,20,25,31]
private noncomputable def box392 : List (Fin 33) := [2,11,13,15,23,25,31]
private noncomputable def box393 : List (Fin 33) := [2,12,18,19,24,25,28]
private noncomputable def box394 : List (Fin 33) := [2,9,12,16,21,26,31]
private noncomputable def box395 : List (Fin 33) := [5,11,12,16,21,25,28]
private noncomputable def box396 : List (Fin 33) := [2,9,13,15,20,25,32]
private noncomputable def box397 : List (Fin 33) := [9,12,13,17,18,25,28]
private noncomputable def leaf54 : SignCertificate.Tree 33 := .leaf [(66,box387),(6831,box4),(10197,box386),(1815,box388),(33,box389),(4719,box390),(924,box391),(165,box392),(3531,box393),(1914,box394),(33,box395),(165,box396),(1188,box397)] [] 6699
private theorem checked54 : leaf54.checkCount tally 6 906192 mask9 pos9 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 32 6 pos9 neg53 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf54 thresholdOK eq9 checked54
private noncomputable def box398 : List (Fin 33) := [1,2,7,12,17,26,32]
private noncomputable def pos55 := box398 :: pos53
private noncomputable def neg55 := box398 :: neg0
private noncomputable def mask55 := fullMask 1 box398 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box398 ||| a) eq53
private noncomputable def box399 : List (Fin 33) := [5,10,12,15,20,25,29]
private noncomputable def box400 : List (Fin 33) := [6,9,13,15,19,25,29]
private noncomputable def box401 : List (Fin 33) := [6,8,15,17,20,23,29]
private noncomputable def box402 : List (Fin 33) := [5,8,14,18,21,24,28]
private noncomputable def box403 : List (Fin 33) := [4,8,12,16,19,24,31]
private noncomputable def box404 : List (Fin 33) := [4,9,14,16,18,24,31]
private noncomputable def box405 : List (Fin 33) := [5,9,14,15,21,22,31]
private noncomputable def box406 : List (Fin 33) := [3,6,10,15,22,28,31]
private noncomputable def box407 : List (Fin 33) := [5,10,14,18,21,22,29]
private noncomputable def box408 : List (Fin 33) := [4,9,10,16,20,25,31]
private noncomputable def box409 : List (Fin 33) := [6,9,13,16,21,24,28]
private noncomputable def box410 : List (Fin 33) := [6,8,13,16,22,25,28]
private noncomputable def box411 : List (Fin 33) := [4,8,13,16,21,25,29]
private noncomputable def leaf56 : SignCertificate.Tree 33 := .leaf [(231,box4),(231,box398),(33,box399),(66,box400),(33,box401),(99,box402),(33,box403),(33,box404),(33,box405),(66,box406),(66,box407),(66,box408),(33,box409),(33,box410),(33,box411)] [] 231
private theorem checked56 : leaf56.checkCount tally 6 906192 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 32 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box412 : List (Fin 33) := [0,5,12,14,20,27,31]
private noncomputable def pos57 := box412 :: pos55
private noncomputable def neg57 := box412 :: neg0
private noncomputable def mask57 : Nat := unionDigits% 33 1 1 seedMask [1,6,9,14,18,22,29] [5,7,10,14,16,18,25] [4,6,9,14,17,21,26] [1,5,9,12,16,24,31] [0,5,12,17,22,25,30] [4,5,7,10,14,22,29] [1,2,7,12,17,26,32] [0,5,12,14,20,27,31]
private theorem cached57 : fullMask 1 box412 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box412 ||| a) eq55).trans cached57
private noncomputable def box413 : List (Fin 33) := [1,3,6,13,24,26,28]
private noncomputable def pos58 := box413 :: pos55
private noncomputable def neg58 := box413 :: neg57
private noncomputable def mask58 : Nat := unionDigits% 33 1 1 seedMask [1,6,9,14,18,22,29] [5,7,10,14,16,18,25] [4,6,9,14,17,21,26] [1,5,9,12,16,24,31] [0,5,12,17,22,25,30] [4,5,7,10,14,22,29] [1,2,7,12,17,26,32] [1,3,6,13,24,26,28]
private theorem cached58 : fullMask 1 box413 ||| mask55 = mask58 := by decide +kernel
private theorem eq58 : fullUnion 1 pos58 = mask58 := (congrArg (fun a => fullMask 1 box413 ||| a) eq55).trans cached58
private noncomputable def box414 : List (Fin 33) := [2,11,15,16,18,25,32]
private noncomputable def box415 : List (Fin 33) := [6,9,13,17,19,22,30]
private noncomputable def box416 : List (Fin 33) := [2,9,16,18,22,25,29]
private noncomputable def box417 : List (Fin 33) := [4,8,10,18,21,25,30]
private noncomputable def box418 : List (Fin 33) := [4,8,10,16,21,23,32]
private noncomputable def box419 : List (Fin 33) := [4,8,10,17,20,23,32]
private noncomputable def box420 : List (Fin 33) := [8,10,11,17,20,23,29]
private noncomputable def box421 : List (Fin 33) := [6,8,11,18,20,23,30]
private noncomputable def box422 : List (Fin 33) := [4,10,11,18,19,22,32]
private noncomputable def box423 : List (Fin 33) := [7,9,11,17,19,23,30]
private noncomputable def box424 : List (Fin 33) := [2,10,15,19,21,22,32]
private noncomputable def leaf59 : SignCertificate.Tree 33 := .leaf [(66,box414),(297,box413),(99,box415),(231,box412),(66,box416),(33,box417),(66,box418),(33,box419),(33,box420),(33,box421),(33,box422),(66,box423),(33,box424)] [] 231
private theorem checked59 : leaf59.checkCount tally 6 906192 mask55 pos55 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 32 6 pos55 neg58 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf59 thresholdOK eq55 checked59
private noncomputable def box425 : List (Fin 33) := [2,6,8,10,16,22,32]
private noncomputable def pos60 := box425 :: pos58
private noncomputable def neg60 := box425 :: neg57
private noncomputable def mask60 := fullMask 1 box425 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box425 ||| a) eq58
private noncomputable def box426 : List (Fin 33) := [2,11,15,18,20,26,29]
private noncomputable def box427 : List (Fin 33) := [1,11,14,17,23,26,31]
private noncomputable def box428 : List (Fin 33) := [3,9,14,17,18,26,30]
private noncomputable def box429 : List (Fin 33) := [4,9,13,18,21,24,28]
private noncomputable def box430 : List (Fin 33) := [6,9,17,19,21,25,26]
private noncomputable def box431 : List (Fin 33) := [4,7,15,17,20,25,29]
private noncomputable def box432 : List (Fin 33) := [4,7,13,17,21,25,29]
private noncomputable def box433 : List (Fin 33) := [6,9,13,15,18,26,29]
private noncomputable def box434 : List (Fin 33) := [1,8,14,16,24,26,32]
private noncomputable def box435 : List (Fin 33) := [1,14,16,21,24,26,29]
private noncomputable def box436 : List (Fin 33) := [1,11,17,23,24,26,29]
private noncomputable def box437 : List (Fin 33) := [4,9,14,15,20,25,29]
private noncomputable def box438 : List (Fin 33) := [5,12,15,18,23,24,26]
private noncomputable def box439 : List (Fin 33) := [7,9,15,18,22,25,26]
private noncomputable def leaf61 : SignCertificate.Tree 33 := .leaf [(33,box426),(1650,box4),(1815,box425),(264,box427),(1584,box412),(198,box428),(693,box429),(198,box430),(363,box431),(660,box432),(264,box433),(33,box434),(33,box435),(132,box436),(132,box437),(264,box438),(396,box439)] [] 1848
private theorem checked61 : leaf61.checkCount tally 6 906192 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 32 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box440 : List (Fin 33) := [2,6,8,11,21,24,29]
private noncomputable def pos62 := box440 :: pos60
private noncomputable def neg62 := box440 :: neg57
private noncomputable def mask62 := fullMask 1 box440 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box440 ||| a) eq60
private noncomputable def box441 : List (Fin 33) := [1,9,14,17,23,25,32]
private noncomputable def box442 : List (Fin 33) := [3,10,13,16,18,23,32]
private noncomputable def box443 : List (Fin 33) := [4,10,14,17,19,25,28]
private noncomputable def box444 : List (Fin 33) := [1,10,16,18,23,26,30]
private noncomputable def box445 : List (Fin 33) := [1,7,16,18,21,26,32]
private noncomputable def box446 : List (Fin 33) := [4,8,14,15,18,23,32]
private noncomputable def leaf63 : SignCertificate.Tree 33 := .leaf [(66,box4),(363,box440),(231,box412),(33,box441),(33,box442),(165,box443),(33,box444),(99,box445),(66,box446)] [] 231
private theorem checked63 : leaf63.checkCount tally 6 906192 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 32 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box447 : List (Fin 33) := [3,6,8,16,19,22,26]
private noncomputable def pos64 := box447 :: pos62
private noncomputable def neg64 := box447 :: neg57
private noncomputable def mask64 := fullMask 1 box447 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box447 ||| a) eq62
private noncomputable def box448 : List (Fin 33) := [2,10,14,17,18,29,30]
private noncomputable def box449 : List (Fin 33) := [1,7,11,15,23,29,32]
private noncomputable def box450 : List (Fin 33) := [2,9,13,18,23,24,30]
private noncomputable def box451 : List (Fin 33) := [2,8,13,15,18,27,32]
private noncomputable def box452 : List (Fin 33) := [1,10,13,17,22,25,32]
private noncomputable def leaf65 : SignCertificate.Tree 33 := .leaf [(33,box448),(396,box447),(132,box449),(66,box4),(231,box412),(132,box450),(66,box451),(33,box452)] [] 231
private theorem checked65 : leaf65.checkCount tally 6 906192 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 32 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box453 : List (Fin 33) := [1,3,8,13,19,28,29]
private noncomputable def pos66 := box453 :: pos64
private noncomputable def neg66 := box453 :: neg57
private noncomputable def mask66 := fullMask 1 box453 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box453 ||| a) eq64
private noncomputable def box454 : List (Fin 33) := [7,10,15,16,22,24,26]
private noncomputable def box455 : List (Fin 33) := [6,7,11,15,17,25,32]
private noncomputable def box456 : List (Fin 33) := [6,10,15,18,21,23,26]
private noncomputable def box457 : List (Fin 33) := [2,8,10,17,22,25,32]
private noncomputable def box458 : List (Fin 33) := [6,9,15,17,23,24,26]
private noncomputable def box459 : List (Fin 33) := [4,7,9,18,22,25,31]
private noncomputable def box460 : List (Fin 33) := [5,10,15,18,21,24,26]
private noncomputable def box461 : List (Fin 33) := [3,7,11,15,21,24,32]
private noncomputable def box462 : List (Fin 33) := [4,7,11,15,21,23,32]
private noncomputable def box463 : List (Fin 33) := [2,6,11,18,22,25,32]
private noncomputable def box464 : List (Fin 33) := [2,7,16,17,23,25,30]
private noncomputable def box465 : List (Fin 33) := [4,11,12,16,18,24,30]
private noncomputable def leaf67 : SignCertificate.Tree 33 := .leaf [(33,box4),(66,box454),(297,box453),(33,box455),(198,box412),(66,box456),(66,box457),(66,box458),(33,box459),(33,box460),(33,box461),(33,box462),(66,box463),(33,box464),(33,box465)] [] 231
private theorem checked67 : leaf67.checkCount tally 6 906192 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 32 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box466 : List (Fin 33) := [2,6,10,17,22,23,25]
private noncomputable def pos68 := box466 :: pos66
private noncomputable def neg68 := box466 :: neg57
private noncomputable def mask68 := fullMask 1 box466 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box466 ||| a) eq66
private noncomputable def box467 : List (Fin 33) := [1,7,9,16,25,29,32]
private noncomputable def box468 : List (Fin 33) := [4,9,13,15,19,25,29]
private noncomputable def box469 : List (Fin 33) := [7,8,13,15,19,26,28]
private noncomputable def box470 : List (Fin 33) := [4,7,9,16,19,26,32]
private noncomputable def box471 : List (Fin 33) := [7,9,15,18,19,21,29]
private noncomputable def box472 : List (Fin 33) := [4,8,9,15,17,29,32]
private noncomputable def box473 : List (Fin 33) := [4,9,13,16,18,24,30]
private noncomputable def box474 : List (Fin 33) := [4,7,11,16,18,29,30]
private noncomputable def box475 : List (Fin 33) := [3,8,14,16,21,25,29]
private noncomputable def box476 : List (Fin 33) := [4,8,11,16,21,25,29]
private noncomputable def box477 : List (Fin 33) := [3,8,13,18,21,24,29]
private noncomputable def box478 : List (Fin 33) := [7,9,13,15,16,26,30]
private noncomputable def box479 : List (Fin 33) := [6,9,11,14,18,25,30]
private noncomputable def box480 : List (Fin 33) := [3,9,12,17,18,26,30]
private noncomputable def box481 : List (Fin 33) := [3,8,11,16,17,26,32]
private noncomputable def box482 : List (Fin 33) := [6,7,11,16,18,26,30]
private noncomputable def leaf69 : SignCertificate.Tree 33 := .leaf [(132,box467),(1419,box4),(2541,box466),(3531,box412),(132,box468),(132,box469),(759,box470),(99,box471),(561,box472),(429,box473),(165,box474),(264,box475),(495,box476),(693,box477),(99,box478),(264,box479),(66,box480),(99,box481),(99,box482)] [] 2541
private theorem checked69 : leaf69.checkCount tally 6 906192 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 32 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box483 : List (Fin 33) := [1,7,10,14,20,25,28]
private noncomputable def pos70 := box483 :: pos68
private noncomputable def neg70 := box483 :: neg57
private noncomputable def mask70 := fullMask 1 box483 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box483 ||| a) eq68
private noncomputable def box484 : List (Fin 33) := [3,6,14,16,22,24,31]
private noncomputable def box485 : List (Fin 33) := [4,5,13,18,22,24,31]
private noncomputable def box486 : List (Fin 33) := [5,6,13,16,18,24,32]
private noncomputable def box487 : List (Fin 33) := [4,9,13,17,19,22,30]
private noncomputable def box488 : List (Fin 33) := [4,8,9,15,22,24,32]
private noncomputable def box489 : List (Fin 33) := [2,4,9,17,23,30,32]
private noncomputable def box490 : List (Fin 33) := [5,9,14,15,18,24,29]
private noncomputable def box491 : List (Fin 33) := [3,8,9,16,19,26,32]
private noncomputable def box492 : List (Fin 33) := [4,6,9,17,22,26,31]
private noncomputable def box493 : List (Fin 33) := [3,6,9,17,21,26,32]
private noncomputable def box494 : List (Fin 33) := [2,4,12,17,24,29,31]
private noncomputable def box495 : List (Fin 33) := [4,9,12,14,17,24,32]
private noncomputable def box496 : List (Fin 33) := [2,6,8,17,22,29,32]
private noncomputable def box497 : List (Fin 33) := [4,9,12,15,18,23,31]
private noncomputable def leaf71 : SignCertificate.Tree 33 := .leaf [(495,box4),(1188,box483),(66,box484),(132,box485),(330,box486),(165,box487),(33,box488),(33,box489),(33,box490),(198,box412),(33,box491),(66,box492),(99,box493),(33,box494),(33,box495),(132,box496),(198,box497)] [] 693
private theorem checked71 : leaf71.checkCount tally 6 906192 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 32 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box498 : List (Fin 33) := [1,2,6,15,20,28,32]
private noncomputable def pos72 := box498 :: pos70
private noncomputable def neg72 := box498 :: neg57
private noncomputable def mask72 := fullMask 1 box498 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box498 ||| a) eq70
private noncomputable def box499 : List (Fin 33) := [7,9,12,15,18,22,30]
private noncomputable def box500 : List (Fin 33) := [8,9,12,18,22,24,26]
private noncomputable def box501 : List (Fin 33) := [5,9,13,18,22,25,26]
private noncomputable def box502 : List (Fin 33) := [3,7,10,14,23,26,31]
private noncomputable def box503 : List (Fin 33) := [4,7,10,14,20,26,31]
private noncomputable def box504 : List (Fin 33) := [4,8,10,14,22,26,30]
private noncomputable def box505 : List (Fin 33) := [3,8,12,16,19,24,31]
private noncomputable def box506 : List (Fin 33) := [7,10,11,17,18,23,29]
private noncomputable def box507 : List (Fin 33) := [4,8,10,16,21,25,30]
private noncomputable def box508 : List (Fin 33) := [5,8,13,17,18,24,29]
private noncomputable def box509 : List (Fin 33) := [4,8,11,17,22,24,29]
private noncomputable def box510 : List (Fin 33) := [3,9,14,16,19,25,29]
private noncomputable def box511 : List (Fin 33) := [4,8,13,16,19,25,29]
private noncomputable def box512 : List (Fin 33) := [7,9,13,17,22,24,26]
private noncomputable def box513 : List (Fin 33) := [7,10,12,17,22,24,26]
private noncomputable def box514 : List (Fin 33) := [3,9,12,16,18,24,31]
private noncomputable def box515 : List (Fin 33) := [3,7,13,16,21,23,31]
private noncomputable def box516 : List (Fin 33) := [3,7,11,17,22,25,30]
private noncomputable def box517 : List (Fin 33) := [4,9,12,16,19,23,30]
private noncomputable def box518 : List (Fin 33) := [4,9,13,14,18,25,30]
private noncomputable def leaf73 : SignCertificate.Tree 33 := .leaf [(924,box4),(66,box499),(1848,box498),(99,box500),(561,box501),(198,box502),(297,box503),(33,box504),(198,box505),(495,box506),(924,box412),(528,box507),(99,box309),(264,box508),(396,box509),(264,box510),(330,box511),(363,box512),(297,box513),(132,box514),(99,box515),(33,box516),(132,box517),(132,box518)] [] 1848
private theorem checked73 : leaf73.checkCount tally 6 906192 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 32 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box519 : List (Fin 33) := [1,9,12,14,17,20,29]
private noncomputable def pos74 := box519 :: pos72
private noncomputable def neg74 := box519 :: neg57
private noncomputable def mask74 : Nat := unionDigits% 33 1 1 mask58 [2,6,8,10,16,22,32] [2,6,8,11,21,24,29] [3,6,8,16,19,22,26] [1,3,8,13,19,28,29] [2,6,10,17,22,23,25] [1,7,10,14,20,25,28] [1,2,6,15,20,28,32] [1,9,12,14,17,20,29]
private theorem cached74 : fullMask 1 box519 ||| mask72 = mask74 := by decide +kernel
private theorem eq74 : fullUnion 1 pos74 = mask74 := (congrArg (fun a => fullMask 1 box519 ||| a) eq72).trans cached74
private noncomputable def box520 : List (Fin 33) := [4,7,8,16,23,26,31]
private noncomputable def box521 : List (Fin 33) := [4,6,8,17,23,26,31]
private noncomputable def box522 : List (Fin 33) := [4,6,8,16,21,26,32]
private noncomputable def box523 : List (Fin 33) := [5,7,14,16,21,24,28]
private noncomputable def box524 : List (Fin 33) := [2,5,13,21,22,25,31]
private noncomputable def box525 : List (Fin 33) := [2,5,10,16,22,27,32]
private noncomputable def box526 : List (Fin 33) := [6,7,13,15,22,25,28]
private noncomputable def box527 : List (Fin 33) := [2,6,8,15,25,28,32]
private noncomputable def box528 : List (Fin 33) := [3,7,10,16,19,25,32]
private noncomputable def box529 : List (Fin 33) := [2,7,9,18,24,26,31]
private noncomputable def box530 : List (Fin 33) := [5,8,15,18,22,24,26]
private noncomputable def box531 : List (Fin 33) := [3,5,10,14,24,26,32]
private noncomputable def box532 : List (Fin 33) := [3,5,10,18,21,25,32]
private noncomputable def box533 : List (Fin 33) := [4,7,10,19,25,26,28]
private noncomputable def box534 : List (Fin 33) := [5,8,12,18,19,24,28]
private noncomputable def box535 : List (Fin 33) := [2,7,13,16,21,25,31]
private noncomputable def box536 : List (Fin 33) := [4,8,12,15,23,25,28]
private noncomputable def box537 : List (Fin 33) := [4,6,11,15,23,24,31]
private noncomputable def box538 : List (Fin 33) := [2,4,8,19,25,28,32]
private noncomputable def box539 : List (Fin 33) := [4,7,10,16,22,25,30]
private noncomputable def box540 : List (Fin 33) := [2,7,11,18,21,24,32]
private noncomputable def leaf75 : SignCertificate.Tree 33 := .leaf [(6567,box4),(8745,box519),(429,box520),(1881,box521),(2541,box522),(99,box523),(528,box524),(2937,box525),(2706,box526),(99,box527),(1518,box412),(297,box528),(1947,box529),(1056,box530),(66,box531),(1155,box532),(165,box533),(726,box534),(924,box535),(1023,box536),(858,box537),(330,box538),(858,box539),(660,box540)] [] 8085
private theorem checked75 : leaf75.checkCount tally 6 906192 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 32 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box541 : List (Fin 33) := [3,6,13,15,17,19,28]
private noncomputable def pos76 := box541 :: pos74
private noncomputable def neg76 := box541 :: neg57
private noncomputable def mask76 := fullMask 1 box541 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box541 ||| a) eq74
private noncomputable def box542 : List (Fin 33) := [1,9,12,17,22,25,32]
private noncomputable def box543 : List (Fin 33) := [1,7,14,20,22,25,31]
private noncomputable def box544 : List (Fin 33) := [1,7,9,21,24,26,32]
private noncomputable def box545 : List (Fin 33) := [1,8,10,21,24,26,31]
private noncomputable def box546 : List (Fin 33) := [2,9,11,17,24,26,29]
private noncomputable def box547 : List (Fin 33) := [2,9,12,16,22,25,30]
private noncomputable def box548 : List (Fin 33) := [4,8,10,16,22,25,29]
private noncomputable def box549 : List (Fin 33) := [2,5,9,18,23,26,32]
private noncomputable def box550 : List (Fin 33) := [2,7,9,17,23,25,32]
private noncomputable def box551 : List (Fin 33) := [2,7,10,18,22,24,32]
private noncomputable def box552 : List (Fin 33) := [2,8,11,16,23,26,30]
private noncomputable def box553 : List (Fin 33) := [2,10,11,18,21,25,30]
private noncomputable def box554 : List (Fin 33) := [5,8,9,17,21,24,30]
private noncomputable def box555 : List (Fin 33) := [6,9,11,14,18,23,30]
private noncomputable def box556 : List (Fin 33) := [5,8,10,16,18,25,30]
private noncomputable def box557 : List (Fin 33) := [5,9,10,15,18,25,30]
private noncomputable def leaf77 : SignCertificate.Tree 33 := .leaf [(825,box4),(1947,box541),(264,box542),(165,box543),(759,box544),(132,box545),(297,box546),(33,box547),(924,box548),(1551,box412),(33,box549),(231,box550),(561,box551),(627,box552),(66,box553),(99,box554),(33,box555),(66,box556),(99,box557)] [] 1848
private theorem checked77 : leaf77.checkCount tally 6 906192 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 32 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box558 : List (Fin 33) := [5,7,9,13,17,21,29]
private noncomputable def pos78 := box558 :: pos76
private noncomputable def neg78 := box558 :: neg57
private noncomputable def mask78 := fullMask 1 box558 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box558 ||| a) eq76
private noncomputable def box559 : List (Fin 33) := [4,10,14,16,22,25,26]
private noncomputable def box560 : List (Fin 33) := [2,6,12,15,21,25,32]
private noncomputable def box561 : List (Fin 33) := [2,8,13,16,18,26,31]
private noncomputable def box562 : List (Fin 33) := [2,4,9,20,24,26,32]
private noncomputable def box563 : List (Fin 33) := [4,8,16,18,23,24,26]
private noncomputable def box564 : List (Fin 33) := [2,7,8,16,24,26,32]
private noncomputable def box565 : List (Fin 33) := [2,4,8,17,25,28,32]
private noncomputable def box566 : List (Fin 33) := [1,8,14,17,20,25,32]
private noncomputable def box567 : List (Fin 33) := [1,7,15,18,22,25,31]
private noncomputable def box568 : List (Fin 33) := [2,8,10,17,21,24,32]
private noncomputable def box569 : List (Fin 33) := [2,4,9,18,22,28,32]
private noncomputable def box570 : List (Fin 33) := [2,10,13,15,18,24,32]
private noncomputable def leaf79 : SignCertificate.Tree 33 := .leaf [(924,box4),(462,box559),(165,box560),(759,box412),(924,box558),(66,box561),(99,box562),(198,box563),(99,box564),(132,box565),(66,box566),(99,box567),(165,box568),(33,box569),(165,box570)] [] 924
private theorem checked79 : leaf79.checkCount tally 6 906192 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 32 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box571 : List (Fin 33) := [2,6,8,15,19,26,30]
private noncomputable def pos80 := box571 :: pos78
private noncomputable def neg80 := box571 :: neg57
private noncomputable def mask80 := fullMask 1 box571 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box571 ||| a) eq78
private noncomputable def box572 : List (Fin 33) := [2,9,14,18,21,25,28]
private noncomputable def box573 : List (Fin 33) := [2,7,9,18,22,24,32]
private noncomputable def box574 : List (Fin 33) := [1,10,15,18,22,25,29]
private noncomputable def box575 : List (Fin 33) := [3,7,13,17,21,24,29]
private noncomputable def box576 : List (Fin 33) := [2,4,11,17,21,26,32]
private noncomputable def box577 : List (Fin 33) := [1,6,9,16,22,28,32]
private noncomputable def box578 : List (Fin 33) := [4,9,11,15,21,25,28]
private noncomputable def box579 : List (Fin 33) := [3,4,10,17,23,25,32]
private noncomputable def box580 : List (Fin 33) := [3,9,10,16,18,23,32]
private noncomputable def box581 : List (Fin 33) := [1,7,12,18,22,24,32]
private noncomputable def box582 : List (Fin 33) := [1,7,10,16,23,26,32]
private noncomputable def box583 : List (Fin 33) := [4,10,11,15,22,23,29]
private noncomputable def box584 : List (Fin 33) := [4,10,13,16,18,23,29]
private noncomputable def box585 : List (Fin 33) := [1,6,11,18,23,25,32]
private noncomputable def box586 : List (Fin 33) := [4,9,10,17,22,25,28]
private noncomputable def box587 : List (Fin 33) := [1,8,11,18,22,24,32]
private noncomputable def box588 : List (Fin 33) := [3,11,13,16,22,23,28]
private noncomputable def box589 : List (Fin 33) := [1,9,12,16,20,25,32]
private noncomputable def box590 : List (Fin 33) := [1,9,12,17,22,25,31]
private noncomputable def box591 : List (Fin 33) := [1,8,12,16,21,25,32]
private noncomputable def box592 : List (Fin 33) := [1,8,13,16,23,25,31]
private noncomputable def box593 : List (Fin 33) := [1,7,14,16,23,24,32]
private noncomputable def box594 : List (Fin 33) := [1,5,11,16,21,28,32]
private noncomputable def leaf81 : SignCertificate.Tree 33 := .leaf [(1485,box4),(7260,box412),(5907,box571),(33,box572),(1188,box573),(924,box574),(4422,box575),(264,box576),(627,box577),(2475,box578),(363,box579),(594,box580),(297,box581),(1221,box582),(99,box583),(1947,box584),(1023,box585),(2244,box586),(1386,box587),(528,box588),(132,box589),(99,box590),(66,box591),(33,box592),(99,box593),(132,box594)] [] 7392
private theorem checked81 : leaf81.checkCount tally 6 906192 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 32 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box595 : List (Fin 33) := [1,6,10,16,21,26,32]
private noncomputable def pos82 := box595 :: pos80
private noncomputable def neg82 := box595 :: neg57
private noncomputable def mask82 := fullMask 1 box595 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box595 ||| a) eq80
private noncomputable def box596 : List (Fin 33) := [4,8,13,18,21,23,26]
private noncomputable def box597 : List (Fin 33) := [3,8,11,17,19,25,29]
private noncomputable def box598 : List (Fin 33) := [2,7,9,18,22,25,31]
private noncomputable def box599 : List (Fin 33) := [5,10,14,15,18,24,26]
private noncomputable def box600 : List (Fin 33) := [2,6,10,18,24,27,29]
private noncomputable def box601 : List (Fin 33) := [2,6,10,17,20,25,32]
private noncomputable def box602 : List (Fin 33) := [2,5,10,13,21,28,32]
private noncomputable def box603 : List (Fin 33) := [4,7,9,17,22,24,30]
private noncomputable def box604 : List (Fin 33) := [4,7,11,17,18,24,30]
private noncomputable def box605 : List (Fin 33) := [4,9,12,15,18,23,29]
private noncomputable def box606 : List (Fin 33) := [4,7,11,13,17,24,32]
private noncomputable def box607 : List (Fin 33) := [5,7,13,15,19,25,28]
private noncomputable def box608 : List (Fin 33) := [2,7,14,17,23,25,28]
private noncomputable def box609 : List (Fin 33) := [2,7,14,19,22,24,28]
private noncomputable def box610 : List (Fin 33) := [2,8,13,17,22,25,28]
private noncomputable def box611 : List (Fin 33) := [2,7,13,17,21,24,30]
private noncomputable def box612 : List (Fin 33) := [3,7,13,16,20,24,29]
private noncomputable def box613 : List (Fin 33) := [3,5,7,15,24,28,31]
private noncomputable def box614 : List (Fin 33) := [4,5,9,15,19,26,32]
private noncomputable def box615 : List (Fin 33) := [5,8,11,15,20,24,28]
private noncomputable def box616 : List (Fin 33) := [2,5,8,18,22,26,32]
private noncomputable def box617 : List (Fin 33) := [4,8,13,14,19,24,29]
private noncomputable def box618 : List (Fin 33) := [4,6,10,15,19,28,30]
private noncomputable def box619 : List (Fin 33) := [3,8,10,15,19,24,31]
private noncomputable def box620 : List (Fin 33) := [4,8,11,15,18,24,30]
private noncomputable def box621 : List (Fin 33) := [3,6,9,15,22,28,30]
private noncomputable def box622 : List (Fin 33) := [4,7,10,15,21,26,29]
private noncomputable def leaf83 : SignCertificate.Tree 33 := .leaf [(4620,box596),(169884,box597),(218031,box598),(30360,box599),(382899,box4),(557238,box412),(7788,box600),(30756,box601),(13662,box602),(674553,box595),(99759,box603),(48510,box604),(366333,box605),(21318,box606),(35310,box607),(53493,box608),(66462,box609),(299871,box610),(83754,box611),(132792,box612),(17160,box613),(33528,box614),(86559,box615),(33528,box616),(99792,box617),(4554,box618),(14916,box619),(98175,box620),(89694,box621),(30756,box622)] [] 807345
private theorem checked83 : leaf83.checkCount tally 6 906192 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 32 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box623 : List (Fin 33) := [1,4,14,20,21,24,25]
private noncomputable def box624 : List (Fin 33) := [1,4,14,17,20,21,31]
private noncomputable def box625 : List (Fin 33) := [1,4,13,18,19,23,30]
private noncomputable def box626 : List (Fin 33) := [1,5,9,20,21,25,29]
private noncomputable def box627 : List (Fin 33) := [7,10,11,12,14,15,31]
private noncomputable def box628 : List (Fin 33) := [8,9,10,12,15,17,29]
private noncomputable def box629 : List (Fin 33) := [0,6,8,14,24,27,30]
private noncomputable def box630 : List (Fin 33) := [0,6,9,12,22,28,31]
private noncomputable def leaf84 : SignCertificate.Tree 33 := .leaf [(495,box623),(132,box624),(693,box625),(396,box626),(198,box627),(297,box628),(1023,box629),(33,box630)] [] 693
private theorem checked84 : leaf84.checkCount tally 6 906192 mask82 pos82 neg57 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 32 6 pos82 neg57 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf84 thresholdOK eq82 checked84
private theorem ok82 : SignCertificate.Excludes 32 6 pos80 neg57 := SignCertificate.splitExcludes box595 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 32 6 pos78 neg57 := SignCertificate.splitExcludes box571 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 32 6 pos76 neg57 := SignCertificate.splitExcludes box558 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 32 6 pos74 neg57 := SignCertificate.splitExcludes box541 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 32 6 pos72 neg57 := SignCertificate.splitExcludes box519 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 32 6 pos70 neg57 := SignCertificate.splitExcludes box498 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 32 6 pos68 neg57 := SignCertificate.splitExcludes box483 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 32 6 pos66 neg57 := SignCertificate.splitExcludes box466 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 32 6 pos64 neg57 := SignCertificate.splitExcludes box453 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 32 6 pos62 neg57 := SignCertificate.splitExcludes box447 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 32 6 pos60 neg57 := SignCertificate.splitExcludes box440 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 32 6 pos58 neg57 := SignCertificate.splitExcludes box425 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 32 6 pos55 neg57 := SignCertificate.splitExcludes box413 (by decide) ok60 ok59
private noncomputable def box631 : List (Fin 33) := [1,6,8,14,18,26,29]
private noncomputable def pos85 := box631 :: pos57
private noncomputable def neg85 := box631 :: neg0
private noncomputable def mask85 := fullMask 1 box631 ||| mask57
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box631 ||| a) eq57
private noncomputable def box632 : List (Fin 33) := [5,9,12,17,20,24,28]
private noncomputable def box633 : List (Fin 33) := [4,10,13,16,21,24,28]
private noncomputable def box634 : List (Fin 33) := [4,5,13,16,20,25,32]
private noncomputable def box635 : List (Fin 33) := [4,9,11,15,21,22,32]
private noncomputable def box636 : List (Fin 33) := [2,7,13,17,21,25,31]
private noncomputable def box637 : List (Fin 33) := [2,8,10,16,22,25,32]
private noncomputable def box638 : List (Fin 33) := [2,7,10,17,22,25,32]
private noncomputable def box639 : List (Fin 33) := [5,10,12,16,17,24,31]
private noncomputable def box640 : List (Fin 33) := [5,7,11,15,20,24,31]
private noncomputable def leaf86 : SignCertificate.Tree 33 := .leaf [(297,box631),(231,box4),(66,box632),(99,box633),(66,box634),(99,box635),(99,box636),(33,box637),(33,box638),(33,box639),(33,box640)] [] 231
private theorem checked86 : leaf86.checkCount tally 6 906192 mask57 pos57 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 32 6 pos57 neg85 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf86 thresholdOK eq57 checked86
private noncomputable def box641 : List (Fin 33) := [1,4,8,16,21,24,29]
private noncomputable def pos87 := box641 :: pos85
private noncomputable def neg87 := box641 :: neg0
private noncomputable def mask87 := fullMask 1 box641 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box641 ||| a) eq85
private noncomputable def box642 : List (Fin 33) := [7,10,13,17,18,20,32]
private noncomputable def box643 : List (Fin 33) := [6,10,13,14,20,26,28]
private noncomputable def box644 : List (Fin 33) := [5,7,10,15,18,26,32]
private noncomputable def box645 : List (Fin 33) := [2,7,11,15,19,28,32]
private noncomputable def box646 : List (Fin 33) := [6,10,12,14,18,23,31]
private noncomputable def box647 : List (Fin 33) := [8,9,13,16,18,25,28]
private noncomputable def box648 : List (Fin 33) := [9,12,13,15,18,20,32]
private noncomputable def box649 : List (Fin 33) := [7,11,12,16,18,25,28]
private noncomputable def box650 : List (Fin 33) := [7,10,12,17,18,25,28]
private noncomputable def box651 : List (Fin 33) := [4,7,13,15,18,26,31]
private noncomputable def box652 : List (Fin 33) := [6,10,12,15,17,22,32]
private noncomputable def box653 : List (Fin 33) := [2,7,12,15,22,25,32]
private noncomputable def box654 : List (Fin 33) := [4,7,11,14,18,26,32]
private noncomputable def box655 : List (Fin 33) := [5,6,13,15,18,25,32]
private noncomputable def box656 : List (Fin 33) := [7,9,13,14,17,24,31]
private noncomputable def leaf88 : SignCertificate.Tree 33 := .leaf [(1617,box4),(99,box642),(2673,box641),(924,box643),(66,box644),(462,box645),(33,box646),(132,box647),(132,box648),(66,box649),(33,box650),(363,box651),(462,box652),(99,box653),(264,box654),(33,box655),(165,box656)] [] 1617
private theorem checked88 : leaf88.checkCount tally 6 906192 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 32 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box657 : List (Fin 33) := [4,6,9,10,14,24,28]
private noncomputable def pos89 := box657 :: pos87
private noncomputable def neg89 := box657 :: neg0
private noncomputable def mask89 := fullMask 1 box657 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box657 ||| a) eq87
private noncomputable def box658 : List (Fin 33) := [1,8,17,19,20,26,32]
private noncomputable def box659 : List (Fin 33) := [1,7,13,19,22,26,32]
private noncomputable def box660 : List (Fin 33) := [1,8,14,18,21,26,32]
private noncomputable def box661 : List (Fin 33) := [2,5,14,17,21,29,31]
private noncomputable def box662 : List (Fin 33) := [2,7,16,18,21,25,30]
private noncomputable def box663 : List (Fin 33) := [2,11,16,18,21,22,31]
private noncomputable def box664 : List (Fin 33) := [2,8,12,17,21,25,31]
private noncomputable def leaf90 : SignCertificate.Tree 33 := .leaf [(396,box657),(231,box4),(99,box658),(33,box659),(99,box660),(66,box661),(33,box662),(99,box663),(33,box664)] [] 231
private theorem checked90 : leaf90.checkCount tally 6 906192 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 32 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box665 : List (Fin 33) := [1,5,8,12,16,24,32]
private noncomputable def pos91 := box665 :: pos89
private noncomputable def neg91 := box665 :: neg0
private noncomputable def mask91 := fullMask 1 box665 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box665 ||| a) eq89
private noncomputable def box666 : List (Fin 33) := [4,7,13,17,22,26,28]
private noncomputable def box667 : List (Fin 33) := [2,10,15,18,20,25,29]
private noncomputable def box668 : List (Fin 33) := [2,9,13,18,21,26,29]
private noncomputable def box669 : List (Fin 33) := [4,9,13,16,20,23,29]
private noncomputable def box670 : List (Fin 33) := [6,9,13,14,22,23,29]
private noncomputable def box671 : List (Fin 33) := [6,10,14,17,19,22,28]
private noncomputable def box672 : List (Fin 33) := [2,7,12,17,22,25,31]
private noncomputable def box673 : List (Fin 33) := [6,10,13,14,18,22,31]
private noncomputable def box674 : List (Fin 33) := [6,9,10,17,20,22,31]
private noncomputable def box675 : List (Fin 33) := [6,9,14,16,17,22,31]
private noncomputable def box676 : List (Fin 33) := [6,7,14,16,21,25,28]
private noncomputable def box677 : List (Fin 33) := [2,7,10,16,21,29,31]
private noncomputable def box678 : List (Fin 33) := [2,7,10,17,22,27,31]
private noncomputable def box679 : List (Fin 33) := [4,6,13,18,22,25,29]
private noncomputable def box680 : List (Fin 33) := [4,9,13,15,21,26,28]
private noncomputable def box681 : List (Fin 33) := [4,7,10,15,20,26,31]
private noncomputable def box682 : List (Fin 33) := [2,7,13,15,20,28,31]
private noncomputable def leaf92 : SignCertificate.Tree 33 := .leaf [(3234,box4),(3234,box665),(330,box666),(858,box667),(1089,box668),(165,box669),(33,box670),(165,box671),(363,box672),(363,box673),(759,box674),(99,box675),(891,box676),(165,box677),(198,box678),(924,box679),(1089,box680),(726,box681),(561,box682)] [] 3234
private theorem checked92 : leaf92.checkCount tally 6 906192 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 32 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box683 : List (Fin 33) := [1,2,8,13,21,26,32]
private noncomputable def pos93 := box683 :: pos91
private noncomputable def neg93 := box683 :: neg0
private noncomputable def mask93 := fullMask 1 box683 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box683 ||| a) eq91
private noncomputable def box684 : List (Fin 33) := [6,7,14,17,20,24,28]
private noncomputable def box685 : List (Fin 33) := [6,9,12,15,16,25,31]
private noncomputable def box686 : List (Fin 33) := [5,9,14,15,20,24,28]
private noncomputable def box687 : List (Fin 33) := [5,7,12,16,20,22,31]
private noncomputable def box688 : List (Fin 33) := [5,9,10,15,22,25,29]
private noncomputable def box689 : List (Fin 33) := [5,9,14,17,18,23,29]
private noncomputable def box690 : List (Fin 33) := [4,7,10,15,21,25,31]
private noncomputable def box691 : List (Fin 33) := [4,7,12,17,22,24,29]
private noncomputable def box692 : List (Fin 33) := [4,10,12,15,20,24,29]
private noncomputable def box693 : List (Fin 33) := [4,7,10,17,18,27,31]
private noncomputable def box694 : List (Fin 33) := [6,9,14,16,20,22,28]
private noncomputable def box695 : List (Fin 33) := [6,9,13,16,18,25,28]
private noncomputable def box696 : List (Fin 33) := [5,6,14,16,18,25,31]
private noncomputable def box697 : List (Fin 33) := [5,10,13,16,17,22,31]
private noncomputable def leaf94 : SignCertificate.Tree 33 := .leaf [(693,box683),(693,box4),(99,box684),(66,box685),(66,box686),(165,box687),(165,box688),(66,box689),(33,box690),(198,box691),(264,box692),(198,box693),(99,box694),(231,box695),(198,box696),(33,box697)] [] 693
private theorem checked94 : leaf94.checkCount tally 6 906192 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 32 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box698 : List (Fin 33) := [1,2,13,16,20,24,29]
private noncomputable def pos95 := box698 :: pos93
private noncomputable def neg95 := box698 :: neg0
private noncomputable def mask95 := fullMask 1 box698 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box698 ||| a) eq93
private noncomputable def box699 : List (Fin 33) := [4,7,12,15,20,22,32]
private noncomputable def box700 : List (Fin 33) := [4,8,9,15,21,26,31]
private noncomputable def box701 : List (Fin 33) := [6,9,10,15,17,26,31]
private noncomputable def box702 : List (Fin 33) := [4,8,11,14,17,26,32]
private noncomputable def box703 : List (Fin 33) := [5,8,11,17,20,25,28]
private noncomputable def box704 : List (Fin 33) := [6,8,14,18,20,22,28]
private noncomputable def box705 : List (Fin 33) := [5,9,12,14,22,25,28]
private noncomputable def box706 : List (Fin 33) := [5,9,12,14,18,22,32]
private noncomputable def box707 : List (Fin 33) := [5,6,9,16,21,25,32]
private noncomputable def box708 : List (Fin 33) := [4,7,10,16,18,25,32]
private noncomputable def box709 : List (Fin 33) := [5,7,10,15,21,25,30]
private noncomputable def box710 : List (Fin 33) := [5,7,9,15,22,25,31]
private noncomputable def box711 : List (Fin 33) := [6,7,12,15,22,26,28]
private noncomputable def box712 : List (Fin 33) := [5,8,12,14,18,24,31]
private noncomputable def box713 : List (Fin 33) := [4,5,10,17,22,25,32]
private noncomputable def box714 : List (Fin 33) := [4,7,10,14,21,26,31]
private noncomputable def box715 : List (Fin 33) := [4,8,10,14,18,28,31]
private noncomputable def box716 : List (Fin 33) := [6,8,10,15,19,22,32]
private noncomputable def leaf96 : SignCertificate.Tree 33 := .leaf [(1386,box698),(66,box699),(1386,box4),(297,box700),(231,box701),(165,box702),(165,box703),(198,box704),(99,box705),(264,box706),(363,box707),(429,box708),(66,box709),(132,box710),(528,box711),(99,box712),(33,box713),(165,box714),(396,box715),(66,box716)] [] 1386
private theorem checked96 : leaf96.checkCount tally 6 906192 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 32 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box717 : List (Fin 33) := [2,7,12,15,17,22,25]
private noncomputable def pos97 := box717 :: pos95
private noncomputable def neg97 := box717 :: neg0
private noncomputable def mask97 := fullMask 1 box717 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box717 ||| a) eq95
private noncomputable def box718 : List (Fin 33) := [2,9,15,20,23,24,28]
private noncomputable def box719 : List (Fin 33) := [1,7,10,19,21,30,32]
private noncomputable def box720 : List (Fin 33) := [5,7,10,16,20,28,29]
private noncomputable def box721 : List (Fin 33) := [5,8,9,14,20,26,31]
private noncomputable def box722 : List (Fin 33) := [5,6,9,14,21,29,31]
private noncomputable def box723 : List (Fin 33) := [4,5,10,13,21,29,32]
private noncomputable def box724 : List (Fin 33) := [1,6,10,17,24,29,32]
private noncomputable def box725 : List (Fin 33) := [1,6,9,20,26,28,32]
private noncomputable def box726 : List (Fin 33) := [1,10,14,16,19,28,32]
private noncomputable def box727 : List (Fin 33) := [1,10,14,18,20,27,31]
private noncomputable def leaf98 : SignCertificate.Tree 33 := .leaf [(33,box718),(132,box719),(1221,box4),(1980,box717),(99,box720),(165,box721),(594,box722),(264,box723),(198,box724),(363,box725),(198,box726),(198,box727)] [] 1155
private theorem checked98 : leaf98.checkCount tally 6 906192 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 32 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box728 : List (Fin 33) := [1,7,9,12,15,24,32]
private noncomputable def pos99 := box728 :: pos97
private noncomputable def neg99 := box728 :: neg0
private noncomputable def mask99 : Nat := unionDigits% 33 1 1 mask57 [1,6,8,14,18,26,29] [1,4,8,16,21,24,29] [4,6,9,10,14,24,28] [1,5,8,12,16,24,32] [1,2,8,13,21,26,32] [1,2,13,16,20,24,29] [2,7,12,15,17,22,25] [1,7,9,12,15,24,32]
private theorem cached99 : fullMask 1 box728 ||| mask97 = mask99 := by decide +kernel
private theorem eq99 : fullUnion 1 pos99 = mask99 := (congrArg (fun a => fullMask 1 box728 ||| a) eq97).trans cached99
private noncomputable def box729 : List (Fin 33) := [5,7,12,16,21,26,28]
private noncomputable def box730 : List (Fin 33) := [5,6,14,18,21,25,28]
private noncomputable def box731 : List (Fin 33) := [2,6,13,17,21,26,31]
private noncomputable def box732 : List (Fin 33) := [2,6,14,16,21,26,31]
private noncomputable def box733 : List (Fin 33) := [4,6,14,17,20,26,29]
private noncomputable def box734 : List (Fin 33) := [5,10,14,17,18,22,29]
private noncomputable def box735 : List (Fin 33) := [4,10,14,18,20,22,28]
private noncomputable def box736 : List (Fin 33) := [2,8,16,18,20,26,29]
private noncomputable def box737 : List (Fin 33) := [2,5,10,19,22,28,31]
private noncomputable def box738 : List (Fin 33) := [4,8,13,18,19,25,28]
private noncomputable def box739 : List (Fin 33) := [4,5,13,17,20,25,31]
private noncomputable def leaf100 : SignCertificate.Tree 33 := .leaf [(231,box4),(231,box728),(33,box729),(33,box730),(99,box731),(66,box732),(33,box733),(66,box734),(33,box735),(33,box736),(99,box548),(33,box737),(66,box738),(33,box739)] [] 231
private theorem checked100 : leaf100.checkCount tally 6 906192 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 32 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box740 : List (Fin 33) := [2,5,7,12,17,24,31]
private noncomputable def pos101 := box740 :: pos99
private noncomputable def neg101 := box740 :: neg0
private noncomputable def mask101 := fullMask 1 box740 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box740 ||| a) eq99
private noncomputable def box741 : List (Fin 33) := [6,9,10,14,22,27,28]
private noncomputable def box742 : List (Fin 33) := [7,8,14,16,21,22,28]
private noncomputable def box743 : List (Fin 33) := [1,8,10,19,21,28,32]
private noncomputable def box744 : List (Fin 33) := [1,6,16,18,22,26,32]
private noncomputable def box745 : List (Fin 33) := [3,9,13,16,21,25,28]
private noncomputable def box746 : List (Fin 33) := [4,9,10,16,20,26,29]
private noncomputable def box747 : List (Fin 33) := [1,10,15,18,25,26,29]
private noncomputable def box748 : List (Fin 33) := [5,9,14,15,20,22,29]
private noncomputable def box749 : List (Fin 33) := [1,8,12,15,22,28,32]
private noncomputable def box750 : List (Fin 33) := [1,10,13,17,20,26,32]
private noncomputable def box751 : List (Fin 33) := [4,8,13,16,21,24,28]
private noncomputable def leaf102 : SignCertificate.Tree 33 := .leaf [(462,box4),(561,box740),(33,box741),(33,box742),(33,box743),(66,box744),(66,box745),(99,box746),(99,box747),(264,box748),(66,box749),(198,box750),(198,box751)] [] 462
private theorem checked102 : leaf102.checkCount tally 6 906192 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 32 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box752 : List (Fin 33) := [1,9,12,14,18,22,28]
private noncomputable def pos103 := box752 :: pos101
private noncomputable def neg103 := box752 :: neg0
private noncomputable def mask103 := fullMask 1 box752 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box752 ||| a) eq101
private noncomputable def box753 : List (Fin 33) := [2,8,15,16,23,25,29]
private noncomputable def box754 : List (Fin 33) := [2,8,14,17,21,24,30]
private noncomputable def box755 : List (Fin 33) := [4,6,10,14,20,25,32]
private noncomputable def box756 : List (Fin 33) := [5,6,8,17,22,26,31]
private noncomputable def box757 : List (Fin 33) := [4,7,13,16,17,26,31]
private noncomputable def box758 : List (Fin 33) := [2,7,12,16,20,25,32]
private noncomputable def box759 : List (Fin 33) := [5,7,8,15,20,26,32]
private noncomputable def box760 : List (Fin 33) := [2,8,10,17,21,26,31]
private noncomputable def box761 : List (Fin 33) := [5,6,12,16,21,25,29]
private noncomputable def box762 : List (Fin 33) := [2,6,10,16,21,29,31]
private noncomputable def box763 : List (Fin 33) := [5,7,10,16,21,25,29]
private noncomputable def box764 : List (Fin 33) := [4,7,8,15,23,25,32]
private noncomputable def box765 : List (Fin 33) := [4,6,8,14,24,26,32]
private noncomputable def box766 : List (Fin 33) := [4,6,13,16,19,24,31]
private noncomputable def box767 : List (Fin 33) := [2,5,12,17,24,26,31]
private noncomputable def box768 : List (Fin 33) := [4,6,12,17,21,25,29]
private noncomputable def box769 : List (Fin 33) := [4,5,10,17,20,25,32]
private noncomputable def leaf104 : SignCertificate.Tree 33 := .leaf [(33,box753),(165,box754),(1386,box4),(33,box755),(1650,box752),(165,box756),(198,box757),(231,box758),(462,box759),(132,box760),(33,box761),(396,box762),(330,box763),(165,box764),(264,box765),(165,box766),(165,box767),(330,box768),(231,box769)] [] 1386
private theorem checked104 : leaf104.checkCount tally 6 906192 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 32 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box770 : List (Fin 33) := [2,5,9,16,21,24,26]
private noncomputable def pos105 := box770 :: pos103
private noncomputable def neg105 := box770 :: neg0
private noncomputable def mask105 := fullMask 1 box770 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box770 ||| a) eq103
private noncomputable def box771 : List (Fin 33) := [1,8,10,16,22,28,32]
private noncomputable def box772 : List (Fin 33) := [5,7,10,15,20,22,32]
private noncomputable def box773 : List (Fin 33) := [5,7,13,14,18,24,31]
private noncomputable def box774 : List (Fin 33) := [4,7,11,13,17,27,32]
private noncomputable def box775 : List (Fin 33) := [4,7,8,15,20,28,31]
private noncomputable def box776 : List (Fin 33) := [7,8,13,15,17,25,29]
private noncomputable def box777 : List (Fin 33) := [4,8,12,14,20,25,29]
private noncomputable def box778 : List (Fin 33) := [1,11,15,18,20,25,31]
private noncomputable def box779 : List (Fin 33) := [1,6,12,15,25,30,31]
private noncomputable def box780 : List (Fin 33) := [1,7,12,15,21,29,32]
private noncomputable def box781 : List (Fin 33) := [4,9,13,15,18,22,31]
private noncomputable def box782 : List (Fin 33) := [6,10,12,14,17,22,31]
private noncomputable def box783 : List (Fin 33) := [1,7,12,18,19,29,32]
private noncomputable def box784 : List (Fin 33) := [1,6,14,17,20,28,32]
private noncomputable def box785 : List (Fin 33) := [6,8,12,15,18,27,28]
private noncomputable def box786 : List (Fin 33) := [4,6,10,13,18,28,32]
private noncomputable def box787 : List (Fin 33) := [5,7,10,13,18,28,31]
private noncomputable def leaf106 : SignCertificate.Tree 33 := .leaf [(5082,box4),(1254,box771),(99,box772),(5544,box770),(957,box773),(66,box774),(297,box775),(1221,box776),(2046,box777),(33,box778),(363,box779),(825,box780),(1980,box781),(462,box782),(990,box783),(1617,box784),(264,box785),(231,box786),(627,box787)] [] 5082
private theorem checked106 : leaf106.checkCount tally 6 906192 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 32 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box788 : List (Fin 33) := [2,5,8,12,15,26,32]
private noncomputable def pos107 := box788 :: pos105
private noncomputable def neg107 := box788 :: neg0
private noncomputable def mask107 := fullMask 1 box788 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box788 ||| a) eq105
private noncomputable def box789 : List (Fin 33) := [4,9,10,17,20,24,29]
private noncomputable def box790 : List (Fin 33) := [1,7,14,19,22,25,31]
private noncomputable def box791 : List (Fin 33) := [1,9,14,18,21,25,31]
private noncomputable def box792 : List (Fin 33) := [6,7,13,16,21,23,28]
private noncomputable def box793 : List (Fin 33) := [1,7,15,16,21,28,31]
private noncomputable def box794 : List (Fin 33) := [4,7,13,16,23,24,28]
private noncomputable def box795 : List (Fin 33) := [6,9,13,17,18,22,28]
private noncomputable def box796 : List (Fin 33) := [6,10,13,16,18,21,29]
private noncomputable def box797 : List (Fin 33) := [4,6,13,18,21,25,28]
private noncomputable def box798 : List (Fin 33) := [4,7,12,14,22,25,29]
private noncomputable def box799 : List (Fin 33) := [3,6,14,16,22,25,29]
private noncomputable def box800 : List (Fin 33) := [1,5,13,17,24,28,31]
private noncomputable def leaf108 : SignCertificate.Tree 33 := .leaf [(462,box4),(462,box788),(264,box789),(231,box790),(99,box791),(33,box792),(99,box793),(66,box794),(165,box795),(132,box796),(66,box797),(33,box798),(33,box799),(33,box800)] [] 462
private theorem checked108 : leaf108.checkCount tally 6 906192 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 32 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box801 : List (Fin 33) := [1,2,6,14,25,29,32]
private noncomputable def pos109 := box801 :: pos107
private noncomputable def neg109 := box801 :: neg0
private noncomputable def mask109 := fullMask 1 box801 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box801 ||| a) eq107
private noncomputable def box802 : List (Fin 33) := [5,8,10,15,17,24,31]
private noncomputable def box803 : List (Fin 33) := [7,9,12,16,20,21,28]
private noncomputable def box804 : List (Fin 33) := [4,10,12,18,21,25,26]
private noncomputable def box805 : List (Fin 33) := [5,9,13,16,21,24,26]
private noncomputable def box806 : List (Fin 33) := [5,9,15,16,18,22,28]
private noncomputable def box807 : List (Fin 33) := [6,8,12,18,20,24,26]
private noncomputable def box808 : List (Fin 33) := [4,9,13,15,17,22,31]
private noncomputable def box809 : List (Fin 33) := [4,8,10,17,20,26,28]
private noncomputable def box810 : List (Fin 33) := [4,7,11,16,20,22,31]
private noncomputable def box811 : List (Fin 33) := [4,8,13,18,21,22,28]
private noncomputable def box812 : List (Fin 33) := [7,10,12,15,18,22,28]
private noncomputable def box813 : List (Fin 33) := [7,10,13,16,18,24,26]
private noncomputable def box814 : List (Fin 33) := [5,8,13,17,18,20,31]
private noncomputable def box815 : List (Fin 33) := [6,9,15,17,18,21,28]
private noncomputable def box816 : List (Fin 33) := [4,8,12,15,20,21,31]
private noncomputable def leaf110 : SignCertificate.Tree 33 := .leaf [(1386,box801),(1386,box4),(495,box802),(264,box803),(99,box804),(594,box805),(132,box806),(165,box807),(231,box808),(297,box809),(396,box810),(264,box811),(363,box812),(132,box813),(165,box814),(66,box815),(99,box816)] [] 1386
private theorem checked110 : leaf110.checkCount tally 6 906192 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 32 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box817 : List (Fin 33) := [2,8,10,15,20,25,29]
private noncomputable def pos111 := box817 :: pos109
private noncomputable def neg111 := box817 :: neg0
private noncomputable def mask111 := fullMask 1 box817 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box817 ||| a) eq109
private noncomputable def box818 : List (Fin 33) := [4,6,13,14,18,24,31]
private noncomputable def box819 : List (Fin 33) := [5,7,13,16,18,24,28]
private noncomputable def box820 : List (Fin 33) := [1,4,12,17,22,28,32]
private noncomputable def box821 : List (Fin 33) := [4,7,9,14,17,26,32]
private noncomputable def box822 : List (Fin 33) := [1,7,11,18,22,26,31]
private noncomputable def box823 : List (Fin 33) := [1,7,13,18,20,26,31]
private noncomputable def box824 : List (Fin 33) := [4,7,10,14,18,24,31]
private noncomputable def box825 : List (Fin 33) := [5,7,11,14,18,22,31]
private noncomputable def box826 : List (Fin 33) := [1,8,13,16,21,26,31]
private noncomputable def box827 : List (Fin 33) := [1,6,14,16,22,25,32]
private noncomputable def box828 : List (Fin 33) := [5,6,9,15,22,26,29]
private noncomputable def box829 : List (Fin 33) := [1,6,13,17,20,26,32]
private noncomputable def box830 : List (Fin 33) := [2,5,12,17,21,26,31]
private noncomputable def box831 : List (Fin 33) := [4,5,9,18,20,25,31]
private noncomputable def box832 : List (Fin 33) := [4,6,9,14,20,24,32]
private noncomputable def box833 : List (Fin 33) := [2,6,9,17,20,26,32]
private noncomputable def box834 : List (Fin 33) := [5,9,11,17,18,21,29]
private noncomputable def box835 : List (Fin 33) := [4,9,15,17,20,22,26]
private noncomputable def box836 : List (Fin 33) := [6,9,12,14,17,24,28]
private noncomputable def box837 : List (Fin 33) := [4,6,12,15,21,26,28]
private noncomputable def box838 : List (Fin 33) := [4,6,9,16,19,25,31]
private noncomputable def leaf112 : SignCertificate.Tree 33 := .leaf [(2541,box4),(33,box818),(1122,box819),(2178,box817),(924,box820),(99,box821),(66,box822),(33,box823),(363,box824),(858,box825),(825,box826),(165,box827),(330,box828),(528,box829),(165,box830),(33,box831),(627,box832),(198,box833),(33,box834),(198,box835),(396,box836),(99,box837),(165,box838)] [] 2541
private theorem checked112 : leaf112.checkCount tally 6 906192 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 32 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box839 : List (Fin 33) := [2,3,10,18,23,28,30]
private noncomputable def box840 : List (Fin 33) := [2,3,9,18,20,28,32]
private noncomputable def box841 : List (Fin 33) := [2,4,6,20,25,29,30]
private noncomputable def box842 : List (Fin 33) := [0,6,17,19,25,26,29]
private noncomputable def box843 : List (Fin 33) := [1,9,11,17,21,27,29]
private noncomputable def box844 : List (Fin 33) := [0,5,14,21,25,28,29]
private noncomputable def box845 : List (Fin 33) := [1,9,13,18,22,26,27]
private noncomputable def box846 : List (Fin 33) := [1,9,15,17,22,24,28]
private noncomputable def box847 : List (Fin 33) := [1,9,12,20,23,25,27]
private noncomputable def box848 : List (Fin 33) := [9,12,13,15,19,20,23]
private noncomputable def box849 : List (Fin 33) := [6,11,13,15,20,21,23]
private noncomputable def box850 : List (Fin 33) := [1,5,8,12,26,29,32]
private noncomputable def box851 : List (Fin 33) := [4,6,8,13,15,29,32]
private noncomputable def box852 : List (Fin 33) := [1,6,8,13,24,30,31]
private noncomputable def box853 : List (Fin 33) := [4,5,11,14,17,25,31]
private noncomputable def box854 : List (Fin 33) := [5,7,12,13,16,21,31]
private noncomputable def box855 : List (Fin 33) := [5,7,12,16,18,22,27]
private noncomputable def box856 : List (Fin 33) := [5,9,12,14,17,22,27]
private noncomputable def box857 : List (Fin 33) := [5,7,10,15,17,20,31]
private noncomputable def box858 : List (Fin 33) := [5,7,10,14,17,22,30]
private noncomputable def box859 : List (Fin 33) := [5,7,12,14,16,20,31]
private noncomputable def box860 : List (Fin 33) := [0,3,10,18,24,30,32]
private noncomputable def box861 : List (Fin 33) := [0,4,9,19,24,28,32]
private noncomputable def box862 : List (Fin 33) := [0,3,10,19,24,29,32]
private noncomputable def box863 : List (Fin 33) := [2,4,8,19,24,25,31]
private noncomputable def box864 : List (Fin 33) := [2,7,8,18,20,26,31]
private noncomputable def box865 : List (Fin 33) := [4,8,11,16,19,24,26]
private noncomputable def box866 : List (Fin 33) := [2,4,10,16,20,26,32]
private noncomputable def box867 : List (Fin 33) := [2,7,15,17,24,25,26]
private noncomputable def box868 : List (Fin 33) := [2,8,14,18,21,25,26]
private noncomputable def leaf113 : SignCertificate.Tree 33 := .leaf [(199287,box839),(19074,box840),(39534,box841),(1980,box842),(76923,box843),(176088,box844),(142692,box845),(340494,box846),(73920,box847),(32538,box848),(153450,box849),(115698,box850),(192654,box851),(25509,box852),(124047,box853),(228393,box854),(116358,box855),(49302,box856),(42042,box857),(126390,box858),(159027,box859),(68475,box860),(40293,box861),(172359,box862),(316041,box4),(107250,box863),(88968,box864),(104775,box865),(166683,box866),(14058,box867),(140382,box868)] [] 775236
private theorem checked113 : leaf113.checkCount tally 6 906192 mask111 pos111 neg0 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 32 6 pos111 neg0 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf113 thresholdOK eq111 checked113
private theorem ok111 : SignCertificate.Excludes 32 6 pos109 neg0 := SignCertificate.splitExcludes box817 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 32 6 pos107 neg0 := SignCertificate.splitExcludes box801 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 32 6 pos105 neg0 := SignCertificate.splitExcludes box788 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 32 6 pos103 neg0 := SignCertificate.splitExcludes box770 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 32 6 pos101 neg0 := SignCertificate.splitExcludes box752 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 32 6 pos99 neg0 := SignCertificate.splitExcludes box740 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 32 6 pos97 neg0 := SignCertificate.splitExcludes box728 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 32 6 pos95 neg0 := SignCertificate.splitExcludes box717 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 32 6 pos93 neg0 := SignCertificate.splitExcludes box698 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 32 6 pos91 neg0 := SignCertificate.splitExcludes box683 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 32 6 pos89 neg0 := SignCertificate.splitExcludes box665 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 32 6 pos87 neg0 := SignCertificate.splitExcludes box657 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 32 6 pos85 neg0 := SignCertificate.splitExcludes box641 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 32 6 pos57 neg0 := SignCertificate.splitExcludes box631 (by decide) ok87 ok86
private theorem ok57 : SignCertificate.Excludes 32 6 pos55 neg0 := SignCertificate.splitExcludes box412 (by decide) ok85 ok58
private theorem ok55 : SignCertificate.Excludes 32 6 pos53 neg0 := SignCertificate.splitExcludes box398 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 32 6 pos9 neg0 := SignCertificate.splitExcludes box386 (by decide) ok55 ok54
private theorem ok9 : SignCertificate.Excludes 32 6 pos7 neg0 := SignCertificate.splitExcludes box35 (by decide) ok53 ok10
private theorem ok7 : SignCertificate.Excludes 32 6 pos5 neg0 := SignCertificate.splitExcludes box28 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 32 6 pos3 neg0 := SignCertificate.splitExcludes box20 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 32 6 pos1 neg0 := SignCertificate.splitExcludes box14 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 32 6 seedPos neg0 := SignCertificate.splitExcludes box5 (by decide) ok3 ok2
private noncomputable def box869 : List (Fin 33) := [0,5,10,14,22,27,31]
private noncomputable def pos114 := box869 :: pos0
private noncomputable def neg114 := box869 :: seedNeg
private noncomputable def mask114 := fullMask 1 box869 ||| mask0
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box869 ||| a) eq0
private noncomputable def box870 : List (Fin 33) := [1,6,9,15,20,24,28]
private noncomputable def pos115 := box870 :: pos0
private noncomputable def neg115 := box870 :: neg114
private noncomputable def mask115 := fullMask 1 box870 ||| mask0
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box870 ||| a) eq0
private noncomputable def box871 : List (Fin 33) := [4,7,8,16,25,26,32]
private noncomputable def box872 : List (Fin 33) := [4,10,12,17,18,26,30]
private noncomputable def box873 : List (Fin 33) := [3,9,12,17,19,23,32]
private noncomputable def box874 : List (Fin 33) := [3,4,13,17,22,30,32]
private noncomputable def box875 : List (Fin 33) := [4,7,13,16,19,23,32]
private noncomputable def box876 : List (Fin 33) := [3,6,13,17,19,25,32]
private noncomputable def box877 : List (Fin 33) := [3,8,15,17,19,26,30]
private noncomputable def leaf116 : SignCertificate.Tree 33 := .leaf [(693,box869),(1551,box870),(33,box871),(231,box872),(99,box873),(198,box874),(231,box875),(132,box876),(99,box877)] [] 693
private theorem checked116 : leaf116.checkCount tally 6 906192 mask0 pos0 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 32 6 pos0 neg115 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf116 thresholdOK eq0 checked116
private noncomputable def box878 : List (Fin 33) := [1,2,7,11,16,26,32]
private noncomputable def pos117 := box878 :: pos115
private noncomputable def neg117 := box878 :: neg114
private noncomputable def mask117 := fullMask 1 box878 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box878 ||| a) eq115
private noncomputable def box879 : List (Fin 33) := [3,6,12,19,22,27,30]
private noncomputable def box880 : List (Fin 33) := [4,8,12,18,20,24,30]
private noncomputable def box881 : List (Fin 33) := [3,10,14,19,20,25,29]
private noncomputable def box882 : List (Fin 33) := [3,9,15,20,24,25,28]
private noncomputable def box883 : List (Fin 33) := [6,11,13,18,21,23,28]
private noncomputable def box884 : List (Fin 33) := [4,9,14,19,21,23,29]
private noncomputable def box885 : List (Fin 33) := [3,9,14,18,19,25,30]
private noncomputable def box886 : List (Fin 33) := [6,8,13,17,19,23,30]
private noncomputable def box887 : List (Fin 33) := [4,9,13,17,21,24,29]
private noncomputable def box888 : List (Fin 33) := [3,7,15,19,23,25,29]
private noncomputable def box889 : List (Fin 33) := [6,8,14,18,20,25,28]
private noncomputable def box890 : List (Fin 33) := [3,8,12,16,20,27,30]
private noncomputable def box891 : List (Fin 33) := [3,6,16,19,22,25,30]
private noncomputable def leaf118 : SignCertificate.Tree 33 := .leaf [(33,box879),(231,box869),(231,box878),(66,box880),(33,box881),(33,box882),(66,box883),(33,box884),(33,box885),(33,box886),(132,box887),(33,box888),(66,box889),(33,box890),(33,box891)] [] 231
private theorem checked118 : leaf118.checkCount tally 6 906192 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 32 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box892 : List (Fin 33) := [3,6,8,13,17,21,26]
private noncomputable def pos119 := box892 :: pos117
private noncomputable def neg119 := box892 :: neg114
private noncomputable def mask119 := fullMask 1 box892 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box892 ||| a) eq117
private noncomputable def box893 : List (Fin 33) := [2,4,12,20,25,28,32]
private noncomputable def box894 : List (Fin 33) := [2,4,14,17,24,29,32]
private noncomputable def box895 : List (Fin 33) := [2,11,12,19,24,25,30]
private noncomputable def box896 : List (Fin 33) := [2,9,13,19,20,28,30]
private noncomputable def box897 : List (Fin 33) := [1,10,16,20,25,29,30]
private noncomputable def box898 : List (Fin 33) := [1,11,15,19,24,25,32]
private noncomputable def box899 : List (Fin 33) := [1,10,15,18,20,29,32]
private noncomputable def box900 : List (Fin 33) := [2,9,17,20,23,24,30]
private noncomputable def leaf120 : SignCertificate.Tree 33 := .leaf [(297,box869),(396,box892),(33,box893),(33,box894),(99,box895),(33,box896),(66,box897),(33,box898),(66,box899),(33,box900)] [] 231
private theorem checked120 : leaf120.checkCount tally 6 906192 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 32 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box901 : List (Fin 33) := [2,8,11,15,17,19,24]
private noncomputable def pos121 := box901 :: pos119
private noncomputable def neg121 := box901 :: neg114
private noncomputable def mask121 := fullMask 1 box901 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box901 ||| a) eq119
private noncomputable def box902 : List (Fin 33) := [4,7,11,13,25,29,30]
private noncomputable def box903 : List (Fin 33) := [3,4,9,20,25,29,32]
private noncomputable def box904 : List (Fin 33) := [4,7,13,18,21,25,29]
private noncomputable def box905 : List (Fin 33) := [1,7,19,23,25,28,30]
private noncomputable def box906 : List (Fin 33) := [4,6,9,18,24,29,30]
private noncomputable def box907 : List (Fin 33) := [3,7,13,18,21,25,30]
private noncomputable def leaf122 : SignCertificate.Tree 33 := .leaf [(396,box869),(330,box901),(33,box902),(66,box903),(66,box904),(66,box905),(66,box906),(66,box907)] [] 231
private theorem checked122 : leaf122.checkCount tally 6 906192 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 32 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box908 : List (Fin 33) := [1,6,9,12,18,23,30]
private noncomputable def pos123 := box908 :: pos121
private noncomputable def neg123 := box908 :: neg114
private noncomputable def mask123 := fullMask 1 box908 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box908 ||| a) eq121
private noncomputable def box909 : List (Fin 33) := [3,12,16,17,21,26,28]
private noncomputable def box910 : List (Fin 33) := [4,8,15,16,20,25,29]
private noncomputable def box911 : List (Fin 33) := [2,4,11,19,25,28,32]
private noncomputable def box912 : List (Fin 33) := [3,7,16,21,24,26,28]
private noncomputable def box913 : List (Fin 33) := [3,8,15,18,20,26,29]
private noncomputable def leaf124 : SignCertificate.Tree 33 := .leaf [(231,box869),(99,box909),(396,box908),(165,box910),(66,box911),(66,box912),(66,box913)] [] 231
private theorem checked124 : leaf124.checkCount tally 6 906192 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 32 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box914 : List (Fin 33) := [1,6,12,16,19,24,26]
private noncomputable def pos125 := box914 :: pos123
private noncomputable def neg125 := box914 :: neg114
private noncomputable def mask125 := fullMask 1 box914 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box914 ||| a) eq123
private noncomputable def box915 : List (Fin 33) := [3,8,11,18,20,23,32]
private noncomputable def box916 : List (Fin 33) := [4,8,12,14,20,23,32]
private noncomputable def box917 : List (Fin 33) := [4,8,9,14,21,28,31]
private noncomputable def box918 : List (Fin 33) := [4,7,9,15,18,29,32]
private noncomputable def box919 : List (Fin 33) := [3,9,13,15,22,25,30]
private noncomputable def box920 : List (Fin 33) := [3,9,11,15,23,26,30]
private noncomputable def box921 : List (Fin 33) := [4,8,9,17,21,28,30]
private noncomputable def box922 : List (Fin 33) := [4,7,10,17,23,28,29]
private noncomputable def box923 : List (Fin 33) := [3,4,11,17,21,30,32]
private noncomputable def box924 : List (Fin 33) := [3,4,9,19,23,30,32]
private noncomputable def leaf126 : SignCertificate.Tree 33 := .leaf [(726,box869),(1353,box914),(198,box915),(99,box916),(33,box917),(132,box918),(33,box919),(264,box920),(198,box921),(33,box922),(165,box923),(33,box924)] [] 693
private theorem checked126 : leaf126.checkCount tally 6 906192 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 32 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box925 : List (Fin 33) := [2,4,7,13,17,25,29]
private noncomputable def pos127 := box925 :: pos125
private noncomputable def neg127 := box925 :: neg114
private noncomputable def mask127 : Nat := unionDigits% 33 1 1 seedMask [0,3,11,19,23,27,30] [1,6,9,15,20,24,28] [1,2,7,11,16,26,32] [3,6,8,13,17,21,26] [2,8,11,15,17,19,24] [1,6,9,12,18,23,30] [1,6,12,16,19,24,26] [2,4,7,13,17,25,29]
private theorem cached127 : fullMask 1 box925 ||| mask125 = mask127 := by decide +kernel
private theorem eq127 : fullUnion 1 pos127 = mask127 := (congrArg (fun a => fullMask 1 box925 ||| a) eq125).trans cached127
private noncomputable def box926 : List (Fin 33) := [1,11,17,20,24,26,30]
private noncomputable def box927 : List (Fin 33) := [1,9,14,16,24,26,32]
private noncomputable def box928 : List (Fin 33) := [1,12,16,19,23,24,32]
private noncomputable def box929 : List (Fin 33) := [6,9,14,16,20,24,28]
private noncomputable def box930 : List (Fin 33) := [7,9,13,18,20,23,28]
private noncomputable def box931 : List (Fin 33) := [6,9,12,20,21,23,28]
private noncomputable def box932 : List (Fin 33) := [3,9,12,18,21,24,30]
private noncomputable def box933 : List (Fin 33) := [1,9,14,19,20,27,32]
private noncomputable def box934 : List (Fin 33) := [1,11,12,19,20,28,32]
private noncomputable def box935 : List (Fin 33) := [8,11,16,19,21,23,26]
private noncomputable def leaf128 : SignCertificate.Tree 33 := .leaf [(1089,box869),(1386,box925),(99,box926),(66,box927),(198,box928),(198,box929),(66,box930),(99,box931),(99,box915),(363,box932),(132,box933),(264,box934),(297,box935)] [] 924
private theorem checked128 : leaf128.checkCount tally 6 906192 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 32 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box936 : List (Fin 33) := [1,7,12,15,18,23,28]
private noncomputable def pos129 := box936 :: pos127
private noncomputable def neg129 := box936 :: neg114
private noncomputable def mask129 := fullMask 1 box936 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box936 ||| a) eq127
private noncomputable def box937 : List (Fin 33) := [3,4,11,15,24,29,32]
private noncomputable def box938 : List (Fin 33) := [2,6,10,17,23,26,32]
private noncomputable def box939 : List (Fin 33) := [4,6,13,20,21,26,29]
private noncomputable def box940 : List (Fin 33) := [4,9,10,18,20,25,30]
private noncomputable def box941 : List (Fin 33) := [3,8,11,19,21,25,30]
private noncomputable def leaf130 : SignCertificate.Tree 33 := .leaf [(66,box937),(33,box938),(231,box869),(66,box939),(99,box940),(33,box941),(429,box936),(132,box493)] [] 231
private theorem checked130 : leaf130.checkCount tally 6 906192 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 32 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box942 : List (Fin 33) := [1,4,9,11,16,20,32]
private noncomputable def pos131 := box942 :: pos129
private noncomputable def neg131 := box942 :: neg114
private noncomputable def mask131 := fullMask 1 box942 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box942 ||| a) eq129
private noncomputable def box943 : List (Fin 33) := [3,7,15,18,20,25,30]
private noncomputable def box944 : List (Fin 33) := [6,8,12,17,18,24,30]
private noncomputable def box945 : List (Fin 33) := [3,10,14,17,21,24,29]
private noncomputable def box946 : List (Fin 33) := [6,7,13,19,21,23,29]
private noncomputable def box947 : List (Fin 33) := [2,8,13,20,23,25,30]
private noncomputable def box948 : List (Fin 33) := [2,10,13,18,23,26,29]
private noncomputable def box949 : List (Fin 33) := [5,6,13,18,19,26,30]
private noncomputable def box950 : List (Fin 33) := [2,11,17,19,21,25,29]
private noncomputable def box951 : List (Fin 33) := [5,7,15,17,21,25,28]
private noncomputable def box952 : List (Fin 33) := [2,7,15,17,21,28,30]
private noncomputable def box953 : List (Fin 33) := [3,9,13,19,24,25,28]
private noncomputable def box954 : List (Fin 33) := [3,8,13,17,23,25,29]
private noncomputable def box955 : List (Fin 33) := [3,6,12,18,24,28,29]
private noncomputable def box956 : List (Fin 33) := [2,13,15,18,21,24,30]
private noncomputable def box957 : List (Fin 33) := [2,7,14,18,23,26,30]
private noncomputable def box958 : List (Fin 33) := [6,8,12,15,19,24,30]
private noncomputable def box959 : List (Fin 33) := [2,10,12,19,21,26,30]
private noncomputable def box960 : List (Fin 33) := [3,8,13,19,24,26,28]
private noncomputable def leaf132 : SignCertificate.Tree 33 := .leaf [(9933,box869),(363,box943),(1287,box944),(9933,box942),(132,box945),(1485,box946),(1023,box947),(330,box948),(99,box949),(2475,box950),(3168,box951),(99,box952),(132,box953),(2772,box954),(2739,box955),(297,box956),(4818,box957),(1056,box958),(891,box959),(3795,box960)] [] 9933
private theorem checked132 : leaf132.checkCount tally 6 906192 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 32 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box961 : List (Fin 33) := [0,5,13,17,24,25,30]
private noncomputable def pos133 := box961 :: pos131
private noncomputable def neg133 := box961 :: neg114
private noncomputable def mask133 := fullMask 1 box961 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box961 ||| a) eq131
private noncomputable def box962 : List (Fin 33) := [2,4,8,15,19,26,28]
private noncomputable def pos134 := box962 :: pos131
private noncomputable def neg134 := box962 :: neg133
private noncomputable def mask134 := fullMask 1 box962 ||| mask131
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box962 ||| a) eq131
private noncomputable def box963 : List (Fin 33) := [7,9,11,16,21,23,29]
private noncomputable def box964 : List (Fin 33) := [6,10,12,16,21,22,29]
private noncomputable def box965 : List (Fin 33) := [6,10,12,15,20,23,29]
private noncomputable def box966 : List (Fin 33) := [1,11,14,18,21,25,32]
private noncomputable def box967 : List (Fin 33) := [3,9,12,16,19,23,32]
private noncomputable def box968 : List (Fin 33) := [3,6,12,18,20,24,32]
private noncomputable def box969 : List (Fin 33) := [3,10,12,14,21,23,32]
private noncomputable def box970 : List (Fin 33) := [1,7,11,18,21,30,32]
private noncomputable def box971 : List (Fin 33) := [5,11,13,17,18,21,31]
private noncomputable def leaf135 : SignCertificate.Tree 33 := .leaf [(198,box869),(198,box961),(297,box962),(66,box963),(33,box964),(33,box965),(33,box966),(99,box967),(33,box968),(33,box969),(33,box970),(33,box971)] [] 231
private theorem checked135 : leaf135.checkCount tally 6 906192 mask131 pos131 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 32 6 pos131 neg134 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf135 thresholdOK eq131 checked135
private noncomputable def box972 : List (Fin 33) := [1,3,7,11,21,24,32]
private noncomputable def pos136 := box972 :: pos134
private noncomputable def neg136 := box972 :: neg133
private noncomputable def mask136 := fullMask 1 box972 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box972 ||| a) eq134
private noncomputable def box973 : List (Fin 33) := [2,12,14,18,20,28,29]
private noncomputable def box974 : List (Fin 33) := [5,8,14,16,20,23,29]
private noncomputable def box975 : List (Fin 33) := [4,9,12,16,20,23,30]
private noncomputable def box976 : List (Fin 33) := [4,11,13,16,20,25,28]
private noncomputable def box977 : List (Fin 33) := [4,9,15,17,19,26,28]
private noncomputable def box978 : List (Fin 33) := [4,8,13,18,20,26,28]
private noncomputable def box979 : List (Fin 33) := [6,8,13,16,18,25,29]
private noncomputable def box980 : List (Fin 33) := [2,10,14,17,20,26,30]
private noncomputable def box981 : List (Fin 33) := [2,8,16,18,23,26,29]
private noncomputable def box982 : List (Fin 33) := [4,8,14,17,19,23,30]
private noncomputable def box983 : List (Fin 33) := [2,9,13,18,20,27,30]
private noncomputable def box984 : List (Fin 33) := [4,9,14,15,19,26,29]
private noncomputable def box985 : List (Fin 33) := [5,12,13,18,19,23,28]
private noncomputable def box986 : List (Fin 33) := [5,9,13,17,19,23,29]
private noncomputable def box987 : List (Fin 33) := [6,9,12,18,20,23,28]
private noncomputable def box988 : List (Fin 33) := [5,8,12,16,19,25,29]
private noncomputable def leaf137 : SignCertificate.Tree 33 := .leaf [(264,box973),(1617,box869),(1617,box972),(33,box974),(429,box975),(99,box976),(462,box977),(231,box978),(231,box979),(231,box980),(462,box961),(462,box981),(297,box982),(198,box983),(132,box227),(99,box984),(99,box985),(165,box986),(132,box987),(363,box988)] [] 1617
private theorem checked137 : leaf137.checkCount tally 6 906192 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 32 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box989 : List (Fin 33) := [3,9,11,15,16,19,23]
private noncomputable def pos138 := box989 :: pos136
private noncomputable def neg138 := box989 :: neg133
private noncomputable def mask138 := fullMask 1 box989 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box989 ||| a) eq136
private noncomputable def box990 : List (Fin 33) := [2,6,8,20,25,27,32]
private noncomputable def box991 : List (Fin 33) := [2,8,14,17,20,28,30]
private noncomputable def box992 : List (Fin 33) := [1,8,12,18,20,29,32]
private noncomputable def box993 : List (Fin 33) := [1,4,13,20,24,29,32]
private noncomputable def box994 : List (Fin 33) := [2,4,12,20,26,28,31]
private noncomputable def box995 : List (Fin 33) := [2,4,12,18,21,30,32]
private noncomputable def box996 : List (Fin 33) := [4,7,12,17,21,25,29]
private noncomputable def box997 : List (Fin 33) := [2,8,13,19,22,28,29]
private noncomputable def leaf139 : SignCertificate.Tree 33 := .leaf [(429,box869),(495,box989),(297,box990),(66,box991),(363,box961),(66,box992),(66,box993),(33,box994),(33,box995),(297,box996),(33,box997)] [] 462
private theorem checked139 : leaf139.checkCount tally 6 906192 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 32 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box998 : List (Fin 33) := [2,3,9,15,19,21,32]
private noncomputable def pos140 := box998 :: pos138
private noncomputable def neg140 := box998 :: neg133
private noncomputable def mask140 := fullMask 1 box998 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box998 ||| a) eq138
private noncomputable def box999 : List (Fin 33) := [1,6,15,20,23,27,31]
private noncomputable def box1000 : List (Fin 33) := [1,6,17,22,24,28,30]
private noncomputable def box1001 : List (Fin 33) := [6,8,12,16,18,26,29]
private noncomputable def box1002 : List (Fin 33) := [7,8,14,18,23,25,26]
private noncomputable def box1003 : List (Fin 33) := [6,7,11,16,23,27,28]
private noncomputable def box1004 : List (Fin 33) := [4,8,11,18,20,25,29]
private noncomputable def box1005 : List (Fin 33) := [4,8,12,17,19,26,29]
private noncomputable def box1006 : List (Fin 33) := [4,7,10,16,22,28,29]
private noncomputable def box1007 : List (Fin 33) := [4,9,12,17,21,23,29]
private noncomputable def box1008 : List (Fin 33) := [7,10,12,16,20,23,28]
private noncomputable def box1009 : List (Fin 33) := [4,8,12,18,21,25,28]
private noncomputable def box1010 : List (Fin 33) := [4,8,13,15,23,27,28]
private noncomputable def box1011 : List (Fin 33) := [7,11,14,16,18,23,28]
private noncomputable def leaf141 : SignCertificate.Tree 33 := .leaf [(4389,box998),(264,box999),(99,box1000),(4125,box869),(924,box1001),(198,box1002),(165,box1003),(4290,box961),(1518,box1004),(825,box1005),(1089,box1006),(33,box1007),(1782,box1008),(825,box1009),(99,box1010),(66,box1011)] [] 4389
private theorem checked141 : leaf141.checkCount tally 6 906192 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 32 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box1012 : List (Fin 33) := [4,7,9,11,15,19,29]
private noncomputable def pos142 := box1012 :: pos140
private noncomputable def neg142 := box1012 :: neg133
private noncomputable def mask142 := fullMask 1 box1012 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box1012 ||| a) eq140
private noncomputable def box1013 : List (Fin 33) := [2,3,16,21,24,28,32]
private noncomputable def box1014 : List (Fin 33) := [3,8,12,16,19,23,32]
private noncomputable def box1015 : List (Fin 33) := [2,8,13,18,21,23,32]
private noncomputable def box1016 : List (Fin 33) := [3,12,15,18,19,26,28]
private noncomputable def box1017 : List (Fin 33) := [2,11,16,19,21,26,28]
private noncomputable def box1018 : List (Fin 33) := [1,8,12,18,22,26,32]
private noncomputable def box1019 : List (Fin 33) := [3,6,16,20,23,26,28]
private noncomputable def box1020 : List (Fin 33) := [3,7,12,17,20,26,30]
private noncomputable def box1021 : List (Fin 33) := [3,8,12,20,22,26,28]
private noncomputable def leaf143 : SignCertificate.Tree 33 := .leaf [(231,box1012),(66,box1013),(231,box869),(198,box961),(33,box1014),(99,box1015),(33,box1016),(66,box1017),(33,box1018),(33,box1019),(33,box1020),(33,box1021)] [] 231
private theorem checked143 : leaf143.checkCount tally 6 906192 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 32 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box1022 : List (Fin 33) := [1,3,6,12,16,29,32]
private noncomputable def pos144 := box1022 :: pos142
private noncomputable def neg144 := box1022 :: neg133
private noncomputable def mask144 : Nat := unionDigits% 33 1 1 mask127 [1,7,12,15,18,23,28] [1,4,9,11,16,20,32] [2,4,8,15,19,26,28] [1,3,7,11,21,24,32] [3,9,11,15,16,19,23] [2,3,9,15,19,21,32] [4,7,9,11,15,19,29] [1,3,6,12,16,29,32]
private theorem cached144 : fullMask 1 box1022 ||| mask142 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box1022 ||| a) eq142).trans cached144
private noncomputable def box1023 : List (Fin 33) := [2,9,13,18,20,25,30]
private noncomputable def box1024 : List (Fin 33) := [4,10,15,19,21,24,26]
private noncomputable def box1025 : List (Fin 33) := [6,8,11,20,21,23,28]
private noncomputable def box1026 : List (Fin 33) := [7,9,11,17,21,24,27]
private noncomputable def box1027 : List (Fin 33) := [2,8,13,18,21,25,30]
private noncomputable def box1028 : List (Fin 33) := [2,7,13,17,22,26,30]
private noncomputable def box1029 : List (Fin 33) := [8,11,14,17,19,23,26]
private noncomputable def box1030 : List (Fin 33) := [4,8,16,20,23,25,26]
private noncomputable def box1031 : List (Fin 33) := [4,8,15,18,20,26,27]
private noncomputable def box1032 : List (Fin 33) := [4,7,11,20,23,25,28]
private noncomputable def box1033 : List (Fin 33) := [4,8,11,16,23,26,28]
private noncomputable def box1034 : List (Fin 33) := [4,9,15,17,19,24,28]
private noncomputable def box1035 : List (Fin 33) := [2,9,12,19,23,24,30]
private noncomputable def box1036 : List (Fin 33) := [2,9,11,18,20,25,31]
private noncomputable def box1037 : List (Fin 33) := [6,11,15,18,19,23,26]
private noncomputable def box1038 : List (Fin 33) := [2,7,9,19,24,26,31]
private noncomputable def box1039 : List (Fin 33) := [8,9,13,18,21,23,26]
private noncomputable def leaf145 : SignCertificate.Tree 33 := .leaf [(1221,box1023),(3135,box869),(3465,box1022),(891,box1024),(1353,box1025),(33,box1026),(891,box1027),(528,box1028),(165,box1029),(165,box1030),(297,box1031),(297,box1032),(297,box1033),(1518,box1034),(759,box961),(66,box1035),(132,box1036),(627,box1037),(198,box1038),(297,box1039)] [] 3465
private theorem checked145 : leaf145.checkCount tally 6 906192 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 32 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box1040 : List (Fin 33) := [4,7,9,15,18,19,28]
private noncomputable def pos146 := box1040 :: pos144
private noncomputable def neg146 := box1040 :: neg133
private noncomputable def mask146 := fullMask 1 box1040 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box1040 ||| a) eq144
private noncomputable def box1041 : List (Fin 33) := [2,3,12,19,25,29,32]
private noncomputable def box1042 : List (Fin 33) := [2,8,12,19,22,26,29]
private noncomputable def box1043 : List (Fin 33) := [3,9,12,16,20,26,29]
private noncomputable def box1044 : List (Fin 33) := [3,11,13,17,20,23,29]
private noncomputable def box1045 : List (Fin 33) := [1,8,11,20,21,26,32]
private noncomputable def box1046 : List (Fin 33) := [2,6,12,16,21,25,32]
private noncomputable def box1047 : List (Fin 33) := [3,8,11,16,22,24,30]
private noncomputable def box1048 : List (Fin 33) := [2,3,14,20,23,29,32]
private noncomputable def leaf147 : SignCertificate.Tree 33 := .leaf [(231,box1040),(165,box961),(231,box869),(33,box1041),(66,box1042),(33,box1043),(66,box1044),(66,box1045),(99,box1046),(66,box1047),(33,box1048)] [] 231
private theorem checked147 : leaf147.checkCount tally 6 906192 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 32 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box1049 : List (Fin 33) := [2,6,7,12,19,21,31]
private noncomputable def pos148 := box1049 :: pos146
private noncomputable def neg148 := box1049 :: neg133
private noncomputable def mask148 := fullMask 1 box1049 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box1049 ||| a) eq146
private noncomputable def box1050 : List (Fin 33) := [4,7,13,15,18,26,30]
private noncomputable def box1051 : List (Fin 33) := [1,4,14,18,23,28,32]
private noncomputable def box1052 : List (Fin 33) := [3,7,11,16,22,27,29]
private noncomputable def box1053 : List (Fin 33) := [4,9,11,16,22,25,28]
private noncomputable def box1054 : List (Fin 33) := [3,11,14,16,22,25,27]
private noncomputable def box1055 : List (Fin 33) := [3,9,14,16,20,27,28]
private noncomputable def box1056 : List (Fin 33) := [3,10,11,17,20,25,29]
private noncomputable def box1057 : List (Fin 33) := [1,9,15,18,23,27,29]
private noncomputable def box1058 : List (Fin 33) := [3,10,13,16,20,24,29]
private noncomputable def box1059 : List (Fin 33) := [4,10,12,15,18,26,29]
private noncomputable def box1060 : List (Fin 33) := [1,11,14,16,24,26,30]
private noncomputable def leaf149 : SignCertificate.Tree 33 := .leaf [(66,box1050),(858,box1049),(198,box1051),(330,box869),(594,box961),(33,box1052),(66,box669),(297,box1053),(66,box1054),(33,box281),(99,box1055),(264,box1056),(231,box1057),(66,box1058),(33,box1059),(33,box1060)] [] 693
private theorem checked149 : leaf149.checkCount tally 6 906192 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 32 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box1061 : List (Fin 33) := [4,7,11,15,16,21,26]
private noncomputable def pos150 := box1061 :: pos148
private noncomputable def neg150 := box1061 :: neg133
private noncomputable def mask150 := fullMask 1 box1061 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box1061 ||| a) eq148
private noncomputable def box1062 : List (Fin 33) := [1,6,11,15,23,28,32]
private noncomputable def box1063 : List (Fin 33) := [2,3,13,18,25,28,32]
private noncomputable def box1064 : List (Fin 33) := [2,3,12,17,26,29,32]
private noncomputable def box1065 : List (Fin 33) := [1,3,12,21,27,29,32]
private noncomputable def box1066 : List (Fin 33) := [1,3,16,20,23,30,32]
private noncomputable def box1067 : List (Fin 33) := [1,8,10,18,20,28,32]
private noncomputable def box1068 : List (Fin 33) := [2,8,9,17,19,28,32]
private noncomputable def box1069 : List (Fin 33) := [3,8,10,18,20,28,29]
private noncomputable def box1070 : List (Fin 33) := [3,8,9,17,23,28,29]
private noncomputable def box1071 : List (Fin 33) := [3,7,9,18,23,28,29]
private noncomputable def box1072 : List (Fin 33) := [3,9,12,18,19,25,29]
private noncomputable def box1073 : List (Fin 33) := [2,9,18,19,20,24,29]
private noncomputable def box1074 : List (Fin 33) := [2,8,12,18,20,23,32]
private noncomputable def box1075 : List (Fin 33) := [2,5,12,17,23,28,30]
private noncomputable def box1076 : List (Fin 33) := [3,6,8,20,23,28,30]
private noncomputable def box1077 : List (Fin 33) := [2,6,9,20,23,29,30]
private noncomputable def box1078 : List (Fin 33) := [1,4,11,20,24,28,32]
private noncomputable def box1079 : List (Fin 33) := [3,9,13,18,19,24,29]
private noncomputable def leaf151 : SignCertificate.Tree 33 := .leaf [(66,box1062),(1782,box1061),(1848,box869),(1221,box961),(264,box1063),(66,box1064),(66,box1065),(66,box1066),(363,box1067),(198,box1068),(66,box1069),(396,box1070),(66,box1071),(363,box1072),(198,box1073),(693,box1074),(165,box1075),(132,box1076),(264,box1077),(66,box1078),(363,box1079)] [] 1848
private theorem checked151 : leaf151.checkCount tally 6 906192 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 32 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1080 : List (Fin 33) := [1,4,12,15,17,24,32]
private noncomputable def pos152 := box1080 :: pos150
private noncomputable def neg152 := box1080 :: neg133
private noncomputable def mask152 := fullMask 1 box1080 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1080 ||| a) eq150
private noncomputable def box1081 : List (Fin 33) := [2,8,11,19,21,27,29]
private noncomputable def box1082 : List (Fin 33) := [2,9,13,19,21,26,28]
private noncomputable def box1083 : List (Fin 33) := [3,6,9,18,23,26,30]
private noncomputable def box1084 : List (Fin 33) := [3,7,9,18,23,27,29]
private noncomputable def box1085 : List (Fin 33) := [6,8,11,16,20,23,29]
private noncomputable def box1086 : List (Fin 33) := [3,7,13,16,20,24,30]
private noncomputable def box1087 : List (Fin 33) := [3,7,11,16,20,26,30]
private noncomputable def box1088 : List (Fin 33) := [3,8,10,19,21,25,29]
private noncomputable def box1089 : List (Fin 33) := [2,6,14,19,23,25,29]
private noncomputable def box1090 : List (Fin 33) := [2,7,13,17,22,26,29]
private noncomputable def box1091 : List (Fin 33) := [6,8,11,17,21,23,28]
private noncomputable def box1092 : List (Fin 33) := [2,7,9,18,20,28,31]
private noncomputable def box1093 : List (Fin 33) := [6,8,9,16,19,25,30]
private noncomputable def leaf153 : SignCertificate.Tree 33 := .leaf [(33,box961),(198,box869),(231,box1080),(33,box1081),(99,box1082),(33,box1083),(33,box1084),(66,box1085),(66,box1086),(66,box1087),(33,box1088),(33,box1089),(33,box1090),(66,box1091),(33,box1092),(33,box1093)] [] 231
private theorem checked153 : leaf153.checkCount tally 6 906192 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 32 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1094 : List (Fin 33) := [3,7,11,15,19,24,26]
private noncomputable def pos154 := box1094 :: pos152
private noncomputable def neg154 := box1094 :: neg133
private noncomputable def mask154 := fullMask 1 box1094 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1094 ||| a) eq152
private noncomputable def box1095 : List (Fin 33) := [4,9,13,17,18,23,29]
private noncomputable def box1096 : List (Fin 33) := [2,8,14,18,21,23,30]
private noncomputable def box1097 : List (Fin 33) := [3,6,8,18,21,29,30]
private noncomputable def box1098 : List (Fin 33) := [2,4,9,18,21,30,32]
private noncomputable def box1099 : List (Fin 33) := [2,6,8,17,20,29,32]
private noncomputable def box1100 : List (Fin 33) := [1,8,12,16,23,28,30]
private noncomputable def box1101 : List (Fin 33) := [4,9,12,17,20,23,28]
private noncomputable def box1102 : List (Fin 33) := [1,4,12,20,22,28,32]
private noncomputable def box1103 : List (Fin 33) := [1,6,11,18,20,28,32]
private noncomputable def box1104 : List (Fin 33) := [2,9,13,16,21,25,29]
private noncomputable def box1105 : List (Fin 33) := [4,8,13,16,18,21,32]
private noncomputable def leaf155 : SignCertificate.Tree 33 := .leaf [(66,box961),(231,box869),(231,box1094),(33,box1095),(33,box1096),(33,box1097),(33,box1098),(66,box1099),(66,box1100),(66,box1101),(33,box1102),(66,box1103),(99,box1104),(33,box1105)] [] 231
private theorem checked155 : leaf155.checkCount tally 6 906192 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 32 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1106 : List (Fin 33) := [1,6,13,16,20,25,29]
private noncomputable def pos156 := box1106 :: pos154
private noncomputable def neg156 := box1106 :: neg133
private noncomputable def mask156 := fullMask 1 box1106 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1106 ||| a) eq154
private noncomputable def box1107 : List (Fin 33) := [2,4,11,17,20,28,32]
private noncomputable def box1108 : List (Fin 33) := [2,8,11,12,21,26,32]
private noncomputable def box1109 : List (Fin 33) := [3,9,13,17,21,23,28]
private noncomputable def box1110 : List (Fin 33) := [2,9,14,17,22,24,28]
private noncomputable def box1111 : List (Fin 33) := [2,9,15,18,22,23,28]
private noncomputable def box1112 : List (Fin 33) := [3,8,12,15,23,26,28]
private noncomputable def box1113 : List (Fin 33) := [3,9,12,18,19,26,28]
private noncomputable def box1114 : List (Fin 33) := [3,7,11,19,21,23,30]
private noncomputable def box1115 : List (Fin 33) := [4,7,9,14,21,26,30]
private noncomputable def box1116 : List (Fin 33) := [3,7,10,15,21,26,30]
private noncomputable def box1117 : List (Fin 33) := [2,10,12,18,23,24,28]
private noncomputable def box1118 : List (Fin 33) := [4,7,9,17,18,24,32]
private noncomputable def box1119 : List (Fin 33) := [2,8,12,17,18,24,32]
private noncomputable def box1120 : List (Fin 33) := [2,8,9,15,19,27,32]
private noncomputable def box1121 : List (Fin 33) := [3,8,11,15,19,23,32]
private noncomputable def box1122 : List (Fin 33) := [2,7,9,14,19,28,32]
private noncomputable def box1123 : List (Fin 33) := [4,8,13,18,19,24,28]
private noncomputable def box1124 : List (Fin 33) := [3,4,9,18,24,28,30]
private noncomputable def box1125 : List (Fin 33) := [4,8,12,17,19,25,28]
private noncomputable def box1126 : List (Fin 33) := [2,4,12,17,23,26,31]
private noncomputable def leaf157 : SignCertificate.Tree 33 := .leaf [(462,box1107),(264,box961),(5511,box869),(5775,box1106),(693,box1108),(33,box1109),(660,box1110),(363,box1111),(231,box1112),(561,box1113),(2046,box1114),(1782,box1115),(759,box1116),(858,box1117),(924,box1118),(1947,box1119),(264,box1120),(1221,box1121),(264,box1122),(198,box1123),(924,box1124),(1221,box1125),(264,box1126)] [] 5775
private theorem checked157 : leaf157.checkCount tally 6 906192 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 32 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1127 : List (Fin 33) := [3,8,14,15,16,25,28]
private noncomputable def pos158 := box1127 :: pos156
private noncomputable def neg158 := box1127 :: neg133
private noncomputable def mask158 := fullMask 1 box1127 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1127 ||| a) eq156
private noncomputable def box1128 : List (Fin 33) := [2,9,11,16,21,24,30]
private noncomputable def box1129 : List (Fin 33) := [3,7,11,16,20,24,30]
private noncomputable def box1130 : List (Fin 33) := [3,8,12,16,20,26,28]
private noncomputable def box1131 : List (Fin 33) := [2,8,13,18,20,26,28]
private noncomputable def box1132 : List (Fin 33) := [2,7,9,15,19,26,32]
private noncomputable def box1133 : List (Fin 33) := [4,8,12,17,19,22,29]
private noncomputable def box1134 : List (Fin 33) := [1,7,9,16,22,26,32]
private noncomputable def box1135 : List (Fin 33) := [2,7,11,13,19,26,32]
private noncomputable def box1136 : List (Fin 33) := [1,4,10,19,21,28,32]
private noncomputable def box1137 : List (Fin 33) := [2,6,11,16,21,25,31]
private noncomputable def box1138 : List (Fin 33) := [4,9,12,17,20,21,29]
private noncomputable def box1139 : List (Fin 33) := [3,6,12,16,20,23,31]
private noncomputable def box1140 : List (Fin 33) := [2,8,12,18,20,23,30]
private noncomputable def box1141 : List (Fin 33) := [2,6,9,12,23,26,32]
private noncomputable def box1142 : List (Fin 33) := [3,9,11,18,21,23,28]
private noncomputable def box1143 : List (Fin 33) := [2,7,12,18,23,24,29]
private noncomputable def box1144 : List (Fin 33) := [6,9,11,13,18,23,29]
private noncomputable def box1145 : List (Fin 33) := [3,6,12,17,20,26,29]
private noncomputable def box1146 : List (Fin 33) := [4,8,11,16,20,23,29]
private noncomputable def box1147 : List (Fin 33) := [4,10,13,16,21,23,26]
private noncomputable def box1148 : List (Fin 33) := [4,7,12,18,21,24,27]
private noncomputable def box1149 : List (Fin 33) := [1,7,12,19,20,26,31]
private noncomputable def box1150 : List (Fin 33) := [3,8,13,17,19,23,29]
private noncomputable def box1151 : List (Fin 33) := [4,6,10,13,18,26,31]
private noncomputable def box1152 : List (Fin 33) := [2,7,9,18,21,26,30]
private noncomputable def leaf159 : SignCertificate.Tree 33 := .leaf [(37983,box961),(56661,box869),(3762,box1128),(5676,box1129),(99,box1130),(4488,box1131),(26994,box1127),(24255,box1132),(2046,box1133),(8745,box1134),(2475,box1135),(31251,box1136),(2475,box1137),(7359,box1138),(5874,box1139),(14025,box1140),(726,box1141),(4620,box1142),(9240,box1143),(11979,box1144),(17028,box1145),(12639,box1146),(1188,box1147),(10791,box1148),(264,box1149),(7161,box1150),(2178,box1151),(6006,box1152)] [] 67452
private theorem checked159 : leaf159.checkCount tally 6 906192 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 32 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1153 : List (Fin 33) := [2,3,9,17,21,27,32]
private noncomputable def box1154 : List (Fin 33) := [2,3,8,18,25,29,30]
private noncomputable def box1155 : List (Fin 33) := [9,10,13,15,17,23,24]
private noncomputable def box1156 : List (Fin 33) := [9,10,13,16,18,20,24]
private noncomputable def box1157 : List (Fin 33) := [9,10,13,16,19,21,23]
private noncomputable def box1158 : List (Fin 33) := [1,7,8,19,22,27,30]
private noncomputable def box1159 : List (Fin 33) := [1,4,16,20,21,26,30]
private noncomputable def box1160 : List (Fin 33) := [4,7,13,15,20,21,30]
private noncomputable def box1161 : List (Fin 33) := [2,7,12,15,24,26,28]
private noncomputable def box1162 : List (Fin 33) := [4,8,11,15,19,26,28]
private noncomputable def box1163 : List (Fin 33) := [2,4,8,18,25,28,29]
private noncomputable def box1164 : List (Fin 33) := [6,8,12,16,19,23,25]
private noncomputable def box1165 : List (Fin 33) := [1,6,12,18,20,24,32]
private noncomputable def box1166 : List (Fin 33) := [1,3,6,17,26,29,32]
private noncomputable def leaf160 : SignCertificate.Tree 33 := .leaf [(66,box1153),(66,box1154),(66,box1155),(33,box1156),(33,box1157),(33,box1158),(231,box869),(33,box1159),(99,box1160),(33,box1161),(33,box1162),(66,box1163),(132,box1164),(66,box1165),(99,box1166)] [] 231
private theorem checked160 : leaf160.checkCount tally 6 906192 mask158 pos158 neg133 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 32 6 pos158 neg133 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf160 thresholdOK eq158 checked160
private theorem ok158 : SignCertificate.Excludes 32 6 pos156 neg133 := SignCertificate.splitExcludes box1127 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 32 6 pos154 neg133 := SignCertificate.splitExcludes box1106 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 32 6 pos152 neg133 := SignCertificate.splitExcludes box1094 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 32 6 pos150 neg133 := SignCertificate.splitExcludes box1080 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 32 6 pos148 neg133 := SignCertificate.splitExcludes box1061 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 32 6 pos146 neg133 := SignCertificate.splitExcludes box1049 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 32 6 pos144 neg133 := SignCertificate.splitExcludes box1040 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 32 6 pos142 neg133 := SignCertificate.splitExcludes box1022 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 32 6 pos140 neg133 := SignCertificate.splitExcludes box1012 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 32 6 pos138 neg133 := SignCertificate.splitExcludes box998 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 32 6 pos136 neg133 := SignCertificate.splitExcludes box989 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 32 6 pos134 neg133 := SignCertificate.splitExcludes box972 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 32 6 pos131 neg133 := SignCertificate.splitExcludes box962 (by decide) ok136 ok135
private noncomputable def box1167 : List (Fin 33) := [1,2,6,16,21,26,32]
private noncomputable def pos161 := box1167 :: pos133
private noncomputable def neg161 := box1167 :: neg114
private noncomputable def mask161 := fullMask 1 box1167 ||| mask133
private theorem eq161 : fullUnion 1 pos161 = mask161 := congrArg (fun a => fullMask 1 box1167 ||| a) eq133
private noncomputable def box1168 : List (Fin 33) := [3,7,13,18,20,25,30]
private noncomputable def box1169 : List (Fin 33) := [3,8,12,17,20,25,30]
private noncomputable def box1170 : List (Fin 33) := [3,8,13,15,20,26,30]
private noncomputable def box1171 : List (Fin 33) := [4,8,15,18,19,26,28]
private noncomputable def box1172 : List (Fin 33) := [4,8,13,17,20,26,28]
private noncomputable def box1173 : List (Fin 33) := [7,9,11,15,19,24,29]
private noncomputable def box1174 : List (Fin 33) := [4,10,12,17,19,24,29]
private noncomputable def box1175 : List (Fin 33) := [4,9,13,18,22,23,28]
private noncomputable def box1176 : List (Fin 33) := [4,8,14,15,22,24,29]
private noncomputable def box1177 : List (Fin 33) := [4,8,10,15,19,28,30]
private noncomputable def box1178 : List (Fin 33) := [6,7,13,15,19,24,30]
private noncomputable def box1179 : List (Fin 33) := [7,10,13,15,18,25,28]
private noncomputable def box1180 : List (Fin 33) := [3,9,13,15,18,29,30]
private noncomputable def box1181 : List (Fin 33) := [5,8,12,15,18,28,29]
private noncomputable def box1182 : List (Fin 33) := [3,8,13,18,22,27,28]
private noncomputable def leaf162 : SignCertificate.Tree 33 := .leaf [(1617,box869),(396,box1168),(1056,box1169),(33,box1170),(99,box1171),(132,box1172),(1617,box1167),(891,box1173),(528,box1174),(693,box1175),(132,box1176),(33,box1177),(66,box1178),(165,box1179),(33,box1180),(33,box1181),(99,box1182)] [] 1617
private theorem checked162 : leaf162.checkCount tally 6 906192 mask133 pos133 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 32 6 pos133 neg161 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf162 thresholdOK eq133 checked162
private noncomputable def box1183 : List (Fin 33) := [2,4,9,12,18,23,30]
private noncomputable def pos163 := box1183 :: pos161
private noncomputable def neg163 := box1183 :: neg114
private noncomputable def mask163 := fullMask 1 box1183 ||| mask161
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box1183 ||| a) eq161
private noncomputable def box1184 : List (Fin 33) := [7,8,15,19,21,24,26]
private noncomputable def box1185 : List (Fin 33) := [3,8,13,18,20,25,29]
private noncomputable def box1186 : List (Fin 33) := [6,13,15,16,20,21,28]
private noncomputable def box1187 : List (Fin 33) := [5,7,13,16,21,25,28]
private noncomputable def box1188 : List (Fin 33) := [3,7,13,17,21,26,29]
private noncomputable def box1189 : List (Fin 33) := [1,7,17,19,21,26,32]
private noncomputable def box1190 : List (Fin 33) := [1,11,15,17,21,25,32]
private noncomputable def box1191 : List (Fin 33) := [7,10,15,17,19,24,26]
private noncomputable def box1192 : List (Fin 33) := [1,8,15,16,24,26,32]
private noncomputable def box1193 : List (Fin 33) := [4,8,15,17,20,24,28]
private noncomputable def box1194 : List (Fin 33) := [6,8,11,16,20,25,28]
private noncomputable def leaf164 : SignCertificate.Tree 33 := .leaf [(1419,box869),(924,box1183),(33,box1184),(561,box1185),(99,box1186),(132,box1187),(363,box1188),(198,box1189),(99,box1190),(198,box1191),(132,box1192),(66,box1193),(132,box1194)] [] 924
private theorem checked164 : leaf164.checkCount tally 6 906192 mask161 pos161 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 32 6 pos161 neg163 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf164 thresholdOK eq161 checked164
private noncomputable def box1195 : List (Fin 33) := [1,3,6,9,17,29,32]
private noncomputable def pos165 := box1195 :: pos163
private noncomputable def neg165 := box1195 :: neg114
private noncomputable def mask165 := fullMask 1 box1195 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1195 ||| a) eq163
private noncomputable def box1196 : List (Fin 33) := [2,11,12,18,20,26,30]
private noncomputable def box1197 : List (Fin 33) := [2,10,16,19,20,24,30]
private noncomputable def box1198 : List (Fin 33) := [2,10,15,18,19,26,30]
private noncomputable def box1199 : List (Fin 33) := [4,10,13,16,21,22,29]
private noncomputable def box1200 : List (Fin 33) := [4,12,13,18,22,25,26]
private noncomputable def box1201 : List (Fin 33) := [5,8,11,13,21,25,30]
private noncomputable def box1202 : List (Fin 33) := [4,8,13,16,21,25,28]
private noncomputable def box1203 : List (Fin 33) := [4,8,15,19,20,23,28]
private noncomputable def box1204 : List (Fin 33) := [7,10,13,16,21,24,26]
private noncomputable def box1205 : List (Fin 33) := [2,8,14,18,22,25,30]
private noncomputable def box1206 : List (Fin 33) := [2,12,15,19,21,24,29]
private noncomputable def box1207 : List (Fin 33) := [2,7,14,20,22,25,30]
private noncomputable def box1208 : List (Fin 33) := [4,8,12,18,21,24,28]
private noncomputable def box1209 : List (Fin 33) := [6,11,15,18,21,24,25]
private noncomputable def box1210 : List (Fin 33) := [2,12,14,19,23,25,28]
private noncomputable def box1211 : List (Fin 33) := [5,7,12,18,19,23,30]
private noncomputable def box1212 : List (Fin 33) := [5,12,13,18,20,24,26]
private noncomputable def box1213 : List (Fin 33) := [4,7,12,16,19,25,30]
private noncomputable def leaf166 : SignCertificate.Tree 33 := .leaf [(2970,box1196),(2079,box1197),(1188,box1198),(12936,box869),(99,box1199),(1089,box1200),(12936,box1195),(231,box1201),(3531,box1202),(4587,box1203),(5907,box1204),(2277,box1205),(396,box1206),(1518,box1207),(2310,box1208),(462,box1209),(2508,box1210),(858,box1211),(1782,box1212),(1320,box1213)] [] 12936
private theorem checked166 : leaf166.checkCount tally 6 906192 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 32 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box1214 : List (Fin 33) := [1,3,8,12,16,28,32]
private noncomputable def pos167 := box1214 :: pos165
private noncomputable def neg167 := box1214 :: neg114
private noncomputable def mask167 := fullMask 1 box1214 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1214 ||| a) eq165
private noncomputable def box1215 : List (Fin 33) := [4,9,11,14,20,24,30]
private noncomputable def box1216 : List (Fin 33) := [4,9,12,15,19,23,30]
private noncomputable def box1217 : List (Fin 33) := [2,7,11,19,24,26,30]
private noncomputable def box1218 : List (Fin 33) := [2,7,17,19,24,25,29]
private noncomputable def box1219 : List (Fin 33) := [2,7,15,20,24,25,29]
private noncomputable def box1220 : List (Fin 33) := [5,6,16,17,20,24,29]
private noncomputable def box1221 : List (Fin 33) := [4,6,11,15,21,26,30]
private noncomputable def box1222 : List (Fin 33) := [7,10,14,17,19,23,26]
private noncomputable def box1223 : List (Fin 33) := [4,11,17,18,21,23,26]
private noncomputable def box1224 : List (Fin 33) := [4,7,11,18,21,23,30]
private noncomputable def box1225 : List (Fin 33) := [2,9,15,18,21,25,29]
private noncomputable def box1226 : List (Fin 33) := [2,9,13,19,22,25,29]
private noncomputable def box1227 : List (Fin 33) := [6,9,13,18,20,24,26]
private noncomputable def box1228 : List (Fin 33) := [4,6,13,19,20,25,29]
private noncomputable def box1229 : List (Fin 33) := [2,7,13,17,23,26,30]
private noncomputable def box1230 : List (Fin 33) := [2,9,14,17,21,25,30]
private noncomputable def leaf168 : SignCertificate.Tree 33 := .leaf [(462,box869),(33,box1215),(66,box1216),(462,box1214),(33,box1217),(66,box1218),(66,box1219),(66,box1220),(33,box1221),(66,box1222),(66,box1223),(165,box1224),(132,box1225),(33,box1226),(198,box1227),(99,box1228),(66,box1229),(66,box1230)] [] 462
private theorem checked168 : leaf168.checkCount tally 6 906192 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 32 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1231 : List (Fin 33) := [1,3,11,17,19,21,32]
private noncomputable def pos169 := box1231 :: pos167
private noncomputable def neg169 := box1231 :: neg114
private noncomputable def mask169 : Nat := unionDigits% 33 1 1 mask127 [1,7,12,15,18,23,28] [1,4,9,11,16,20,32] [0,5,13,17,24,25,30] [1,2,6,16,21,26,32] [2,4,9,12,18,23,30] [1,3,6,9,17,29,32] [1,3,8,12,16,28,32] [1,3,11,17,19,21,32]
private theorem cached169 : fullMask 1 box1231 ||| mask167 = mask169 := by decide +kernel
private theorem eq169 : fullUnion 1 pos169 = mask169 := (congrArg (fun a => fullMask 1 box1231 ||| a) eq167).trans cached169
private noncomputable def box1232 : List (Fin 33) := [4,7,9,16,22,28,29]
private noncomputable def box1233 : List (Fin 33) := [4,6,13,18,20,25,29]
private noncomputable def box1234 : List (Fin 33) := [2,6,13,18,24,26,30]
private noncomputable def box1235 : List (Fin 33) := [2,8,12,16,23,26,30]
private noncomputable def box1236 : List (Fin 33) := [6,7,13,15,20,25,28]
private noncomputable def box1237 : List (Fin 33) := [7,9,12,16,18,23,28]
private noncomputable def box1238 : List (Fin 33) := [2,8,12,18,23,25,30]
private noncomputable def box1239 : List (Fin 33) := [4,8,12,15,19,25,29]
private noncomputable def box1240 : List (Fin 33) := [5,7,9,15,24,26,29]
private noncomputable def box1241 : List (Fin 33) := [4,8,12,18,20,24,28]
private noncomputable def box1242 : List (Fin 33) := [2,8,15,16,23,25,30]
private noncomputable def leaf170 : SignCertificate.Tree 33 := .leaf [(231,box869),(231,box1231),(66,box1232),(33,box1233),(66,box1234),(99,box1235),(66,box1236),(33,box1237),(33,box1238),(66,box1239),(66,box1240),(66,box1241),(33,box1242)] [] 231
private theorem checked170 : leaf170.checkCount tally 6 906192 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 32 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1243 : List (Fin 33) := [3,4,7,17,20,24,26]
private noncomputable def pos171 := box1243 :: pos169
private noncomputable def neg171 := box1243 :: neg114
private noncomputable def mask171 := fullMask 1 box1243 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1243 ||| a) eq169
private noncomputable def box1244 : List (Fin 33) := [2,9,13,20,21,25,29]
private noncomputable def box1245 : List (Fin 33) := [2,9,13,16,19,28,30]
private noncomputable def box1246 : List (Fin 33) := [2,10,16,17,19,25,30]
private noncomputable def box1247 : List (Fin 33) := [1,8,13,19,22,25,32]
private noncomputable def box1248 : List (Fin 33) := [2,8,12,18,22,25,30]
private noncomputable def box1249 : List (Fin 33) := [7,9,11,15,19,21,30]
private noncomputable def box1250 : List (Fin 33) := [6,8,12,16,18,23,29]
private noncomputable def box1251 : List (Fin 33) := [5,8,11,15,18,25,29]
private noncomputable def box1252 : List (Fin 33) := [2,11,13,17,21,24,30]
private noncomputable def box1253 : List (Fin 33) := [1,6,12,18,21,29,32]
private noncomputable def box1254 : List (Fin 33) := [9,11,12,15,16,24,29]
private noncomputable def leaf172 : SignCertificate.Tree 33 := .leaf [(132,box1244),(330,box1245),(1056,box869),(693,box1243),(99,box1246),(132,box1247),(33,box1248),(132,box1249),(165,box1250),(99,box1251),(99,box1252),(198,box1253),(99,box1254)] [] 693
private theorem checked172 : leaf172.checkCount tally 6 906192 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 32 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1255 : List (Fin 33) := [3,6,8,11,17,24,29]
private noncomputable def pos173 := box1255 :: pos171
private noncomputable def neg173 := box1255 :: neg114
private noncomputable def mask173 := fullMask 1 box1255 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1255 ||| a) eq171
private noncomputable def box1256 : List (Fin 33) := [1,4,14,19,25,28,32]
private noncomputable def box1257 : List (Fin 33) := [1,11,17,18,20,24,32]
private noncomputable def box1258 : List (Fin 33) := [1,11,15,20,23,26,29]
private noncomputable def box1259 : List (Fin 33) := [1,10,16,19,21,26,30]
private noncomputable def box1260 : List (Fin 33) := [2,12,13,18,23,25,28]
private noncomputable def box1261 : List (Fin 33) := [2,15,18,20,22,23,28]
private noncomputable def box1262 : List (Fin 33) := [1,9,13,18,21,25,32]
private noncomputable def box1263 : List (Fin 33) := [4,11,12,15,21,23,28]
private noncomputable def box1264 : List (Fin 33) := [2,4,14,20,22,26,32]
private noncomputable def box1265 : List (Fin 33) := [4,9,14,16,19,23,28]
private noncomputable def box1266 : List (Fin 33) := [2,11,16,18,20,26,28]
private noncomputable def box1267 : List (Fin 33) := [2,7,13,18,21,26,30]
private noncomputable def box1268 : List (Fin 33) := [1,7,13,18,20,28,32]
private noncomputable def leaf174 : SignCertificate.Tree 33 := .leaf [(1914,box1255),(231,box1256),(1617,box869),(363,box758),(66,box1257),(231,box1258),(363,box1259),(165,box1260),(66,box1261),(495,box1262),(33,box1263),(231,box1264),(825,box1265),(66,box1266),(726,box1267),(231,box1268)] [] 1617
private theorem checked174 : leaf174.checkCount tally 6 906192 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 32 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1269 : List (Fin 33) := [3,8,11,15,17,20,26]
private noncomputable def pos175 := box1269 :: pos173
private noncomputable def neg175 := box1269 :: neg114
private noncomputable def mask175 := fullMask 1 box1269 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1269 ||| a) eq173
private noncomputable def box1270 : List (Fin 33) := [2,7,13,21,23,25,29]
private noncomputable def box1271 : List (Fin 33) := [2,7,13,18,22,25,30]
private noncomputable def box1272 : List (Fin 33) := [2,4,9,18,22,30,32]
private noncomputable def box1273 : List (Fin 33) := [1,6,9,18,25,28,32]
private noncomputable def box1274 : List (Fin 33) := [4,6,12,19,21,24,29]
private noncomputable def box1275 : List (Fin 33) := [1,4,13,17,24,30,32]
private noncomputable def box1276 : List (Fin 33) := [1,7,9,16,23,30,32]
private noncomputable def box1277 : List (Fin 33) := [2,6,13,19,23,27,29]
private noncomputable def box1278 : List (Fin 33) := [1,7,15,18,24,27,30]
private noncomputable def leaf176 : SignCertificate.Tree 33 := .leaf [(330,box1269),(297,box869),(66,box1270),(99,box1271),(33,box1272),(66,box1273),(66,box1274),(33,box1275),(33,box1276),(33,box1277),(33,box1278)] [] 231
private theorem checked176 : leaf176.checkCount tally 6 906192 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 32 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1279 : List (Fin 33) := [6,7,9,12,16,19,26]
private noncomputable def pos177 := box1279 :: pos175
private noncomputable def neg177 := box1279 :: neg114
private noncomputable def mask177 := fullMask 1 box1279 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1279 ||| a) eq175
private noncomputable def box1280 : List (Fin 33) := [1,4,10,20,24,29,32]
private noncomputable def box1281 : List (Fin 33) := [1,4,11,17,25,29,32]
private noncomputable def box1282 : List (Fin 33) := [1,4,13,17,25,28,32]
private noncomputable def box1283 : List (Fin 33) := [3,11,16,18,19,23,28]
private noncomputable def box1284 : List (Fin 33) := [3,8,12,17,21,23,30]
private noncomputable def box1285 : List (Fin 33) := [1,11,15,18,24,25,29]
private noncomputable def box1286 : List (Fin 33) := [1,3,15,20,24,29,32]
private noncomputable def box1287 : List (Fin 33) := [2,4,15,21,22,28,30]
private noncomputable def box1288 : List (Fin 33) := [2,8,15,19,21,24,29]
private noncomputable def box1289 : List (Fin 33) := [2,9,11,18,23,24,30]
private noncomputable def box1290 : List (Fin 33) := [2,4,8,18,25,28,32]
private noncomputable def box1291 : List (Fin 33) := [2,11,13,18,20,23,30]
private noncomputable def box1292 : List (Fin 33) := [3,4,11,18,25,28,30]
private noncomputable def leaf178 : SignCertificate.Tree 33 := .leaf [(462,box1279),(33,box1280),(33,box1281),(165,box1282),(462,box869),(66,box1283),(198,box1284),(99,box1285),(132,box1286),(66,box1287),(165,box1288),(33,box1289),(99,box1290),(99,box1291),(66,box1292)] [] 462
private theorem checked178 : leaf178.checkCount tally 6 906192 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 32 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1293 : List (Fin 33) := [3,6,9,15,18,25,29]
private noncomputable def pos179 := box1293 :: pos177
private noncomputable def neg179 := box1293 :: neg114
private noncomputable def mask179 := fullMask 1 box1293 ||| mask177
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1293 ||| a) eq177
private noncomputable def box1294 : List (Fin 33) := [1,7,13,19,24,26,30]
private noncomputable def box1295 : List (Fin 33) := [1,8,15,18,21,26,30]
private noncomputable def box1296 : List (Fin 33) := [1,8,12,16,20,26,32]
private noncomputable def box1297 : List (Fin 33) := [2,4,13,16,22,26,32]
private noncomputable def box1298 : List (Fin 33) := [1,4,11,19,23,28,32]
private noncomputable def box1299 : List (Fin 33) := [2,10,13,17,20,23,30]
private noncomputable def box1300 : List (Fin 33) := [2,8,11,16,21,26,30]
private noncomputable def box1301 : List (Fin 33) := [2,7,11,17,21,23,32]
private noncomputable def box1302 : List (Fin 33) := [4,8,11,17,21,24,28]
private noncomputable def box1303 : List (Fin 33) := [2,7,13,16,19,28,30]
private noncomputable def box1304 : List (Fin 33) := [4,7,13,16,19,26,28]
private noncomputable def box1305 : List (Fin 33) := [2,8,13,20,21,24,29]
private noncomputable def box1306 : List (Fin 33) := [2,7,15,18,20,24,30]
private noncomputable def box1307 : List (Fin 33) := [2,11,13,19,21,24,28]
private noncomputable def box1308 : List (Fin 33) := [4,7,12,15,20,23,30]
private noncomputable def leaf180 : SignCertificate.Tree 33 := .leaf [(693,box869),(693,box1293),(198,box1294),(33,box1295),(297,box1296),(33,box1297),(165,box1298),(198,box1299),(33,box1300),(198,box1301),(297,box1302),(33,box1303),(99,box1304),(33,box1305),(66,box1306),(99,box1307),(99,box1308)] [] 693
private theorem checked180 : leaf180.checkCount tally 6 906192 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 32 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1309 : List (Fin 33) := [1,4,7,18,24,26,32]
private noncomputable def pos181 := box1309 :: pos179
private noncomputable def neg181 := box1309 :: neg114
private noncomputable def mask181 := fullMask 1 box1309 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1309 ||| a) eq179
private noncomputable def box1310 : List (Fin 33) := [2,8,12,17,21,25,29]
private noncomputable def box1311 : List (Fin 33) := [2,6,11,14,20,25,32]
private noncomputable def box1312 : List (Fin 33) := [3,6,11,13,19,25,32]
private noncomputable def box1313 : List (Fin 33) := [4,8,12,16,20,23,28]
private noncomputable def box1314 : List (Fin 33) := [5,9,13,15,20,21,28]
private noncomputable def box1315 : List (Fin 33) := [3,11,13,15,20,24,28]
private noncomputable def box1316 : List (Fin 33) := [2,7,12,16,19,27,30]
private noncomputable def box1317 : List (Fin 33) := [3,7,13,19,20,25,28]
private noncomputable def box1318 : List (Fin 33) := [3,9,13,15,19,25,29]
private noncomputable def box1319 : List (Fin 33) := [1,9,14,17,21,25,30]
private noncomputable def box1320 : List (Fin 33) := [3,6,11,16,20,26,30]
private noncomputable def box1321 : List (Fin 33) := [6,8,12,16,19,22,28]
private noncomputable def box1322 : List (Fin 33) := [3,9,13,17,19,23,29]
private noncomputable def box1323 : List (Fin 33) := [1,6,9,16,21,28,32]
private noncomputable def box1324 : List (Fin 33) := [6,8,11,15,18,23,29]
private noncomputable def box1325 : List (Fin 33) := [1,9,11,15,23,28,30]
private noncomputable def box1326 : List (Fin 33) := [2,9,13,18,21,24,28]
private noncomputable def box1327 : List (Fin 33) := [1,8,13,18,21,26,30]
private noncomputable def box1328 : List (Fin 33) := [1,10,13,19,21,24,30]
private noncomputable def box1329 : List (Fin 33) := [6,9,14,16,19,23,25]
private noncomputable def box1330 : List (Fin 33) := [3,9,13,14,20,23,30]
private noncomputable def box1331 : List (Fin 33) := [4,7,11,15,19,24,30]
private noncomputable def box1332 : List (Fin 33) := [2,7,13,15,19,23,32]
private noncomputable def leaf182 : SignCertificate.Tree 33 := .leaf [(2541,box869),(1584,box1309),(1089,box1310),(429,box1311),(264,box1312),(693,box1313),(165,box1314),(297,box1315),(594,box1316),(33,box1317),(99,box1318),(528,box1319),(792,box1320),(165,box1321),(924,box1322),(198,box1323),(429,box1324),(33,box1325),(363,box1326),(165,box1327),(33,box1328),(99,box1329),(132,box1330),(264,box1331),(66,box1332)] [] 2541
private theorem checked182 : leaf182.checkCount tally 6 906192 mask179 pos179 neg181 := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 32 6 pos179 neg181 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf182 thresholdOK eq179 checked182
private noncomputable def box1333 : List (Fin 33) := [2,3,13,18,22,26,31]
private noncomputable def box1334 : List (Fin 33) := [2,3,12,17,19,28,32]
private noncomputable def box1335 : List (Fin 33) := [1,11,13,19,22,23,28]
private noncomputable def box1336 : List (Fin 33) := [3,5,6,17,21,29,31]
private noncomputable def box1337 : List (Fin 33) := [4,7,10,11,15,25,32]
private noncomputable def box1338 : List (Fin 33) := [4,8,10,11,15,24,32]
private noncomputable def box1339 : List (Fin 33) := [0,7,10,18,22,29,31]
private noncomputable def box1340 : List (Fin 33) := [0,7,11,18,21,27,32]
private noncomputable def box1341 : List (Fin 33) := [2,5,14,16,20,25,30]
private noncomputable def box1342 : List (Fin 33) := [4,5,16,18,20,22,28]
private noncomputable def box1343 : List (Fin 33) := [4,5,9,17,22,24,30]
private noncomputable def box1344 : List (Fin 33) := [4,5,9,20,22,23,30]
private noncomputable def box1345 : List (Fin 33) := [1,8,15,17,21,26,28]
private noncomputable def box1346 : List (Fin 33) := [1,9,10,18,23,26,29]
private noncomputable def box1347 : List (Fin 33) := [1,9,13,16,21,25,29]
private noncomputable def box1348 : List (Fin 33) := [1,4,16,21,24,26,29]
private noncomputable def box1349 : List (Fin 33) := [1,9,12,17,20,26,29]
private noncomputable def box1350 : List (Fin 33) := [3,7,12,18,19,24,28]
private noncomputable def box1351 : List (Fin 33) := [3,7,13,18,21,24,26]
private noncomputable def box1352 : List (Fin 33) := [2,6,8,13,19,27,32]
private noncomputable def box1353 : List (Fin 33) := [4,8,12,13,16,23,30]
private noncomputable def leaf183 : SignCertificate.Tree 33 := .leaf [(132,box1333),(924,box1334),(627,box1335),(462,box1336),(66,box1337),(1287,box1338),(660,box1339),(594,box1340),(1815,box1341),(132,box1342),(1188,box1343),(66,box1344),(495,box1345),(825,box1346),(990,box1347),(132,box1348),(1089,box1349),(1353,box1350),(1485,box1351),(1287,box1352),(1089,box1353),(2904,box869)] [] 4158
private theorem checked183 : leaf183.checkCount tally 6 906192 mask181 pos181 neg114 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 32 6 pos181 neg114 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf183 thresholdOK eq181 checked183
private theorem ok181 : SignCertificate.Excludes 32 6 pos179 neg114 := SignCertificate.splitExcludes box1309 (by decide) ok183 ok182
private theorem ok179 : SignCertificate.Excludes 32 6 pos177 neg114 := SignCertificate.splitExcludes box1293 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 32 6 pos175 neg114 := SignCertificate.splitExcludes box1279 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 32 6 pos173 neg114 := SignCertificate.splitExcludes box1269 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 32 6 pos171 neg114 := SignCertificate.splitExcludes box1255 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 32 6 pos169 neg114 := SignCertificate.splitExcludes box1243 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 32 6 pos167 neg114 := SignCertificate.splitExcludes box1231 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 32 6 pos165 neg114 := SignCertificate.splitExcludes box1214 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 32 6 pos163 neg114 := SignCertificate.splitExcludes box1195 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 32 6 pos161 neg114 := SignCertificate.splitExcludes box1183 (by decide) ok165 ok164
private theorem ok161 : SignCertificate.Excludes 32 6 pos133 neg114 := SignCertificate.splitExcludes box1167 (by decide) ok163 ok162
private theorem ok133 : SignCertificate.Excludes 32 6 pos131 neg114 := SignCertificate.splitExcludes box961 (by decide) ok161 ok134
private theorem ok131 : SignCertificate.Excludes 32 6 pos129 neg114 := SignCertificate.splitExcludes box942 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 32 6 pos127 neg114 := SignCertificate.splitExcludes box936 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 32 6 pos125 neg114 := SignCertificate.splitExcludes box925 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 32 6 pos123 neg114 := SignCertificate.splitExcludes box914 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 32 6 pos121 neg114 := SignCertificate.splitExcludes box908 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 32 6 pos119 neg114 := SignCertificate.splitExcludes box901 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 32 6 pos117 neg114 := SignCertificate.splitExcludes box892 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 32 6 pos115 neg114 := SignCertificate.splitExcludes box878 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 32 6 pos0 neg114 := SignCertificate.splitExcludes box870 (by decide) ok117 ok116
private noncomputable def box1354 : List (Fin 33) := [0,6,14,20,24,26,30]
private noncomputable def pos184 := box1354 :: pos114
private noncomputable def neg184 := box1354 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1354 ||| mask114
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1354 ||| a) eq114
private noncomputable def box1355 : List (Fin 33) := [1,5,9,15,17,23,28]
private noncomputable def pos185 := box1355 :: pos114
private noncomputable def neg185 := box1355 :: neg184
private noncomputable def mask185 := fullMask 1 box1355 ||| mask114
private theorem eq185 : fullUnion 1 pos185 = mask185 := congrArg (fun a => fullMask 1 box1355 ||| a) eq114
private noncomputable def box1356 : List (Fin 33) := [4,10,12,16,21,22,31]
private noncomputable def box1357 : List (Fin 33) := [3,8,12,13,20,26,32]
private noncomputable def box1358 : List (Fin 33) := [4,8,11,13,22,26,31]
private noncomputable def box1359 : List (Fin 33) := [4,8,11,13,18,27,32]
private noncomputable def box1360 : List (Fin 33) := [3,4,11,20,22,30,32]
private noncomputable def leaf186 : SignCertificate.Tree 33 := .leaf [(231,box1354),(495,box1355),(33,box874),(99,box1356),(132,box1357),(33,box1358),(33,box1359),(33,box1360)] [] 231
private theorem checked186 : leaf186.checkCount tally 6 906192 mask114 pos114 neg185 := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 32 6 pos114 neg185 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf186 thresholdOK eq114 checked186
private noncomputable def box1361 : List (Fin 33) := [2,5,9,11,13,19,29]
private noncomputable def pos187 := box1361 :: pos185
private noncomputable def neg187 := box1361 :: neg184
private noncomputable def mask187 := fullMask 1 box1361 ||| mask185
private theorem eq187 : fullUnion 1 pos187 = mask187 := congrArg (fun a => fullMask 1 box1361 ||| a) eq185
private noncomputable def box1362 : List (Fin 33) := [2,4,18,22,23,27,32]
private noncomputable def box1363 : List (Fin 33) := [1,9,13,18,23,27,32]
private noncomputable def box1364 : List (Fin 33) := [1,8,13,18,23,28,32]
private noncomputable def box1365 : List (Fin 33) := [4,8,14,17,22,25,28]
private noncomputable def box1366 : List (Fin 33) := [3,4,12,22,23,27,32]
private noncomputable def leaf188 : SignCertificate.Tree 33 := .leaf [(297,box1354),(396,box1361),(33,box1362),(99,box1363),(66,box1364),(165,box1365),(33,box1366)] [] 231
private theorem checked188 : leaf188.checkCount tally 6 906192 mask185 pos185 neg187 := by decide +kernel
private theorem ok188 : SignCertificate.Excludes 32 6 pos185 neg187 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf188 thresholdOK eq185 checked188
private noncomputable def box1367 : List (Fin 33) := [1,3,9,12,18,25,29]
private noncomputable def pos189 := box1367 :: pos187
private noncomputable def neg189 := box1367 :: neg184
private noncomputable def mask189 := fullMask 1 box1367 ||| mask187
private theorem eq189 : fullUnion 1 pos189 = mask189 := congrArg (fun a => fullMask 1 box1367 ||| a) eq187
private noncomputable def box1368 : List (Fin 33) := [2,5,14,16,22,28,32]
private noncomputable def box1369 : List (Fin 33) := [6,8,13,15,17,23,32]
private noncomputable def box1370 : List (Fin 33) := [4,8,10,16,20,23,32]
private noncomputable def box1371 : List (Fin 33) := [4,7,11,19,21,23,31]
private noncomputable def box1372 : List (Fin 33) := [7,10,15,17,21,22,28]
private noncomputable def box1373 : List (Fin 33) := [4,8,13,17,22,26,28]
private noncomputable def box1374 : List (Fin 33) := [4,7,14,17,22,27,28]
private noncomputable def leaf190 : SignCertificate.Tree 33 := .leaf [(231,box1354),(33,box1368),(429,box1367),(66,box1369),(132,box1370),(33,box1371),(99,box1372),(33,box1373),(33,box1374)] [] 231
private theorem checked190 : leaf190.checkCount tally 6 906192 mask187 pos187 neg189 := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 32 6 pos187 neg189 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf190 thresholdOK eq187 checked190
private noncomputable def box1375 : List (Fin 33) := [3,7,9,12,16,19,22]
private noncomputable def pos191 := box1375 :: pos189
private noncomputable def neg191 := box1375 :: neg184
private noncomputable def mask191 := fullMask 1 box1375 ||| mask189
private theorem eq191 : fullUnion 1 pos191 = mask191 := congrArg (fun a => fullMask 1 box1375 ||| a) eq189
private noncomputable def box1376 : List (Fin 33) := [1,5,17,20,25,28,32]
private noncomputable def box1377 : List (Fin 33) := [1,5,15,18,28,29,32]
private noncomputable def box1378 : List (Fin 33) := [2,4,14,17,27,28,32]
private noncomputable def box1379 : List (Fin 33) := [2,4,11,19,26,29,32]
private noncomputable def box1380 : List (Fin 33) := [2,5,13,16,25,27,32]
private noncomputable def box1381 : List (Fin 33) := [2,5,11,24,26,28,31]
private noncomputable def box1382 : List (Fin 33) := [1,11,14,18,24,27,31]
private noncomputable def box1383 : List (Fin 33) := [1,10,13,18,23,29,31]
private noncomputable def box1384 : List (Fin 33) := [2,5,10,17,24,29,32]
private noncomputable def box1385 : List (Fin 33) := [2,5,11,15,26,29,32]
private noncomputable def box1386 : List (Fin 33) := [2,5,11,18,22,29,32]
private noncomputable def box1387 : List (Fin 33) := [1,8,15,18,25,28,31]
private noncomputable def leaf192 : SignCertificate.Tree 33 := .leaf [(462,box1354),(792,box1375),(33,box1376),(99,box1377),(33,box1378),(99,box1379),(33,box1380),(132,box1381),(99,box1382),(99,box1383),(33,box1384),(99,box1385),(33,box1386),(132,box1387)] [] 462
private theorem checked192 : leaf192.checkCount tally 6 906192 mask189 pos189 neg191 := by decide +kernel
private theorem ok192 : SignCertificate.Excludes 32 6 pos189 neg191 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf192 thresholdOK eq189 checked192
private noncomputable def box1388 : List (Fin 33) := [0,10,15,16,22,25,28]
private noncomputable def pos193 := box1388 :: pos191
private noncomputable def neg193 := box1388 :: neg184
private noncomputable def mask193 := fullMask 1 box1388 ||| mask191
private theorem eq193 : fullUnion 1 pos193 = mask193 := congrArg (fun a => fullMask 1 box1388 ||| a) eq191
private noncomputable def box1389 : List (Fin 33) := [3,5,7,11,19,21,27]
private noncomputable def pos194 := box1389 :: pos191
private noncomputable def neg194 := box1389 :: neg193
private noncomputable def mask194 := fullMask 1 box1389 ||| mask191
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1389 ||| a) eq191
private noncomputable def box1390 : List (Fin 33) := [2,6,12,17,23,25,32]
private noncomputable def box1391 : List (Fin 33) := [3,8,13,16,18,24,32]
private noncomputable def box1392 : List (Fin 33) := [1,10,12,17,23,27,32]
private noncomputable def box1393 : List (Fin 33) := [1,8,14,18,23,26,32]
private noncomputable def box1394 : List (Fin 33) := [2,4,13,18,22,30,32]
private noncomputable def box1395 : List (Fin 33) := [2,4,11,17,25,31,32]
private noncomputable def box1396 : List (Fin 33) := [2,9,13,15,19,26,32]
private noncomputable def box1397 : List (Fin 33) := [1,9,14,17,23,29,31]
private noncomputable def box1398 : List (Fin 33) := [2,11,12,14,18,31,32]
private noncomputable def box1399 : List (Fin 33) := [1,11,12,14,26,30,32]
private noncomputable def box1400 : List (Fin 33) := [2,7,13,17,24,25,31]
private noncomputable def box1401 : List (Fin 33) := [2,9,12,16,23,25,31]
private noncomputable def box1402 : List (Fin 33) := [1,9,13,18,24,28,31]
private noncomputable def box1403 : List (Fin 33) := [2,9,13,16,18,27,32]
private noncomputable def leaf195 : SignCertificate.Tree 33 := .leaf [(66,box1390),(957,box1354),(5907,box1389),(33,box1391),(66,box1392),(528,box1393),(3399,box1388),(297,box1394),(693,box1395),(66,box1396),(495,box1397),(165,box1398),(297,box1399),(462,box1400),(462,box1401),(1188,box1402),(1254,box1403)] [] 3465
private theorem checked195 : leaf195.checkCount tally 6 906192 mask191 pos191 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 32 6 pos191 neg194 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf195 thresholdOK eq191 checked195
private noncomputable def box1404 : List (Fin 33) := [1,3,4,9,19,26,32]
private noncomputable def pos196 := box1404 :: pos194
private noncomputable def neg196 := box1404 :: neg193
private noncomputable def mask196 : Nat := unionDigits% 33 1 1 seedMask [0,3,11,19,23,27,30] [0,5,10,14,22,27,31] [1,5,9,15,17,23,28] [2,5,9,11,13,19,29] [1,3,9,12,18,25,29] [3,7,9,12,16,19,22] [3,5,7,11,19,21,27] [1,3,4,9,19,26,32]
private theorem cached196 : fullMask 1 box1404 ||| mask194 = mask196 := by decide +kernel
private theorem eq196 : fullUnion 1 pos196 = mask196 := (congrArg (fun a => fullMask 1 box1404 ||| a) eq194).trans cached196
private noncomputable def box1405 : List (Fin 33) := [6,9,13,17,19,23,29]
private noncomputable def box1406 : List (Fin 33) := [6,8,13,15,18,23,31]
private noncomputable def box1407 : List (Fin 33) := [2,8,13,14,22,29,31]
private noncomputable def box1408 : List (Fin 33) := [4,8,14,18,22,23,29]
private noncomputable def box1409 : List (Fin 33) := [5,8,12,14,21,27,29]
private noncomputable def box1410 : List (Fin 33) := [2,7,12,17,21,27,31]
private noncomputable def box1411 : List (Fin 33) := [5,7,11,14,20,25,31]
private noncomputable def box1412 : List (Fin 33) := [5,7,11,18,20,24,30]
private noncomputable def box1413 : List (Fin 33) := [2,12,13,18,20,24,31]
private noncomputable def box1414 : List (Fin 33) := [5,10,12,14,18,24,31]
private noncomputable def box1415 : List (Fin 33) := [2,7,13,18,21,29,30]
private noncomputable def box1416 : List (Fin 33) := [2,6,14,18,21,27,31]
private noncomputable def box1417 : List (Fin 33) := [5,8,13,17,18,24,30]
private noncomputable def box1418 : List (Fin 33) := [7,10,13,14,19,23,30]
private noncomputable def box1419 : List (Fin 33) := [2,8,13,19,20,28,30]
private noncomputable def box1420 : List (Fin 33) := [5,8,14,15,20,23,30]
private noncomputable def box1421 : List (Fin 33) := [2,6,12,17,23,27,31]
private noncomputable def box1422 : List (Fin 33) := [7,10,14,16,18,23,29]
private noncomputable def box1423 : List (Fin 33) := [6,8,13,17,21,24,28]
private noncomputable def box1424 : List (Fin 33) := [6,8,11,17,21,24,29]
private noncomputable def leaf197 : SignCertificate.Tree 33 := .leaf [(1914,box1354),(1848,box1405),(28875,box1404),(2409,box1406),(26961,box1388),(2442,box1407),(1518,box1408),(9900,box1409),(3333,box1410),(1914,box1411),(10758,box1412),(3564,box1413),(1485,box1414),(5478,box1415),(1188,box1416),(2178,box1417),(7095,box1418),(330,box1419),(1122,box1420),(12540,box1421),(297,box1422),(1584,box1423),(7392,box1424)] [] 28875
private theorem checked197 : leaf197.checkCount tally 6 906192 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 32 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf197 thresholdOK eq194 checked197
private theorem ok196 : SignCertificate.Excludes 32 6 pos194 neg193 := SignCertificate.splitExcludes box1404 (by decide) region1 ok197
private theorem ok194 : SignCertificate.Excludes 32 6 pos191 neg193 := SignCertificate.splitExcludes box1389 (by decide) ok196 ok195
private noncomputable def box1425 : List (Fin 33) := [1,4,7,10,13,19,32]
private noncomputable def pos199 := box1425 :: pos193
private noncomputable def neg199 := box1425 :: neg184
private noncomputable def mask199 : Nat := unionDigits% 33 1 1 seedMask [0,3,11,19,23,27,30] [0,5,10,14,22,27,31] [1,5,9,15,17,23,28] [2,5,9,11,13,19,29] [1,3,9,12,18,25,29] [3,7,9,12,16,19,22] [0,10,15,16,22,25,28] [1,4,7,10,13,19,32]
private theorem cached199 : fullMask 1 box1425 ||| mask193 = mask199 := by decide +kernel
private theorem eq199 : fullUnion 1 pos199 = mask199 := (congrArg (fun a => fullMask 1 box1425 ||| a) eq193).trans cached199
private noncomputable def box1426 : List (Fin 33) := [4,12,14,17,21,23,28]
private noncomputable def box1427 : List (Fin 33) := [5,9,13,17,21,23,28]
private noncomputable def box1428 : List (Fin 33) := [3,11,16,18,23,26,27]
private noncomputable def box1429 : List (Fin 33) := [2,9,12,15,22,26,31]
private noncomputable def box1430 : List (Fin 33) := [2,8,15,18,22,28,29]
private noncomputable def box1431 : List (Fin 33) := [3,8,12,17,23,25,29]
private noncomputable def box1432 : List (Fin 33) := [3,9,12,18,21,25,29]
private noncomputable def box1433 : List (Fin 33) := [3,5,11,16,22,29,31]
private noncomputable def box1434 : List (Fin 33) := [5,9,11,16,22,25,28]
private noncomputable def box1435 : List (Fin 33) := [2,8,11,16,22,27,31]
private noncomputable def box1436 : List (Fin 33) := [2,5,11,20,24,28,31]
private noncomputable def box1437 : List (Fin 33) := [3,4,16,18,23,28,31]
private noncomputable def box1438 : List (Fin 33) := [2,12,13,17,18,28,31]
private noncomputable def box1439 : List (Fin 33) := [3,5,14,18,23,25,31]
private noncomputable def box1440 : List (Fin 33) := [2,11,17,18,22,25,29]
private noncomputable def box1441 : List (Fin 33) := [5,10,14,17,18,27,28]
private noncomputable def box1442 : List (Fin 33) := [2,12,15,17,21,27,29]
private noncomputable def leaf200 : SignCertificate.Tree 33 := .leaf [(8778,box1354),(528,box1426),(3300,box1427),(8778,box1425),(330,box1428),(429,box1429),(858,box1430),(2508,box1431),(3498,box1432),(330,box1433),(1551,box1434),(5412,box1435),(66,box1436),(1155,box1437),(429,box1438),(957,box1439),(198,box1440),(891,box1441),(1386,box1442)] [] 8778
private theorem checked200 : leaf200.checkCount tally 6 906192 mask193 pos193 neg199 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 32 6 pos193 neg199 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf200 thresholdOK eq193 checked200
private noncomputable def box1443 : List (Fin 33) := [2,5,9,12,17,22,28]
private noncomputable def pos201 := box1443 :: pos199
private noncomputable def neg201 := box1443 :: neg184
private noncomputable def mask201 := fullMask 1 box1443 ||| mask199
private theorem eq201 : fullUnion 1 pos201 = mask201 := congrArg (fun a => fullMask 1 box1443 ||| a) eq199
private noncomputable def box1444 : List (Fin 33) := [1,7,14,18,21,28,32]
private noncomputable def box1445 : List (Fin 33) := [1,10,14,18,21,26,32]
private noncomputable def box1446 : List (Fin 33) := [4,8,13,15,16,26,32]
private noncomputable def box1447 : List (Fin 33) := [1,8,11,19,24,27,32]
private noncomputable def box1448 : List (Fin 33) := [3,4,11,17,26,27,32]
private noncomputable def box1449 : List (Fin 33) := [1,4,16,19,25,31,32]
private noncomputable def leaf202 : SignCertificate.Tree 33 := .leaf [(858,box1354),(1716,box1443),(33,box1444),(297,box1445),(132,box1446),(33,box1447),(33,box1448),(165,box1449)] [] 693
private theorem checked202 : leaf202.checkCount tally 6 906192 mask199 pos199 neg201 := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 32 6 pos199 neg201 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf202 thresholdOK eq199 checked202
private theorem ok201 : SignCertificate.Excludes 32 6 pos199 neg184 := SignCertificate.splitExcludes box1443 (by decide) region2 ok202
private theorem ok199 : SignCertificate.Excludes 32 6 pos193 neg184 := SignCertificate.splitExcludes box1425 (by decide) ok201 ok200
private theorem ok193 : SignCertificate.Excludes 32 6 pos191 neg184 := SignCertificate.splitExcludes box1388 (by decide) ok199 ok194
private theorem ok191 : SignCertificate.Excludes 32 6 pos189 neg184 := SignCertificate.splitExcludes box1375 (by decide) ok193 ok192
private theorem ok189 : SignCertificate.Excludes 32 6 pos187 neg184 := SignCertificate.splitExcludes box1367 (by decide) ok191 ok190
private theorem ok187 : SignCertificate.Excludes 32 6 pos185 neg184 := SignCertificate.splitExcludes box1361 (by decide) ok189 ok188
private theorem ok185 : SignCertificate.Excludes 32 6 pos114 neg184 := SignCertificate.splitExcludes box1355 (by decide) ok187 ok186
private noncomputable def box1450 : List (Fin 33) := [1,4,9,10,17,23,28]
private noncomputable def pos204 := box1450 :: pos184
private noncomputable def neg204 := box1450 :: seedNeg
private noncomputable def mask204 := fullMask 1 box1450 ||| mask184
private theorem eq204 : fullUnion 1 pos204 = mask204 := congrArg (fun a => fullMask 1 box1450 ||| a) eq184
private noncomputable def box1451 : List (Fin 33) := [0,8,15,20,26,30,32]
private noncomputable def pos205 := box1451 :: pos184
private noncomputable def neg205 := box1451 :: neg204
private noncomputable def mask205 := fullMask 1 box1451 ||| mask184
private theorem eq205 : fullUnion 1 pos205 = mask205 := congrArg (fun a => fullMask 1 box1451 ||| a) eq184
private noncomputable def box1452 : List (Fin 33) := [5,7,15,19,22,26,27]
private noncomputable def box1453 : List (Fin 33) := [6,11,17,18,21,22,27]
private noncomputable def box1454 : List (Fin 33) := [3,11,16,19,22,25,27]
private noncomputable def leaf206 : SignCertificate.Tree 33 := .leaf [(231,box1451),(627,box1450),(66,box1452),(66,box687),(33,box1453),(66,box1454)] [] 231
private theorem checked206 : leaf206.checkCount tally 6 906192 mask184 pos184 neg205 := by decide +kernel
private theorem ok206 : SignCertificate.Excludes 32 6 pos184 neg205 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf206 thresholdOK eq184 checked206
private noncomputable def box1455 : List (Fin 33) := [0,15,19,24,27,31,32]
private noncomputable def pos207 := box1455 :: pos205
private noncomputable def neg207 := box1455 :: neg204
private noncomputable def mask207 := fullMask 1 box1455 ||| mask205
private theorem eq207 : fullUnion 1 pos207 = mask207 := congrArg (fun a => fullMask 1 box1455 ||| a) eq205
private noncomputable def box1456 : List (Fin 33) := [3,6,8,14,20,25,29]
private noncomputable def box1457 : List (Fin 33) := [2,6,8,18,20,25,30]
private noncomputable def box1458 : List (Fin 33) := [3,6,8,16,17,26,30]
private noncomputable def box1459 : List (Fin 33) := [2,6,8,15,21,26,30]
private noncomputable def box1460 : List (Fin 33) := [3,12,13,17,18,22,26]
private noncomputable def box1461 : List (Fin 33) := [3,7,11,15,18,21,29]
private noncomputable def box1462 : List (Fin 33) := [6,7,12,15,18,22,26]
private noncomputable def box1463 : List (Fin 33) := [5,8,12,13,16,21,29]
private noncomputable def box1464 : List (Fin 33) := [6,8,10,14,21,22,26]
private noncomputable def box1465 : List (Fin 33) := [5,7,13,14,20,22,26]
private noncomputable def box1466 : List (Fin 33) := [3,6,11,13,16,25,30]
private noncomputable def box1467 : List (Fin 33) := [3,8,9,13,19,22,30]
private noncomputable def box1468 : List (Fin 33) := [2,8,12,16,19,21,30]
private noncomputable def box1469 : List (Fin 33) := [2,7,12,14,20,22,30]
private noncomputable def leaf208 : SignCertificate.Tree 33 := .leaf [(693,box1455),(990,box1450),(165,box1456),(66,box1457),(33,box1458),(165,box1459),(33,box1460),(198,box1461),(33,box1462),(33,box1463),(66,box1464),(363,box1465),(165,box1466),(99,box1467),(66,box1468),(99,box1469)] [] 693
private theorem checked208 : leaf208.checkCount tally 6 906192 mask205 pos205 neg207 := by decide +kernel
private theorem ok208 : SignCertificate.Excludes 32 6 pos205 neg207 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf208 thresholdOK eq205 checked208
private noncomputable def box1470 : List (Fin 33) := [1,6,8,11,20,22,26]
private noncomputable def box1471 : List (Fin 33) := [1,6,8,11,17,19,30]
private noncomputable def box1472 : List (Fin 33) := [2,4,7,10,15,22,27]
private noncomputable def box1473 : List (Fin 33) := [0,16,21,25,29,31,32]
private noncomputable def leaf209 : SignCertificate.Tree 33 := .leaf [(165,box1470),(99,box1471),(594,box1472),(231,box1473)] [] 231
private theorem checked209 : leaf209.checkCount tally 6 906192 mask207 pos207 neg204 := by decide +kernel
private theorem ok209 : SignCertificate.Excludes 32 6 pos207 neg204 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf209 thresholdOK eq207 checked209
private theorem ok207 : SignCertificate.Excludes 32 6 pos205 neg204 := SignCertificate.splitExcludes box1455 (by decide) ok209 ok208
private theorem ok205 : SignCertificate.Excludes 32 6 pos184 neg204 := SignCertificate.splitExcludes box1451 (by decide) ok207 ok206
private theorem ok204 : SignCertificate.Excludes 32 6 pos184 seedNeg := SignCertificate.splitExcludes box1450 (by decide) region3 ok205
private theorem ok184 : SignCertificate.Excludes 32 6 pos114 seedNeg := SignCertificate.splitExcludes box1354 (by decide) ok204 ok185
private theorem ok114 : SignCertificate.Excludes 32 6 pos0 seedNeg := SignCertificate.splitExcludes box869 (by decide) ok184 ok115
private theorem ok0 : SignCertificate.Excludes 32 6 seedPos seedNeg := SignCertificate.splitExcludes box4 (by decide) ok114 ok1

theorem region4 : SignCertificate.Excludes 32 6 [[1,4,8,12,15,19,23],[0,8,13,15,21,24,28],[0,3,6,11,18,25,31],[0,5,11,14,18,23,28]] [] := ok0

end MMSConjecture.N33K7
