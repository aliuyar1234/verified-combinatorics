import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N34K7.Part00001
import MMSConjecture.Certificates.N34K7.Part00004

namespace MMSConjecture.N34K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def seedPos : List (List (Fin 34)) := []
private noncomputable def seedNeg : List (List (Fin 34)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 34 1 1 zeroMask
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 33 6 ≤ 1107568 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 2689808 5
private noncomputable def box0 : List (Fin 34) := [0,5,9,13,17,23,31]
private noncomputable def pos0 := box0 :: seedPos
private noncomputable def neg0 := box0 :: seedNeg
private noncomputable def mask0 := fullMask 1 box0 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box0 ||| a) seedEq
private noncomputable def box1 : List (Fin 34) := [3,13,16,21,22,27,29]
private noncomputable def box2 : List (Fin 34) := [3,4,16,18,25,30,33]
private noncomputable def box3 : List (Fin 34) := [4,9,11,19,22,28,30]
private noncomputable def box4 : List (Fin 34) := [3,8,17,20,21,28,30]
private noncomputable def box5 : List (Fin 34) := [2,8,17,20,26,28,30]
private noncomputable def box6 : List (Fin 34) := [4,7,16,20,26,28,29]
private noncomputable def box7 : List (Fin 34) := [4,8,16,21,24,26,29]
private noncomputable def box8 : List (Fin 34) := [4,8,15,19,24,27,29]
private noncomputable def box9 : List (Fin 34) := [4,11,12,21,24,27,29]
private noncomputable def box10 : List (Fin 34) := [3,8,12,18,27,28,30]
private noncomputable def leaf1 : SignCertificate.Tree 34 := .leaf [(680,box0),(68,box1),(34,box2),(34,box3),(68,box4),(34,box5),(34,box6),(34,box7),(34,box8),(68,box9),(68,box10)] [] 238
private theorem checked1 : leaf1.checkCount tally 6 1107568 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 33 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box11 : List (Fin 34) := [0,4,8,19,21,27,31]
private noncomputable def pos2 := box11 :: pos0
private noncomputable def neg2 := box11 :: seedNeg
private noncomputable def mask2 := fullMask 1 box11 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box11 ||| a) eq0
private noncomputable def box12 : List (Fin 34) := [1,3,11,15,23,25,29]
private noncomputable def pos3 := box12 :: pos0
private noncomputable def neg3 := box12 :: neg2
private noncomputable def mask3 := fullMask 1 box12 ||| mask0
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box12 ||| a) eq0
private noncomputable def box13 : List (Fin 34) := [6,7,13,17,18,30,32]
private noncomputable def box14 : List (Fin 34) := [6,10,14,18,20,22,33]
private noncomputable def box15 : List (Fin 34) := [6,9,13,16,17,28,33]
private noncomputable def box16 : List (Fin 34) := [7,9,12,14,20,26,32]
private noncomputable def box17 : List (Fin 34) := [5,10,11,14,20,28,32]
private noncomputable def box18 : List (Fin 34) := [5,9,10,14,20,28,33]
private noncomputable def box19 : List (Fin 34) := [7,9,11,16,22,24,32]
private noncomputable def box20 : List (Fin 34) := [7,9,13,18,22,24,30]
private noncomputable def box21 : List (Fin 34) := [6,10,13,15,18,27,32]
private noncomputable def box22 : List (Fin 34) := [7,9,13,14,21,24,33]
private noncomputable def leaf4 : SignCertificate.Tree 34 := .leaf [(850,box11),(1292,box12),(102,box13),(374,box14),(238,box15),(136,box16),(68,box17),(68,box18),(68,box19),(34,box20),(204,box21),(34,box22)] [] 714
private theorem checked4 : leaf4.checkCount tally 6 1107568 mask0 pos0 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 33 6 pos0 neg3 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf4 thresholdOK eq0 checked4
private noncomputable def box23 : List (Fin 34) := [1,7,11,16,20,23,29]
private noncomputable def pos5 := box23 :: pos3
private noncomputable def neg5 := box23 :: neg2
private noncomputable def mask5 := fullMask 1 box23 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box23 ||| a) eq3
private noncomputable def box24 : List (Fin 34) := [4,9,10,14,24,26,33]
private noncomputable def box25 : List (Fin 34) := [3,6,13,14,25,28,33]
private noncomputable def box26 : List (Fin 34) := [3,6,14,15,26,28,32]
private noncomputable def box27 : List (Fin 34) := [5,10,12,17,18,26,32]
private noncomputable def box28 : List (Fin 34) := [5,10,13,15,18,25,33]
private noncomputable def leaf6 : SignCertificate.Tree 34 := .leaf [(34,box24),(578,box11),(884,box23),(170,box25),(272,box26),(102,box27),(272,box28)] [] 476
private theorem checked6 : leaf6.checkCount tally 6 1107568 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 33 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box29 : List (Fin 34) := [3,7,12,15,17,24,26]
private noncomputable def pos7 := box29 :: pos5
private noncomputable def neg7 := box29 :: neg2
private noncomputable def mask7 := fullMask 1 box29 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box29 ||| a) eq5
private noncomputable def box30 : List (Fin 34) := [2,6,16,18,25,27,32]
private noncomputable def box31 : List (Fin 34) := [2,8,12,14,26,28,33]
private noncomputable def box32 : List (Fin 34) := [2,10,13,14,21,30,33]
private noncomputable def leaf8 : SignCertificate.Tree 34 := .leaf [(442,box29),(34,box30),(544,box11),(34,box31),(102,box32)] [] 238
private theorem checked8 : leaf8.checkCount tally 6 1107568 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 33 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box33 : List (Fin 34) := [2,3,5,12,16,25,33]
private noncomputable def pos9 := box33 :: pos7
private noncomputable def neg9 := box33 :: neg2
private noncomputable def mask9 := fullMask 1 box33 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box33 ||| a) eq7
private noncomputable def box34 : List (Fin 34) := [6,11,14,17,18,28,30]
private noncomputable def box35 : List (Fin 34) := [6,11,15,18,22,24,29]
private noncomputable def box36 : List (Fin 34) := [1,10,13,17,24,30,32]
private noncomputable def box37 : List (Fin 34) := [9,11,13,17,20,26,29]
private noncomputable def box38 : List (Fin 34) := [6,10,14,16,23,26,29]
private noncomputable def box39 : List (Fin 34) := [1,10,14,18,23,28,32]
private noncomputable def box40 : List (Fin 34) := [10,12,14,15,23,24,30]
private noncomputable def box41 : List (Fin 34) := [6,9,12,18,20,26,30]
private noncomputable def box42 : List (Fin 34) := [6,11,13,15,24,25,30]
private noncomputable def box43 : List (Fin 34) := [9,12,15,17,20,23,30]
private noncomputable def leaf10 : SignCertificate.Tree 34 := .leaf [(374,box11),(238,box33),(34,box34),(102,box35),(34,box36),(34,box37),(102,box38),(68,box39),(34,box40),(34,box41),(68,box42),(34,box43)] [] 238
private theorem checked10 : leaf10.checkCount tally 6 1107568 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 33 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box44 : List (Fin 34) := [1,5,7,11,15,28,32]
private noncomputable def pos11 := box44 :: pos9
private noncomputable def neg11 := box44 :: neg2
private noncomputable def mask11 := fullMask 1 box44 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box44 ||| a) eq9
private noncomputable def box45 : List (Fin 34) := [3,10,14,19,21,26,30]
private noncomputable def box46 : List (Fin 34) := [3,9,15,19,24,25,30]
private noncomputable def box47 : List (Fin 34) := [2,10,16,17,22,24,33]
private noncomputable def box48 : List (Fin 34) := [2,9,15,18,22,24,33]
private noncomputable def box49 : List (Fin 34) := [6,10,14,18,22,24,29]
private noncomputable def box50 : List (Fin 34) := [6,9,14,18,21,25,29]
private noncomputable def box51 : List (Fin 34) := [9,10,12,17,23,25,29]
private noncomputable def box52 : List (Fin 34) := [6,11,13,16,20,25,30]
private noncomputable def box53 : List (Fin 34) := [3,6,14,17,23,25,33]
private noncomputable def box54 : List (Fin 34) := [3,9,14,17,24,26,30]
private noncomputable def box55 : List (Fin 34) := [3,12,13,17,23,26,30]
private noncomputable def box56 : List (Fin 34) := [3,9,13,17,21,24,33]
private noncomputable def box57 : List (Fin 34) := [3,9,11,14,23,26,33]
private noncomputable def box58 : List (Fin 34) := [3,12,14,20,23,26,29]
private noncomputable def box59 : List (Fin 34) := [2,11,14,20,24,26,30]
private noncomputable def box60 : List (Fin 34) := [6,10,13,19,23,24,29]
private noncomputable def box61 : List (Fin 34) := [2,9,16,18,20,25,33]
private noncomputable def leaf12 : SignCertificate.Tree 34 := .leaf [(952,box11),(68,box45),(1088,box44),(68,box46),(238,box47),(102,box48),(102,box49),(408,box50),(34,box51),(68,box52),(34,box53),(68,box54),(544,box55),(34,box56),(68,box57),(68,box58),(136,box59),(204,box60),(340,box61)] [] 952
private theorem checked12 : leaf12.checkCount tally 6 1107568 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 33 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box62 : List (Fin 34) := [1,6,11,12,15,23,33]
private noncomputable def pos13 := box62 :: pos11
private noncomputable def neg13 := box62 :: neg2
private noncomputable def mask13 := fullMask 1 box62 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box62 ||| a) eq11
private noncomputable def box63 : List (Fin 34) := [2,5,13,18,24,29,32]
private noncomputable def box64 : List (Fin 34) := [3,10,12,18,24,26,30]
private noncomputable def box65 : List (Fin 34) := [3,10,13,16,22,28,30]
private noncomputable def box66 : List (Fin 34) := [3,10,15,16,24,26,30]
private noncomputable def box67 : List (Fin 34) := [3,9,14,18,25,27,29]
private noncomputable def box68 : List (Fin 34) := [6,10,15,17,20,25,29]
private noncomputable def box69 : List (Fin 34) := [6,10,14,18,20,25,29]
private noncomputable def box70 : List (Fin 34) := [2,7,14,18,23,26,32]
private noncomputable def box71 : List (Fin 34) := [5,12,14,18,22,25,28]
private noncomputable def box72 : List (Fin 34) := [5,7,15,17,24,25,30]
private noncomputable def box73 : List (Fin 34) := [5,9,14,17,20,25,30]
private noncomputable def box74 : List (Fin 34) := [3,7,13,17,25,29,30]
private noncomputable def box75 : List (Fin 34) := [5,9,13,17,22,26,29]
private noncomputable def box76 : List (Fin 34) := [3,12,16,18,22,26,29]
private noncomputable def box77 : List (Fin 34) := [3,12,14,17,24,27,29]
private noncomputable def box78 : List (Fin 34) := [2,10,13,17,24,25,32]
private noncomputable def leaf14 : SignCertificate.Tree 34 := .leaf [(102,box63),(2380,box11),(272,box64),(510,box65),(1666,box62),(204,box66),(306,box67),(510,box68),(68,box69),(782,box70),(34,box71),(136,box72),(374,box73),(170,box74),(306,box75),(102,box76),(102,box77),(68,box78)] [] 1666
private theorem checked14 : leaf14.checkCount tally 6 1107568 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 33 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box79 : List (Fin 34) := [1,6,10,15,22,26,29]
private noncomputable def pos15 := box79 :: pos13
private noncomputable def neg15 := box79 :: neg2
private noncomputable def mask15 : Nat := unionDigits% 34 1 1 seedMask [0,5,9,13,17,23,31] [1,3,11,15,23,25,29] [1,7,11,16,20,23,29] [3,7,12,15,17,24,26] [2,3,5,12,16,25,33] [1,5,7,11,15,28,32] [1,6,11,12,15,23,33] [1,6,10,15,22,26,29]
private theorem cached15 : fullMask 1 box79 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box79 ||| a) eq13).trans cached15
private noncomputable def box80 : List (Fin 34) := [5,9,12,13,21,25,33]
private noncomputable def box81 : List (Fin 34) := [2,5,12,18,22,29,33]
private noncomputable def box82 : List (Fin 34) := [5,8,14,17,18,24,33]
private noncomputable def box83 : List (Fin 34) := [5,10,14,16,18,23,33]
private noncomputable def box84 : List (Fin 34) := [3,9,13,17,20,25,32]
private noncomputable def box85 : List (Fin 34) := [3,10,12,18,19,25,33]
private noncomputable def box86 : List (Fin 34) := [3,7,13,18,20,25,33]
private noncomputable def box87 : List (Fin 34) := [5,9,13,14,20,25,32]
private noncomputable def box88 : List (Fin 34) := [3,7,12,14,24,28,32]
private noncomputable def box89 : List (Fin 34) := [3,10,13,14,20,28,32]
private noncomputable def box90 : List (Fin 34) := [3,11,13,16,22,24,32]
private noncomputable def leaf16 : SignCertificate.Tree 34 := .leaf [(34,box80),(68,box81),(476,box11),(884,box79),(102,box82),(170,box83),(238,box84),(68,box85),(34,box86),(102,box87),(34,box88),(34,box89),(68,box90)] [] 476
private theorem checked16 : leaf16.checkCount tally 6 1107568 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 33 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box91 : List (Fin 34) := [3,6,11,14,17,23,30]
private noncomputable def pos17 := box91 :: pos15
private noncomputable def neg17 := box91 :: neg2
private noncomputable def mask17 := fullMask 1 box91 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box91 ||| a) eq15
private noncomputable def box92 : List (Fin 34) := [5,10,12,18,22,25,29]
private noncomputable def box93 : List (Fin 34) := [2,9,12,15,24,26,33]
private noncomputable def box94 : List (Fin 34) := [2,10,12,15,23,26,33]
private noncomputable def box95 : List (Fin 34) := [2,10,13,16,20,26,33]
private noncomputable def box96 : List (Fin 34) := [2,9,11,16,24,26,33]
private noncomputable def box97 : List (Fin 34) := [7,10,13,15,21,26,29]
private noncomputable def box98 : List (Fin 34) := [2,13,16,18,24,28,29]
private noncomputable def box99 : List (Fin 34) := [2,12,16,21,24,26,29]
private noncomputable def box100 : List (Fin 34) := [1,8,14,16,23,29,33]
private noncomputable def box101 : List (Fin 34) := [2,7,13,18,23,25,33]
private noncomputable def box102 : List (Fin 34) := [6,10,15,16,24,25,28]
private noncomputable def box103 : List (Fin 34) := [1,11,13,18,24,26,33]
private noncomputable def box104 : List (Fin 34) := [1,10,12,17,25,29,32]
private noncomputable def box105 : List (Fin 34) := [7,10,12,15,24,26,29]
private noncomputable def leaf18 : SignCertificate.Tree 34 := .leaf [(1190,box11),(102,box92),(918,box91),(34,box93),(34,box94),(238,box95),(68,box96),(102,box97),(170,box98),(34,box99),(136,box100),(136,box101),(68,box102),(68,box103),(34,box104),(136,box105)] [] 714
private theorem checked18 : leaf18.checkCount tally 6 1107568 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 33 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box106 : List (Fin 34) := [5,9,11,13,17,20,25]
private noncomputable def pos19 := box106 :: pos17
private noncomputable def neg19 := box106 :: neg2
private noncomputable def mask19 := fullMask 1 box106 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box106 ||| a) eq17
private noncomputable def box107 : List (Fin 34) := [2,3,15,18,25,31,33]
private noncomputable def box108 : List (Fin 34) := [2,6,11,15,24,29,33]
private noncomputable def box109 : List (Fin 34) := [1,7,13,16,26,28,33]
private noncomputable def box110 : List (Fin 34) := [2,7,15,18,24,29,30]
private noncomputable def box111 : List (Fin 34) := [3,10,14,16,23,26,30]
private noncomputable def box112 : List (Fin 34) := [1,10,14,16,24,28,32]
private noncomputable def box113 : List (Fin 34) := [2,3,17,21,24,29,33]
private noncomputable def box114 : List (Fin 34) := [1,6,12,18,23,30,33]
private noncomputable def box115 : List (Fin 34) := [3,7,12,16,23,28,31]
private noncomputable def box116 : List (Fin 34) := [3,7,12,14,23,29,32]
private noncomputable def leaf20 : SignCertificate.Tree 34 := .leaf [(340,box11),(272,box106),(34,box107),(68,box108),(68,box109),(102,box110),(102,box111),(34,box112),(34,box113),(34,box114),(34,box115),(34,box116)] [] 238
private theorem checked20 : leaf20.checkCount tally 6 1107568 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 33 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box117 : List (Fin 34) := [1,2,10,13,23,28,32]
private noncomputable def pos21 := box117 :: pos19
private noncomputable def neg21 := box117 :: neg2
private noncomputable def mask21 := fullMask 1 box117 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box117 ||| a) eq19
private noncomputable def box118 : List (Fin 34) := [3,7,16,17,24,26,30]
private noncomputable def box119 : List (Fin 34) := [6,7,15,18,22,25,29]
private noncomputable def box120 : List (Fin 34) := [5,10,11,15,18,25,33]
private noncomputable def box121 : List (Fin 34) := [6,12,14,16,20,24,29]
private noncomputable def box122 : List (Fin 34) := [5,9,12,17,22,24,30]
private noncomputable def box123 : List (Fin 34) := [5,9,12,16,22,25,30]
private noncomputable def box124 : List (Fin 34) := [7,9,12,17,20,26,29]
private noncomputable def box125 : List (Fin 34) := [6,7,11,16,18,26,33]
private noncomputable def box126 : List (Fin 34) := [5,9,14,15,20,26,30]
private noncomputable def box127 : List (Fin 34) := [3,6,14,17,20,25,33]
private noncomputable def box128 : List (Fin 34) := [3,7,15,17,20,25,32]
private noncomputable def box129 : List (Fin 34) := [5,9,11,16,18,25,33]
private noncomputable def box130 : List (Fin 34) := [3,12,14,17,22,26,29]
private noncomputable def box131 : List (Fin 34) := [3,11,15,18,21,24,30]
private noncomputable def leaf22 : SignCertificate.Tree 34 := .leaf [(238,box11),(34,box118),(68,box119),(34,box120),(68,box121),(272,box117),(68,box122),(34,box123),(34,box124),(68,box125),(68,box126),(34,box127),(34,box128),(34,box129),(34,box130),(34,box131)] [] 238
private theorem checked22 : leaf22.checkCount tally 6 1107568 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 33 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box132 : List (Fin 34) := [1,7,11,14,18,24,33]
private noncomputable def pos23 := box132 :: pos21
private noncomputable def neg23 := box132 :: neg2
private noncomputable def mask23 := fullMask 1 box132 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box132 ||| a) eq21
private noncomputable def box133 : List (Fin 34) := [5,10,13,16,22,26,28]
private noncomputable def box134 : List (Fin 34) := [3,6,15,16,23,25,32]
private noncomputable def box135 : List (Fin 34) := [6,9,12,15,20,26,30]
private noncomputable def box136 : List (Fin 34) := [3,6,11,17,23,26,32]
private noncomputable def box137 : List (Fin 34) := [2,6,13,17,20,29,32]
private noncomputable def box138 : List (Fin 34) := [5,9,12,17,21,25,29]
private noncomputable def box139 : List (Fin 34) := [2,9,14,17,23,26,30]
private noncomputable def box140 : List (Fin 34) := [3,10,12,17,23,25,30]
private noncomputable def box141 : List (Fin 34) := [3,10,15,17,22,25,29]
private noncomputable def box142 : List (Fin 34) := [5,9,13,15,23,26,29]
private noncomputable def box143 : List (Fin 34) := [2,5,13,16,25,28,32]
private noncomputable def box144 : List (Fin 34) := [2,6,15,17,27,29,30]
private noncomputable def box145 : List (Fin 34) := [3,5,12,16,23,28,32]
private noncomputable def box146 : List (Fin 34) := [5,6,13,16,22,28,30]
private noncomputable def box147 : List (Fin 34) := [3,9,12,20,23,26,29]
private noncomputable def box148 : List (Fin 34) := [2,9,13,16,23,29,30]
private noncomputable def box149 : List (Fin 34) := [6,9,13,16,20,25,29]
private noncomputable def leaf24 : SignCertificate.Tree 34 := .leaf [(1190,box132),(1530,box11),(238,box133),(102,box134),(442,box135),(136,box136),(170,box137),(68,box138),(136,box139),(238,box140),(408,box141),(68,box142),(306,box143),(34,box144),(136,box145),(136,box146),(170,box147),(204,box148),(68,box149)] [] 1190
private theorem checked24 : leaf24.checkCount tally 6 1107568 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 33 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box150 : List (Fin 34) := [3,11,13,14,17,24,29]
private noncomputable def pos25 := box150 :: pos23
private noncomputable def neg25 := box150 :: neg2
private noncomputable def mask25 := fullMask 1 box150 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box150 ||| a) eq23
private noncomputable def box151 : List (Fin 34) := [2,6,14,15,24,26,33]
private noncomputable def box152 : List (Fin 34) := [2,5,12,16,23,27,33]
private noncomputable def box153 : List (Fin 34) := [2,7,10,17,23,26,33]
private noncomputable def box154 : List (Fin 34) := [6,10,12,16,18,25,30]
private noncomputable def box155 : List (Fin 34) := [5,7,13,16,23,26,29]
private noncomputable def box156 : List (Fin 34) := [6,11,12,15,21,23,30]
private noncomputable def leaf26 : SignCertificate.Tree 34 := .leaf [(476,box11),(238,box150),(102,box151),(34,box152),(102,box153),(136,box154),(34,box155),(34,box156)] [] 238
private theorem checked26 : leaf26.checkCount tally 6 1107568 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 33 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box157 : List (Fin 34) := [7,10,12,15,18,23,26]
private noncomputable def pos27 := box157 :: pos25
private noncomputable def neg27 := box157 :: neg2
private noncomputable def mask27 := fullMask 1 box157 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box157 ||| a) eq25
private noncomputable def box158 : List (Fin 34) := [2,7,13,16,20,27,32]
private noncomputable def box159 : List (Fin 34) := [2,7,12,16,24,29,30]
private noncomputable def box160 : List (Fin 34) := [3,6,11,16,24,25,32]
private noncomputable def box161 : List (Fin 34) := [2,6,13,16,22,25,33]
private noncomputable def box162 : List (Fin 34) := [3,11,14,17,22,24,29]
private noncomputable def box163 : List (Fin 34) := [3,6,10,13,20,29,33]
private noncomputable def box164 : List (Fin 34) := [1,6,11,17,25,29,32]
private noncomputable def box165 : List (Fin 34) := [1,5,11,17,22,30,33]
private noncomputable def box166 : List (Fin 34) := [2,9,14,17,24,26,29]
private noncomputable def box167 : List (Fin 34) := [3,6,14,17,22,26,30]
private noncomputable def box168 : List (Fin 34) := [1,5,14,16,24,28,33]
private noncomputable def box169 : List (Fin 34) := [6,9,12,14,20,25,30]
private noncomputable def box170 : List (Fin 34) := [1,9,14,15,20,29,33]
private noncomputable def box171 : List (Fin 34) := [2,5,9,13,25,30,33]
private noncomputable def box172 : List (Fin 34) := [2,5,12,18,25,28,30]
private noncomputable def box173 : List (Fin 34) := [1,8,13,18,24,29,30]
private noncomputable def box174 : List (Fin 34) := [2,6,13,17,23,28,30]
private noncomputable def box175 : List (Fin 34) := [3,10,15,16,20,25,30]
private noncomputable def box176 : List (Fin 34) := [2,7,14,16,20,25,33]
private noncomputable def box177 : List (Fin 34) := [3,9,11,16,20,25,32]
private noncomputable def box178 : List (Fin 34) := [2,5,13,14,21,29,33]
private noncomputable def box179 : List (Fin 34) := [3,6,11,14,22,28,32]
private noncomputable def box180 : List (Fin 34) := [2,5,12,14,24,30,32]
private noncomputable def leaf28 : SignCertificate.Tree 34 := .leaf [(2686,box158),(5508,box159),(64566,box157),(97206,box11),(8398,box160),(5984,box161),(16218,box162),(9146,box163),(13260,box164),(7548,box165),(2380,box166),(9214,box167),(18904,box168),(714,box169),(7888,box170),(9044,box171),(4080,box172),(7514,box173),(27540,box174),(3706,box175),(3400,box176),(27574,box177),(14246,box178),(1904,box179),(1292,box180)] [] 76160
private theorem checked28 : leaf28.checkCount tally 6 1107568 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 33 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box181 : List (Fin 34) := [3,6,9,16,18,29,32]
private noncomputable def box182 : List (Fin 34) := [5,9,11,13,18,24,33]
private noncomputable def box183 : List (Fin 34) := [5,8,10,12,20,24,33]
private noncomputable def box184 : List (Fin 34) := [4,9,12,13,22,23,32]
private noncomputable def box185 : List (Fin 34) := [6,8,10,13,22,23,32]
private noncomputable def box186 : List (Fin 34) := [0,6,15,20,24,26,32]
private noncomputable def box187 : List (Fin 34) := [3,9,14,17,20,24,29]
private noncomputable def box188 : List (Fin 34) := [1,12,15,18,22,25,29]
private noncomputable def box189 : List (Fin 34) := [1,9,14,17,24,27,29]
private noncomputable def box190 : List (Fin 34) := [1,11,16,20,22,25,28]
private noncomputable def box191 : List (Fin 34) := [3,6,9,13,22,26,33]
private noncomputable def box192 : List (Fin 34) := [3,7,10,13,21,25,33]
private noncomputable def box193 : List (Fin 34) := [3,7,11,14,22,26,31]
private noncomputable def box194 : List (Fin 34) := [2,5,12,18,23,26,30]
private noncomputable def box195 : List (Fin 34) := [2,6,14,16,17,28,33]
private noncomputable def box196 : List (Fin 34) := [2,7,11,16,20,26,32]
private noncomputable def box197 : List (Fin 34) := [2,7,11,17,21,27,30]
private noncomputable def box198 : List (Fin 34) := [5,6,11,16,20,26,30]
private noncomputable def box199 : List (Fin 34) := [3,6,14,15,20,28,30]
private noncomputable def box200 : List (Fin 34) := [4,6,12,15,16,30,32]
private noncomputable def box201 : List (Fin 34) := [4,5,10,15,24,28,30]
private noncomputable def leaf29 : SignCertificate.Tree 34 := .leaf [(816,box181),(6222,box182),(238,box183),(1394,box184),(5168,box185),(306,box186),(7378,box187),(15844,box188),(10268,box189),(2142,box190),(5202,box191),(10574,box192),(1734,box193),(28560,box11),(5678,box194),(6324,box195),(13736,box196),(2822,box197),(1904,box198),(2856,box199),(5406,box200),(4148,box201)] [] 28560
private theorem checked29 : leaf29.checkCount tally 6 1107568 mask27 pos27 neg2 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 33 6 pos27 neg2 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf29 thresholdOK eq27 checked29
private theorem ok27 : SignCertificate.Excludes 33 6 pos25 neg2 := SignCertificate.splitExcludes box157 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 33 6 pos23 neg2 := SignCertificate.splitExcludes box150 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 33 6 pos21 neg2 := SignCertificate.splitExcludes box132 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 33 6 pos19 neg2 := SignCertificate.splitExcludes box117 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 33 6 pos17 neg2 := SignCertificate.splitExcludes box106 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 33 6 pos15 neg2 := SignCertificate.splitExcludes box91 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 33 6 pos13 neg2 := SignCertificate.splitExcludes box79 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 33 6 pos11 neg2 := SignCertificate.splitExcludes box62 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 33 6 pos9 neg2 := SignCertificate.splitExcludes box44 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 33 6 pos7 neg2 := SignCertificate.splitExcludes box33 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 33 6 pos5 neg2 := SignCertificate.splitExcludes box29 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 33 6 pos3 neg2 := SignCertificate.splitExcludes box23 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 33 6 pos0 neg2 := SignCertificate.splitExcludes box12 (by decide) ok5 ok4
private noncomputable def box202 : List (Fin 34) := [0,7,11,14,18,24,27]
private noncomputable def pos30 := box202 :: pos2
private noncomputable def neg30 := box202 :: seedNeg
private noncomputable def mask30 := fullMask 1 box202 ||| mask2
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box202 ||| a) eq2
private noncomputable def box203 : List (Fin 34) := [2,4,17,21,24,31,33]
private noncomputable def box204 : List (Fin 34) := [4,5,12,18,23,29,32]
private noncomputable def box205 : List (Fin 34) := [3,5,13,22,23,28,32]
private noncomputable def box206 : List (Fin 34) := [2,6,9,21,26,30,33]
private noncomputable def box207 : List (Fin 34) := [4,5,10,17,23,30,33]
private noncomputable def box208 : List (Fin 34) := [4,6,9,17,21,32,33]
private noncomputable def box209 : List (Fin 34) := [3,6,14,18,22,30,31]
private noncomputable def box210 : List (Fin 34) := [3,6,10,21,22,31,32]
private noncomputable def leaf31 : SignCertificate.Tree 34 := .leaf [(646,box202),(34,box203),(34,box204),(68,box205),(34,box206),(136,box207),(34,box208),(68,box209),(102,box210)] [] 238
private theorem checked31 : leaf31.checkCount tally 6 1107568 mask2 pos2 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 33 6 pos2 neg30 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf31 thresholdOK eq2 checked31
private noncomputable def box211 : List (Fin 34) := [1,4,8,12,16,20,24]
private noncomputable def pos32 := box211 :: pos30
private noncomputable def neg32 := box211 :: seedNeg
private noncomputable def mask32 := fullMask 1 box211 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box211 ||| a) eq30
private noncomputable def box212 : List (Fin 34) := [0,28,29,30,31,32,33]
private noncomputable def leaf33 : SignCertificate.Tree 34 := .leaf [(238,box212),(918,box211)] [] 238
private theorem checked33 : leaf33.checkCount tally 6 1107568 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 33 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box213 : List (Fin 34) := [0,7,11,18,21,27,31]
private noncomputable def pos34 := box213 :: pos32
private noncomputable def neg34 := box213 :: seedNeg
private noncomputable def mask34 := fullMask 1 box213 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box213 ||| a) eq32
private noncomputable def box214 : List (Fin 34) := [2,5,9,15,17,24,29]
private noncomputable def pos35 := box214 :: pos32
private noncomputable def neg35 := box214 :: neg34
private noncomputable def mask35 := fullMask 1 box214 ||| mask32
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box214 ||| a) eq32
private noncomputable def box215 : List (Fin 34) := [3,7,15,17,22,24,33]
private noncomputable def box216 : List (Fin 34) := [4,10,13,14,19,26,33]
private noncomputable def box217 : List (Fin 34) := [3,4,19,24,26,27,33]
private noncomputable def leaf36 : SignCertificate.Tree 34 := .leaf [(34,box215),(952,box213),(306,box216),(952,box214),(68,box217)] [] 476
private theorem checked36 : leaf36.checkCount tally 6 1107568 mask32 pos32 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 33 6 pos32 neg35 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf36 thresholdOK eq32 checked36
private noncomputable def box218 : List (Fin 34) := [1,3,5,9,23,25,32]
private noncomputable def pos37 := box218 :: pos35
private noncomputable def neg37 := box218 :: neg34
private noncomputable def mask37 := fullMask 1 box218 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box218 ||| a) eq35
private noncomputable def box219 : List (Fin 34) := [2,6,13,17,22,28,33]
private noncomputable def box220 : List (Fin 34) := [6,11,12,18,19,27,30]
private noncomputable def box221 : List (Fin 34) := [6,11,13,17,20,27,29]
private noncomputable def box222 : List (Fin 34) := [11,14,15,18,21,22,30]
private noncomputable def box223 : List (Fin 34) := [12,14,16,19,20,22,30]
private noncomputable def box224 : List (Fin 34) := [6,10,14,16,21,26,29]
private noncomputable def box225 : List (Fin 34) := [10,14,15,17,19,25,29]
private noncomputable def box226 : List (Fin 34) := [4,14,15,17,19,27,30]
private noncomputable def box227 : List (Fin 34) := [8,12,16,17,20,24,29]
private noncomputable def box228 : List (Fin 34) := [10,14,15,17,22,24,28]
private noncomputable def box229 : List (Fin 34) := [9,10,13,15,19,28,30]
private noncomputable def box230 : List (Fin 34) := [2,8,13,16,20,29,33]
private noncomputable def box231 : List (Fin 34) := [4,8,14,17,22,26,30]
private noncomputable def box232 : List (Fin 34) := [7,10,14,15,20,26,30]
private noncomputable def box233 : List (Fin 34) := [7,12,15,16,22,27,28]
private noncomputable def box234 : List (Fin 34) := [7,8,13,15,21,28,30]
private noncomputable def leaf38 : SignCertificate.Tree 34 := .leaf [(102,box219),(3808,box213),(136,box220),(680,box221),(6392,box218),(714,box222),(782,box223),(306,box224),(578,box225),(986,box226),(1122,box227),(102,box228),(476,box229),(1122,box230),(238,box231),(102,box232),(476,box233),(374,box234)] [] 3808
private theorem checked38 : leaf38.checkCount tally 6 1107568 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 33 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box235 : List (Fin 34) := [1,2,6,10,16,28,33]
private noncomputable def pos39 := box235 :: pos37
private noncomputable def neg39 := box235 :: neg34
private noncomputable def mask39 := fullMask 1 box235 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box235 ||| a) eq37
private noncomputable def box236 : List (Fin 34) := [5,9,11,15,20,26,32]
private noncomputable def box237 : List (Fin 34) := [3,11,13,19,23,25,30]
private noncomputable def box238 : List (Fin 34) := [4,9,14,20,22,24,30]
private noncomputable def box239 : List (Fin 34) := [4,11,15,17,22,24,30]
private noncomputable def box240 : List (Fin 34) := [5,8,14,19,23,25,29]
private noncomputable def box241 : List (Fin 34) := [5,8,12,15,21,25,32]
private noncomputable def box242 : List (Fin 34) := [4,8,15,18,24,26,29]
private noncomputable def box243 : List (Fin 34) := [3,8,13,15,23,26,32]
private noncomputable def box244 : List (Fin 34) := [3,5,12,20,23,29,32]
private noncomputable def box245 : List (Fin 34) := [5,9,13,18,20,25,30]
private noncomputable def box246 : List (Fin 34) := [3,8,13,17,20,26,32]
private noncomputable def box247 : List (Fin 34) := [3,9,14,18,22,26,30]
private noncomputable def box248 : List (Fin 34) := [4,9,13,14,24,25,32]
private noncomputable def box249 : List (Fin 34) := [5,10,14,17,22,25,29]
private noncomputable def box250 : List (Fin 34) := [5,11,13,17,22,25,29]
private noncomputable def leaf40 : SignCertificate.Tree 34 := .leaf [(476,box235),(34,box236),(476,box213),(68,box237),(136,box238),(204,box239),(238,box240),(34,box241),(102,box242),(102,box243),(68,box244),(34,box245),(204,box246),(34,box247),(34,box248),(34,box249),(34,box250)] [] 476
private theorem checked40 : leaf40.checkCount tally 6 1107568 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 33 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box251 : List (Fin 34) := [1,5,12,16,19,23,29]
private noncomputable def pos41 := box251 :: pos39
private noncomputable def neg41 := box251 :: neg34
private noncomputable def mask41 : Nat := unionDigits% 34 1 1 seedMask [0,5,9,13,17,23,31] [0,4,8,19,21,27,31] [0,7,11,14,18,24,27] [1,4,8,12,16,20,24] [2,5,9,15,17,24,29] [1,3,5,9,23,25,32] [1,2,6,10,16,28,33] [1,5,12,16,19,23,29]
private theorem cached41 : fullMask 1 box251 ||| mask39 = mask41 := by decide +kernel
private theorem eq41 : fullUnion 1 pos41 = mask41 := (congrArg (fun a => fullMask 1 box251 ||| a) eq39).trans cached41
private noncomputable def box252 : List (Fin 34) := [4,8,10,14,24,28,32]
private noncomputable def box253 : List (Fin 34) := [3,9,13,15,21,26,32]
private noncomputable def box254 : List (Fin 34) := [3,9,13,14,21,26,33]
private noncomputable def box255 : List (Fin 34) := [3,8,13,15,20,26,33]
private noncomputable def box256 : List (Fin 34) := [3,7,14,15,25,26,32]
private noncomputable def box257 : List (Fin 34) := [3,4,17,21,25,29,32]
private noncomputable def box258 : List (Fin 34) := [3,4,10,23,26,31,33]
private noncomputable def box259 : List (Fin 34) := [3,9,10,15,22,27,33]
private noncomputable def box260 : List (Fin 34) := [2,8,9,22,25,28,33]
private noncomputable def box261 : List (Fin 34) := [3,6,9,21,26,27,33]
private noncomputable def box262 : List (Fin 34) := [4,8,9,23,24,26,32]
private noncomputable def leaf42 : SignCertificate.Tree 34 := .leaf [(272,box252),(714,box213),(1394,box251),(68,box253),(68,box254),(136,box255),(136,box256),(34,box257),(68,box258),(374,box259),(34,box260),(34,box261),(136,box262)] [] 714
private theorem checked42 : leaf42.checkCount tally 6 1107568 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 33 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box263 : List (Fin 34) := [1,5,9,16,22,25,28]
private noncomputable def pos43 := box263 :: pos41
private noncomputable def neg43 := box263 :: neg34
private noncomputable def mask43 := fullMask 1 box263 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box263 ||| a) eq41
private noncomputable def box264 : List (Fin 34) := [3,11,13,19,20,24,32]
private noncomputable def box265 : List (Fin 34) := [4,9,13,15,19,26,32]
private noncomputable def box266 : List (Fin 34) := [3,8,11,15,20,27,33]
private noncomputable def box267 : List (Fin 34) := [4,11,14,15,20,24,32]
private noncomputable def box268 : List (Fin 34) := [3,8,12,13,24,30,32]
private noncomputable def box269 : List (Fin 34) := [4,8,11,14,19,28,33]
private noncomputable def box270 : List (Fin 34) := [3,8,11,14,19,32,33]
private noncomputable def box271 : List (Fin 34) := [3,4,14,19,25,28,33]
private noncomputable def box272 : List (Fin 34) := [3,4,12,20,23,31,33]
private noncomputable def box273 : List (Fin 34) := [3,8,13,18,23,24,32]
private noncomputable def box274 : List (Fin 34) := [3,7,12,15,19,30,33]
private noncomputable def leaf44 : SignCertificate.Tree 34 := .leaf [(1190,box213),(2380,box263),(204,box264),(34,box265),(306,box266),(612,box267),(34,box268),(374,box269),(102,box270),(102,box271),(68,box272),(136,box273),(238,box274)] [] 1190
private theorem checked44 : leaf44.checkCount tally 6 1107568 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 33 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=2689808) (steps:=5) leaf44 thresholdOK eq41 checked44
private theorem ok43 : SignCertificate.Excludes 33 6 pos41 neg34 := SignCertificate.splitExcludes box263 (by decide) region1 ok44
private theorem ok41 : SignCertificate.Excludes 33 6 pos39 neg34 := SignCertificate.splitExcludes box251 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 33 6 pos37 neg34 := SignCertificate.splitExcludes box235 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 33 6 pos35 neg34 := SignCertificate.splitExcludes box218 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 33 6 pos32 neg34 := SignCertificate.splitExcludes box214 (by decide) ok37 ok36
private theorem ok34 : SignCertificate.Excludes 33 6 pos32 seedNeg := SignCertificate.splitExcludes box213 (by decide) region4 ok35
private theorem ok32 : SignCertificate.Excludes 33 6 pos30 seedNeg := SignCertificate.splitExcludes box211 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 33 6 pos2 seedNeg := SignCertificate.splitExcludes box202 (by decide) ok32 ok31
private theorem ok2 : SignCertificate.Excludes 33 6 pos0 seedNeg := SignCertificate.splitExcludes box11 (by decide) ok30 ok3
private theorem ok0 : SignCertificate.Excludes 33 6 seedPos seedNeg := SignCertificate.splitExcludes box0 (by decide) ok2 ok1

theorem region5 : SignCertificate.Excludes 33 6 [] [] := ok0

end MMSConjecture.N34K7
