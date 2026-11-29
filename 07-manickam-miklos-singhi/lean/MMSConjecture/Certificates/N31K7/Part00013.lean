import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N31K7.Part00009
import MMSConjecture.Certificates.N31K7.Part00010
import MMSConjecture.Certificates.N31K7.Part00012

namespace MMSConjecture.N31K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 31) := [1,4,7,10,15,19,26]
private noncomputable def box1 : List (Fin 31) := [0,3,8,14,17,27,30]
private noncomputable def box2 : List (Fin 31) := [2,5,8,13,14,20,23]
private noncomputable def box3 : List (Fin 31) := [0,6,13,17,22,25,27]
private noncomputable def box4 : List (Fin 31) := [0,6,11,16,19,24,28]
private noncomputable def box5 : List (Fin 31) := [0,5,12,14,17,25,28]
private noncomputable def box6 : List (Fin 31) := [0,3,6,10,15,23,29]
private noncomputable def box7 : List (Fin 31) := [0,4,7,15,18,23,26]
private noncomputable def box8 : List (Fin 31) := [1,4,7,11,14,18,21]
private noncomputable def box9 : List (Fin 31) := [0,6,8,12,16,20,27]
private noncomputable def seedPos : List (List (Fin 31)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9]
private noncomputable def seedNeg : List (List (Fin 31)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 31 1 1 zeroMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [0,5,12,14,17,25,28] [0,6,11,16,19,24,28] [0,6,13,17,22,25,27] [2,5,8,13,14,20,23] [0,3,8,14,17,27,30] [1,4,7,10,15,19,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 30 6 ≤ 593775 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1314788 5
private noncomputable def box10 : List (Fin 31) := [0,9,12,17,22,24,27]
private noncomputable def pos0 := box10 :: seedPos
private noncomputable def neg0 := box10 :: seedNeg
private noncomputable def mask0 := fullMask 1 box10 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box10 ||| a) seedEq
private noncomputable def box11 : List (Fin 31) := [1,4,7,11,19,23,26]
private noncomputable def pos1 := box11 :: seedPos
private noncomputable def neg1 := box11 :: neg0
private noncomputable def mask1 := fullMask 1 box11 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 31) := [3,4,10,15,21,29,30]
private noncomputable def box13 : List (Fin 31) := [2,6,10,17,24,25,29]
private noncomputable def box14 : List (Fin 31) := [2,6,10,16,18,29,30]
private noncomputable def box15 : List (Fin 31) := [6,7,8,19,21,23,29]
private noncomputable def box16 : List (Fin 31) := [3,7,8,15,22,24,30]
private noncomputable def box17 : List (Fin 31) := [4,6,13,16,19,21,30]
private noncomputable def box18 : List (Fin 31) := [6,9,12,14,16,21,30]
private noncomputable def box19 : List (Fin 31) := [3,9,14,16,18,21,29]
private noncomputable def box20 : List (Fin 31) := [3,7,12,15,18,23,29]
private noncomputable def box21 : List (Fin 31) := [2,6,12,14,18,29,30]
private noncomputable def box22 : List (Fin 31) := [3,6,10,15,17,27,30]
private noncomputable def box23 : List (Fin 31) := [3,6,12,15,16,29,30]
private noncomputable def box24 : List (Fin 31) := [3,6,11,15,18,24,30]
private noncomputable def leaf2 : SignCertificate.Tree 31 := .leaf [(434,box12),(31,box13),(31,box14),(7161,box10),(465,box15),(62,box16),(12927,box11),(961,box17),(1643,box18),(3627,box19),(341,box20),(1333,box21),(1395,box22),(899,box23),(403,box24)] [] 7161
private theorem checked2 : leaf2.checkCount tally 6 593775 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 30 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box25 : List (Fin 31) := [2,4,6,10,15,20,29]
private noncomputable def pos3 := box25 :: pos1
private noncomputable def neg3 := box25 :: neg0
private noncomputable def mask3 := fullMask 1 box25 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 31) := [4,8,13,17,19,24,26]
private noncomputable def box27 : List (Fin 31) := [6,8,11,16,19,24,26]
private noncomputable def box28 : List (Fin 31) := [7,8,14,16,18,23,26]
private noncomputable def box29 : List (Fin 31) := [1,8,17,18,25,27,28]
private noncomputable def box30 : List (Fin 31) := [1,8,14,17,20,25,30]
private noncomputable def box31 : List (Fin 31) := [3,8,14,19,20,25,26]
private noncomputable def leaf4 : SignCertificate.Tree 31 := .leaf [(372,box10),(403,box25),(31,box26),(31,box27),(31,box28),(31,box29),(31,box30),(31,box31)] [] 217
private theorem checked4 : leaf4.checkCount tally 6 593775 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 30 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box32 : List (Fin 31) := [0,8,11,12,19,24,29]
private noncomputable def pos5 := box32 :: pos3
private noncomputable def neg5 := box32 :: neg0
private noncomputable def mask5 := fullMask 1 box32 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box32 ||| a) eq3
private noncomputable def box33 : List (Fin 31) := [3,4,6,15,17,21,26]
private noncomputable def pos6 := box33 :: pos3
private noncomputable def neg6 := box33 :: neg5
private noncomputable def mask6 := fullMask 1 box33 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box33 ||| a) eq3
private noncomputable def box34 : List (Fin 31) := [2,9,14,16,21,23,28]
private noncomputable def box35 : List (Fin 31) := [2,5,10,14,23,27,30]
private noncomputable def box36 : List (Fin 31) := [2,7,10,19,20,23,30]
private noncomputable def box37 : List (Fin 31) := [2,7,10,17,23,27,28]
private noncomputable def box38 : List (Fin 31) := [1,7,10,16,23,27,30]
private noncomputable def box39 : List (Fin 31) := [2,10,12,15,20,25,28]
private noncomputable def leaf7 : SignCertificate.Tree 31 := .leaf [(310,box33),(341,box32),(62,box10),(62,box34),(31,box35),(31,box36),(62,box37),(31,box38),(31,box39)] [] 217
private theorem checked7 : leaf7.checkCount tally 6 593775 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 30 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box40 : List (Fin 31) := [1,5,13,15,17,20,23]
private noncomputable def pos8 := box40 :: pos6
private noncomputable def neg8 := box40 :: neg5
private noncomputable def mask8 := fullMask 1 box40 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box40 ||| a) eq6
private noncomputable def box41 : List (Fin 31) := [4,7,9,14,22,25,28]
private noncomputable def box42 : List (Fin 31) := [2,7,9,13,21,27,30]
private noncomputable def box43 : List (Fin 31) := [2,4,10,18,22,27,30]
private noncomputable def box44 : List (Fin 31) := [3,4,9,16,24,27,30]
private noncomputable def box45 : List (Fin 31) := [3,7,10,14,22,25,28]
private noncomputable def box46 : List (Fin 31) := [3,6,10,16,21,26,28]
private noncomputable def box47 : List (Fin 31) := [4,7,9,18,21,26,27]
private noncomputable def box48 : List (Fin 31) := [2,4,9,18,26,27,30]
private noncomputable def box49 : List (Fin 31) := [3,6,7,17,25,26,30]
private noncomputable def leaf9 : SignCertificate.Tree 31 := .leaf [(217,box32),(279,box40),(62,box41),(62,box42),(62,box43),(31,box44),(31,box45),(124,box46),(31,box47),(31,box48),(31,box49)] [] 217
private theorem checked9 : leaf9.checkCount tally 6 593775 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 30 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf9 thresholdOK eq6 checked9
private theorem ok8 : SignCertificate.Excludes 30 6 pos6 neg5 := SignCertificate.splitExcludes box40 (by decide) region9 ok9
private theorem ok6 : SignCertificate.Excludes 30 6 pos3 neg5 := SignCertificate.splitExcludes box33 (by decide) ok8 ok7
private noncomputable def box50 : List (Fin 31) := [1,3,10,15,18,20,25]
private noncomputable def pos11 := box50 :: pos5
private noncomputable def neg11 := box50 :: neg0
private noncomputable def mask11 := fullMask 1 box50 ||| mask5
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box50 ||| a) eq5
private noncomputable def box51 : List (Fin 31) := [3,5,13,14,20,26,29]
private noncomputable def box52 : List (Fin 31) := [2,6,10,14,19,28,30]
private noncomputable def box53 : List (Fin 31) := [2,7,8,14,22,28,30]
private noncomputable def box54 : List (Fin 31) := [5,8,10,13,16,26,29]
private noncomputable def box55 : List (Fin 31) := [5,8,11,14,15,28,29]
private noncomputable def box56 : List (Fin 31) := [5,7,10,14,16,26,29]
private noncomputable def box57 : List (Fin 31) := [3,6,8,13,21,27,30]
private noncomputable def box58 : List (Fin 31) := [5,6,12,13,19,22,30]
private noncomputable def box59 : List (Fin 31) := [5,6,8,14,18,27,30]
private noncomputable def box60 : List (Fin 31) := [5,6,7,13,22,29,30]
private noncomputable def box61 : List (Fin 31) := [5,7,8,14,23,27,28]
private noncomputable def leaf12 : SignCertificate.Tree 31 := .leaf [(31,box51),(744,box50),(434,box10),(31,box52),(93,box53),(31,box54),(31,box55),(62,box56),(93,box57),(62,box58),(31,box59),(124,box60),(155,box61)] [] 434
private theorem checked12 : leaf12.checkCount tally 6 593775 mask5 pos5 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 30 6 pos5 neg11 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf12 thresholdOK eq5 checked12
private noncomputable def box62 : List (Fin 31) := [3,6,7,10,14,18,23]
private noncomputable def pos13 := box62 :: pos11
private noncomputable def neg13 := box62 :: neg0
private noncomputable def mask13 := fullMask 1 box62 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box62 ||| a) eq11
private noncomputable def box63 : List (Fin 31) := [2,5,13,16,20,28,29]
private noncomputable def box64 : List (Fin 31) := [1,5,14,19,22,26,30]
private noncomputable def box65 : List (Fin 31) := [1,8,11,20,21,28,29]
private noncomputable def box66 : List (Fin 31) := [1,4,11,21,26,28,30]
private noncomputable def box67 : List (Fin 31) := [1,10,13,18,20,26,29]
private noncomputable def box68 : List (Fin 31) := [1,4,16,21,25,26,30]
private noncomputable def box69 : List (Fin 31) := [1,9,14,16,21,24,30]
private noncomputable def box70 : List (Fin 31) := [2,4,15,18,20,26,30]
private noncomputable def box71 : List (Fin 31) := [2,4,12,18,21,26,30]
private noncomputable def leaf14 : SignCertificate.Tree 31 := .leaf [(310,box62),(217,box10),(155,box63),(62,box64),(31,box65),(31,box66),(31,box67),(31,box68),(31,box69),(31,box70),(31,box71)] [] 217
private theorem checked14 : leaf14.checkCount tally 6 593775 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 30 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box72 : List (Fin 31) := [0,2,9,18,23,27,29]
private noncomputable def pos15 := box72 :: pos13
private noncomputable def neg15 := box72 :: neg0
private noncomputable def mask15 := fullMask 1 box72 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box72 ||| a) eq13
private noncomputable def box73 : List (Fin 31) := [1,6,11,13,17,22,25]
private noncomputable def pos16 := box73 :: pos13
private noncomputable def neg16 := box73 :: neg15
private noncomputable def mask16 := fullMask 1 box73 ||| mask13
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box73 ||| a) eq13
private noncomputable def box74 : List (Fin 31) := [4,7,9,15,23,26,27]
private noncomputable def box75 : List (Fin 31) := [4,5,8,17,22,24,30]
private noncomputable def box76 : List (Fin 31) := [4,5,9,16,20,26,29]
private noncomputable def box77 : List (Fin 31) := [4,8,12,15,19,21,28]
private noncomputable def box78 : List (Fin 31) := [6,8,10,15,20,21,28]
private noncomputable def box79 : List (Fin 31) := [5,7,15,16,20,21,27]
private noncomputable def box80 : List (Fin 31) := [8,10,14,15,16,22,27]
private noncomputable def box81 : List (Fin 31) := [4,5,8,15,20,26,30]
private noncomputable def box82 : List (Fin 31) := [4,8,10,14,16,26,29]
private noncomputable def leaf17 : SignCertificate.Tree 31 := .leaf [(31,box74),(1240,box72),(1612,box73),(31,box75),(93,box76),(341,box77),(93,box78),(372,box79),(31,box80),(124,box81),(248,box82)] [(372,box3)] 868
private theorem checked17 : leaf17.checkCount tally 6 593775 mask13 pos13 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 30 6 pos13 neg16 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf17 thresholdOK eq13 checked17
private noncomputable def box83 : List (Fin 31) := [4,6,10,13,16,20,22]
private noncomputable def pos18 := box83 :: pos16
private noncomputable def neg18 := box83 :: neg15
private noncomputable def mask18 := fullMask 1 box83 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box83 ||| a) eq16
private noncomputable def box84 : List (Fin 31) := [1,8,12,15,21,26,30]
private noncomputable def box85 : List (Fin 31) := [3,6,8,14,21,25,30]
private noncomputable def box86 : List (Fin 31) := [1,8,15,18,23,26,28]
private noncomputable def box87 : List (Fin 31) := [3,8,11,14,19,24,28]
private noncomputable def leaf19 : SignCertificate.Tree 31 := .leaf [(341,box72),(434,box83),(62,box84),(31,box85),(31,box86),(62,box87)] [] 217
private theorem checked19 : leaf19.checkCount tally 6 593775 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 30 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box88 : List (Fin 31) := [0,3,7,17,20,27,30]
private noncomputable def pos20 := box88 :: pos18
private noncomputable def neg20 := box88 :: neg15
private noncomputable def mask20 : Nat := unionDigits% 31 1 1 seedMask [1,4,7,11,19,23,26] [2,4,6,10,15,20,29] [0,8,11,12,19,24,29] [1,3,10,15,18,20,25] [3,6,7,10,14,18,23] [1,6,11,13,17,22,25] [4,6,10,13,16,20,22] [0,3,7,17,20,27,30]
private theorem cached20 : fullMask 1 box88 ||| mask18 = mask20 := by decide +kernel
private theorem eq20 : fullUnion 1 pos20 = mask20 := (congrArg (fun a => fullMask 1 box88 ||| a) eq18).trans cached20
private noncomputable def box89 : List (Fin 31) := [1,4,6,13,19,25,28]
private noncomputable def pos21 := box89 :: pos18
private noncomputable def neg21 := box89 :: neg20
private noncomputable def mask21 : Nat := unionDigits% 31 1 1 seedMask [1,4,7,11,19,23,26] [2,4,6,10,15,20,29] [0,8,11,12,19,24,29] [1,3,10,15,18,20,25] [3,6,7,10,14,18,23] [1,6,11,13,17,22,25] [4,6,10,13,16,20,22] [1,4,6,13,19,25,28]
private theorem cached21 : fullMask 1 box89 ||| mask18 = mask21 := by decide +kernel
private theorem eq21 : fullUnion 1 pos21 = mask21 := (congrArg (fun a => fullMask 1 box89 ||| a) eq18).trans cached21
private noncomputable def box90 : List (Fin 31) := [7,9,13,16,18,21,26]
private noncomputable def box91 : List (Fin 31) := [5,10,15,16,18,21,26]
private noncomputable def box92 : List (Fin 31) := [7,9,11,15,18,23,26]
private noncomputable def box93 : List (Fin 31) := [3,8,13,16,17,22,29]
private noncomputable def box94 : List (Fin 31) := [2,8,11,15,20,22,30]
private noncomputable def box95 : List (Fin 31) := [3,9,13,16,21,23,26]
private noncomputable def box96 : List (Fin 31) := [5,8,11,14,16,23,29]
private noncomputable def box97 : List (Fin 31) := [2,8,14,15,18,22,30]
private noncomputable def leaf22 : SignCertificate.Tree 31 := .leaf [(124,box88),(341,box89),(217,box10),(31,box90),(31,box91),(93,box92),(31,box93),(62,box94),(62,box95),(62,box96),(31,box97)] [(124,box3)] 217
private theorem checked22 : leaf22.checkCount tally 6 593775 mask18 pos18 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 30 6 pos18 neg21 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf22 thresholdOK eq18 checked22
private noncomputable def box98 : List (Fin 31) := [5,6,8,11,13,19,26]
private noncomputable def pos23 := box98 :: pos21
private noncomputable def neg23 := box98 :: neg20
private noncomputable def mask23 := fullMask 1 box98 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box98 ||| a) eq21
private noncomputable def box99 : List (Fin 31) := [1,9,12,15,22,24,30]
private noncomputable def box100 : List (Fin 31) := [3,4,12,15,22,24,30]
private noncomputable def box101 : List (Fin 31) := [4,11,13,15,21,23,25]
private noncomputable def box102 : List (Fin 31) := [4,13,15,16,19,22,25]
private noncomputable def box103 : List (Fin 31) := [3,10,14,19,20,23,25]
private noncomputable def box104 : List (Fin 31) := [3,10,14,15,16,21,30]
private noncomputable def box105 : List (Fin 31) := [4,9,12,16,21,24,25]
private noncomputable def box106 : List (Fin 31) := [4,10,13,15,20,24,25]
private noncomputable def box107 : List (Fin 31) := [4,11,14,19,22,23,24]
private noncomputable def box108 : List (Fin 31) := [3,7,12,15,16,23,30]
private noncomputable def box109 : List (Fin 31) := [2,10,13,16,18,22,29]
private noncomputable def box110 : List (Fin 31) := [3,11,14,16,21,24,25]
private noncomputable def leaf24 : SignCertificate.Tree 31 := .leaf [(5921,box72),(7533,box98),(806,box99),(248,box100),(217,box101),(3317,box102),(124,box103),(31,box104),(5208,box88),(1457,box105),(1457,box106),(31,box107),(2046,box10),(434,box108),(806,box109),(682,box110)] [(527,box3)] 6727
private theorem checked24 : leaf24.checkCount tally 6 593775 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 30 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box111 : List (Fin 31) := [1,5,8,13,15,19,30]
private noncomputable def pos25 := box111 :: pos23
private noncomputable def neg25 := box111 :: neg20
private noncomputable def mask25 := fullMask 1 box111 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box111 ||| a) eq23
private noncomputable def box112 : List (Fin 31) := [3,7,10,14,20,25,28]
private noncomputable def box113 : List (Fin 31) := [4,6,14,17,20,25,26]
private noncomputable def box114 : List (Fin 31) := [3,9,11,17,21,23,26]
private noncomputable def box115 : List (Fin 31) := [3,6,12,14,22,24,28]
private noncomputable def box116 : List (Fin 31) := [3,6,12,15,20,24,28]
private noncomputable def box117 : List (Fin 31) := [2,4,12,17,22,26,29]
private noncomputable def box118 : List (Fin 31) := [3,7,11,16,21,22,28]
private noncomputable def box119 : List (Fin 31) := [4,9,11,16,18,25,26]
private noncomputable def box120 : List (Fin 31) := [4,7,10,16,17,25,28]
private noncomputable def box121 : List (Fin 31) := [4,7,12,17,20,23,26]
private noncomputable def box122 : List (Fin 31) := [3,7,12,18,21,24,26]
private noncomputable def box123 : List (Fin 31) := [4,10,11,14,20,24,26]
private noncomputable def box124 : List (Fin 31) := [3,5,11,14,20,25,29]
private noncomputable def box125 : List (Fin 31) := [4,6,10,14,21,24,28]
private noncomputable def leaf26 : SignCertificate.Tree 31 := .leaf [(651,box72),(1054,box111),(124,box112),(248,box113),(403,box10),(93,box114),(93,box115),(93,box116),(31,box117),(341,box118),(93,box119),(155,box120),(124,box121),(124,box122),(155,box123),(186,box124),(62,box125)] [(186,box1)] 868
private theorem checked26 : leaf26.checkCount tally 6 593775 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 30 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box126 : List (Fin 31) := [1,5,10,14,21,22,26]
private noncomputable def pos27 := box126 :: pos25
private noncomputable def neg27 := box126 :: neg20
private noncomputable def mask27 := fullMask 1 box126 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box126 ||| a) eq25
private noncomputable def box127 : List (Fin 31) := [2,8,11,13,20,25,29]
private noncomputable def box128 : List (Fin 31) := [4,9,11,13,17,24,28]
private noncomputable def box129 : List (Fin 31) := [3,6,9,15,19,25,29]
private noncomputable def box130 : List (Fin 31) := [4,8,9,13,16,25,30]
private noncomputable def box131 : List (Fin 31) := [6,8,13,16,18,23,25]
private noncomputable def box132 : List (Fin 31) := [2,8,12,16,19,24,28]
private noncomputable def box133 : List (Fin 31) := [3,6,12,15,18,23,29]
private noncomputable def box134 : List (Fin 31) := [4,7,12,13,18,24,28]
private noncomputable def box135 : List (Fin 31) := [2,7,12,16,18,24,29]
private noncomputable def box136 : List (Fin 31) := [2,9,11,15,19,25,28]
private noncomputable def box137 : List (Fin 31) := [4,6,11,15,19,23,28]
private noncomputable def box138 : List (Fin 31) := [4,9,13,16,19,23,25]
private noncomputable def box139 : List (Fin 31) := [4,6,11,15,16,24,30]
private noncomputable def box140 : List (Fin 31) := [6,9,11,15,19,23,25]
private noncomputable def box141 : List (Fin 31) := [4,9,12,16,17,20,29]
private noncomputable def box142 : List (Fin 31) := [6,8,11,13,15,25,29]
private noncomputable def leaf28 : SignCertificate.Tree 31 := .leaf [(62,box127),(93,box72),(434,box126),(341,box88),(62,box128),(31,box129),(31,box130),(93,box131),(93,box132),(93,box133),(124,box134),(93,box135),(93,box136),(62,box137),(31,box138),(62,box139),(62,box140),(31,box141),(31,box142)] [] 434
private theorem checked28 : leaf28.checkCount tally 6 593775 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 30 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box143 : List (Fin 31) := [1,5,7,10,16,23,30]
private noncomputable def pos29 := box143 :: pos27
private noncomputable def neg29 := box143 :: neg20
private noncomputable def mask29 := fullMask 1 box143 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box143 ||| a) eq27
private noncomputable def box144 : List (Fin 31) := [4,8,13,15,19,22,26]
private noncomputable def box145 : List (Fin 31) := [3,12,13,17,20,21,26]
private noncomputable def box146 : List (Fin 31) := [4,6,14,17,20,21,28]
private noncomputable def box147 : List (Fin 31) := [4,6,10,14,20,25,28]
private noncomputable def box148 : List (Fin 31) := [3,6,11,15,19,25,28]
private noncomputable def box149 : List (Fin 31) := [3,8,12,14,17,24,28]
private noncomputable def box150 : List (Fin 31) := [6,10,13,15,19,21,25]
private noncomputable def box151 : List (Fin 31) := [6,10,12,14,19,21,26]
private noncomputable def box152 : List (Fin 31) := [2,6,11,14,21,25,29]
private noncomputable def box153 : List (Fin 31) := [3,8,12,15,18,22,28]
private noncomputable def box154 : List (Fin 31) := [3,8,11,15,19,22,28]
private noncomputable def box155 : List (Fin 31) := [4,8,14,17,20,22,25]
private noncomputable def leaf30 : SignCertificate.Tree 31 := .leaf [(186,box72),(217,box143),(93,box144),(93,box145),(31,box146),(62,box147),(31,box148),(31,box149),(31,box10),(31,box150),(31,box151),(31,box152),(31,box153),(31,box154),(31,box155)] [] 217
private theorem checked30 : leaf30.checkCount tally 6 593775 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 30 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box156 : List (Fin 31) := [4,7,10,13,15,19,25]
private noncomputable def pos31 := box156 :: pos29
private noncomputable def neg31 := box156 :: neg20
private noncomputable def mask31 := fullMask 1 box156 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box156 ||| a) eq29
private noncomputable def box157 : List (Fin 31) := [5,6,12,14,21,22,28]
private noncomputable def box158 : List (Fin 31) := [3,5,16,19,21,22,28]
private noncomputable def box159 : List (Fin 31) := [5,6,12,17,21,23,26]
private noncomputable def box160 : List (Fin 31) := [3,6,14,20,22,23,26]
private noncomputable def box161 : List (Fin 31) := [1,6,13,17,23,24,30]
private noncomputable def box162 : List (Fin 31) := [1,6,11,20,23,24,30]
private noncomputable def box163 : List (Fin 31) := [1,7,12,16,22,24,30]
private noncomputable def box164 : List (Fin 31) := [3,6,12,16,17,22,30]
private noncomputable def box165 : List (Fin 31) := [1,6,12,15,22,26,30]
private noncomputable def box166 : List (Fin 31) := [2,12,14,19,20,22,26]
private noncomputable def box167 : List (Fin 31) := [2,6,12,16,22,24,28]
private noncomputable def leaf32 : SignCertificate.Tree 31 := .leaf [(1953,box72),(3069,box156),(403,box157),(124,box158),(310,box159),(310,box160),(31,box161),(341,box162),(155,box163),(310,box164),(124,box165),(992,box88),(93,box166),(310,box10),(124,box167)] [] 1953
private theorem checked32 : leaf32.checkCount tally 6 593775 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 30 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box168 : List (Fin 31) := [1,8,11,15,17,22,26]
private noncomputable def pos33 := box168 :: pos31
private noncomputable def neg33 := box168 :: neg20
private noncomputable def mask33 := fullMask 1 box168 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box168 ||| a) eq31
private noncomputable def box169 : List (Fin 31) := [2,6,10,14,21,25,29]
private noncomputable def box170 : List (Fin 31) := [4,6,10,13,21,24,28]
private noncomputable def box171 : List (Fin 31) := [4,5,12,14,20,24,28]
private noncomputable def box172 : List (Fin 31) := [5,9,13,14,19,23,25]
private noncomputable def box173 : List (Fin 31) := [2,5,9,14,21,25,30]
private noncomputable def box174 : List (Fin 31) := [3,9,12,13,16,24,29]
private noncomputable def box175 : List (Fin 31) := [4,10,12,16,19,22,25]
private noncomputable def box176 : List (Fin 31) := [2,5,11,16,20,25,29]
private noncomputable def box177 : List (Fin 31) := [3,5,12,16,21,23,28]
private noncomputable def box178 : List (Fin 31) := [2,7,12,16,19,24,28]
private noncomputable def box179 : List (Fin 31) := [4,6,11,13,19,23,29]
private noncomputable def box180 : List (Fin 31) := [4,8,13,14,16,23,28]
private noncomputable def box181 : List (Fin 31) := [2,6,11,16,19,24,29]
private noncomputable def box182 : List (Fin 31) := [4,6,10,15,19,23,28]
private noncomputable def box183 : List (Fin 31) := [5,6,11,14,16,25,29]
private noncomputable def leaf34 : SignCertificate.Tree 31 := .leaf [(217,box72),(651,box168),(93,box169),(558,box88),(403,box170),(31,box171),(279,box172),(93,box173),(31,box174),(124,box175),(62,box176),(62,box177),(93,box178),(31,box179),(31,box180),(93,box181),(31,box182),(124,box183)] [(124,box3)] 651
private theorem checked34 : leaf34.checkCount tally 6 593775 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 30 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box184 : List (Fin 31) := [2,5,9,11,15,23,28]
private noncomputable def pos35 := box184 :: pos33
private noncomputable def neg35 := box184 :: neg20
private noncomputable def mask35 := fullMask 1 box184 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box184 ||| a) eq33
private noncomputable def box185 : List (Fin 31) := [1,6,11,18,21,24,30]
private noncomputable def box186 : List (Fin 31) := [4,10,12,14,19,22,26]
private noncomputable def box187 : List (Fin 31) := [4,8,14,16,19,21,26]
private noncomputable def box188 : List (Fin 31) := [1,4,16,19,21,26,29]
private noncomputable def box189 : List (Fin 31) := [8,10,13,14,18,21,25]
private noncomputable def box190 : List (Fin 31) := [6,8,12,14,18,22,26]
private noncomputable def box191 : List (Fin 31) := [1,7,14,18,20,24,29]
private noncomputable def box192 : List (Fin 31) := [4,8,10,19,21,24,25]
private noncomputable def box193 : List (Fin 31) := [1,6,12,19,21,25,29]
private noncomputable def box194 : List (Fin 31) := [1,4,13,19,22,26,29]
private noncomputable def box195 : List (Fin 31) := [4,8,13,16,20,22,25]
private noncomputable def box196 : List (Fin 31) := [1,4,14,16,23,25,30]
private noncomputable def box197 : List (Fin 31) := [1,7,12,16,19,25,30]
private noncomputable def box198 : List (Fin 31) := [4,9,10,17,18,24,26]
private noncomputable def box199 : List (Fin 31) := [4,8,12,14,18,25,26]
private noncomputable def leaf36 : SignCertificate.Tree 31 := .leaf [(248,box185),(186,box72),(2666,box184),(217,box186),(372,box187),(310,box188),(496,box10),(1488,box88),(248,box189),(744,box190),(341,box191),(93,box192),(682,box193),(155,box194),(558,box195),(93,box196),(341,box197),(217,box198),(155,box199)] [] 2170
private theorem checked36 : leaf36.checkCount tally 6 593775 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 30 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box200 : List (Fin 31) := [4,6,10,13,16,21,26]
private noncomputable def pos37 := box200 :: pos35
private noncomputable def neg37 := box200 :: neg20
private noncomputable def mask37 : Nat := unionDigits% 31 1 1 mask21 [5,6,8,11,13,19,26] [1,5,8,13,15,19,30] [1,5,10,14,21,22,26] [1,5,7,10,16,23,30] [4,7,10,13,15,19,25] [1,8,11,15,17,22,26] [2,5,9,11,15,23,28] [4,6,10,13,16,21,26]
private theorem cached37 : fullMask 1 box200 ||| mask35 = mask37 := by decide +kernel
private theorem eq37 : fullUnion 1 pos37 = mask37 := (congrArg (fun a => fullMask 1 box200 ||| a) eq35).trans cached37
private noncomputable def box201 : List (Fin 31) := [1,7,12,17,19,24,30]
private noncomputable def box202 : List (Fin 31) := [5,8,12,14,19,23,25]
private noncomputable def box203 : List (Fin 31) := [1,8,14,15,21,24,29]
private noncomputable def box204 : List (Fin 31) := [1,8,9,15,22,25,30]
private noncomputable def box205 : List (Fin 31) := [2,10,11,17,19,22,28]
private noncomputable def box206 : List (Fin 31) := [2,7,12,15,19,24,28]
private noncomputable def box207 : List (Fin 31) := [2,8,12,15,18,24,28]
private noncomputable def box208 : List (Fin 31) := [3,9,12,14,19,22,27]
private noncomputable def box209 : List (Fin 31) := [3,9,11,15,19,22,27]
private noncomputable def box210 : List (Fin 31) := [1,8,14,17,22,24,28]
private noncomputable def box211 : List (Fin 31) := [1,9,12,17,22,24,28]
private noncomputable def box212 : List (Fin 31) := [1,9,11,15,21,25,29]
private noncomputable def box213 : List (Fin 31) := [1,5,11,16,22,25,30]
private noncomputable def box214 : List (Fin 31) := [1,5,11,18,20,25,30]
private noncomputable def box215 : List (Fin 31) := [5,10,11,14,20,22,25]
private noncomputable def box216 : List (Fin 31) := [6,8,11,15,19,22,25]
private noncomputable def box217 : List (Fin 31) := [3,5,11,15,18,24,29]
private noncomputable def box218 : List (Fin 31) := [3,9,13,17,19,22,25]
private noncomputable def leaf38 : SignCertificate.Tree 31 := .leaf [(1209,box72),(1984,box200),(124,box201),(1333,box88),(930,box202),(465,box203),(155,box204),(62,box205),(403,box206),(279,box207),(31,box208),(310,box209),(62,box210),(186,box211),(31,box212),(124,box213),(217,box214),(403,box215),(62,box216),(248,box217),(31,box218)] [] 1953
private theorem checked38 : leaf38.checkCount tally 6 593775 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 30 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box219 : List (Fin 31) := [3,5,11,15,19,21,24]
private noncomputable def pos39 := box219 :: pos37
private noncomputable def neg39 := box219 :: neg20
private noncomputable def mask39 := fullMask 1 box219 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box219 ||| a) eq37
private noncomputable def box220 : List (Fin 31) := [6,9,12,16,20,22,23]
private noncomputable def box221 : List (Fin 31) := [4,7,14,16,18,22,26]
private noncomputable def box222 : List (Fin 31) := [4,10,11,13,17,22,28]
private noncomputable def box223 : List (Fin 31) := [4,10,12,14,17,20,28]
private noncomputable def box224 : List (Fin 31) := [1,6,8,14,23,26,30]
private noncomputable def box225 : List (Fin 31) := [4,6,9,12,20,26,28]
private noncomputable def box226 : List (Fin 31) := [1,4,10,15,20,28,30]
private noncomputable def box227 : List (Fin 31) := [1,7,10,13,20,26,30]
private noncomputable def box228 : List (Fin 31) := [1,7,12,16,17,26,30]
private noncomputable def box229 : List (Fin 31) := [4,8,12,13,16,25,28]
private noncomputable def box230 : List (Fin 31) := [7,8,12,16,17,22,25]
private noncomputable def box231 : List (Fin 31) := [1,9,12,16,18,25,29]
private noncomputable def box232 : List (Fin 31) := [6,8,12,13,16,22,28]
private noncomputable def box233 : List (Fin 31) := [4,6,10,14,18,24,28]
private noncomputable def box234 : List (Fin 31) := [2,6,10,14,22,25,28]
private noncomputable def box235 : List (Fin 31) := [6,8,13,14,17,22,26]
private noncomputable def box236 : List (Fin 31) := [6,8,10,14,16,23,28]
private noncomputable def box237 : List (Fin 31) := [1,7,10,14,22,26,29]
private noncomputable def leaf40 : SignCertificate.Tree 31 := .leaf [(11470,box72),(434,box220),(341,box221),(16554,box219),(744,box222),(1364,box223),(2573,box224),(558,box225),(1395,box226),(5115,box88),(5394,box227),(930,box228),(4092,box229),(2635,box230),(2945,box231),(558,box232),(651,box233),(3937,box234),(4619,box235),(930,box236),(992,box237)] [] 15407
private theorem checked40 : leaf40.checkCount tally 6 593775 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 30 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box238 : List (Fin 31) := [1,6,9,13,16,26,29]
private noncomputable def pos41 := box238 :: pos39
private noncomputable def neg41 := box238 :: neg20
private noncomputable def mask41 := fullMask 1 box238 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box238 ||| a) eq39
private noncomputable def box239 : List (Fin 31) := [4,8,11,15,21,23,25]
private noncomputable def box240 : List (Fin 31) := [5,8,11,14,19,24,25]
private noncomputable def box241 : List (Fin 31) := [2,5,11,18,21,23,28]
private noncomputable def box242 : List (Fin 31) := [5,9,12,15,19,22,24]
private noncomputable def box243 : List (Fin 31) := [2,8,13,18,21,23,25]
private noncomputable def box244 : List (Fin 31) := [3,7,12,14,18,22,28]
private noncomputable def box245 : List (Fin 31) := [4,8,12,16,19,22,25]
private noncomputable def box246 : List (Fin 31) := [2,8,12,14,21,22,28]
private noncomputable def box247 : List (Fin 31) := [4,10,11,15,20,22,25]
private noncomputable def box248 : List (Fin 31) := [4,10,14,15,18,23,24]
private noncomputable def box249 : List (Fin 31) := [2,4,9,14,21,24,30]
private noncomputable def box250 : List (Fin 31) := [2,4,10,15,18,25,30]
private noncomputable def box251 : List (Fin 31) := [1,6,10,19,22,25,28]
private noncomputable def box252 : List (Fin 31) := [5,10,12,14,19,21,25]
private noncomputable def box253 : List (Fin 31) := [4,5,10,15,19,24,28]
private noncomputable def box254 : List (Fin 31) := [2,8,11,14,20,23,28]
private noncomputable def box255 : List (Fin 31) := [2,11,12,15,19,24,26]
private noncomputable def leaf42 : SignCertificate.Tree 31 := .leaf [(31,box72),(403,box238),(31,box10),(372,box88),(93,box239),(93,box240),(155,box241),(93,box242),(31,box243),(62,box244),(93,box245),(93,box246),(31,box247),(93,box248),(31,box249),(31,box250),(31,box251),(31,box252),(62,box253),(31,box254),(31,box255)] [] 434
private theorem checked42 : leaf42.checkCount tally 6 593775 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 30 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box256 : List (Fin 31) := [1,6,9,14,21,25,30]
private noncomputable def box257 : List (Fin 31) := [1,11,13,16,20,24,26]
private noncomputable def box258 : List (Fin 31) := [1,4,9,15,21,26,30]
private noncomputable def box259 : List (Fin 31) := [4,6,12,16,18,20,28]
private noncomputable def box260 : List (Fin 31) := [4,8,10,13,16,23,28]
private noncomputable def box261 : List (Fin 31) := [4,8,9,13,17,23,28]
private noncomputable def box262 : List (Fin 31) := [4,9,10,15,19,23,25]
private noncomputable def box263 : List (Fin 31) := [4,10,13,15,17,22,24]
private noncomputable def box264 : List (Fin 31) := [3,5,8,14,20,25,28]
private noncomputable def box265 : List (Fin 31) := [4,5,8,14,19,25,28]
private noncomputable def box266 : List (Fin 31) := [4,5,11,12,19,25,28]
private noncomputable def box267 : List (Fin 31) := [3,10,12,14,19,22,25]
private noncomputable def box268 : List (Fin 31) := [2,8,12,15,20,23,26]
private noncomputable def box269 : List (Fin 31) := [3,6,11,15,17,23,28]
private noncomputable def box270 : List (Fin 31) := [2,6,12,16,19,22,28]
private noncomputable def box271 : List (Fin 31) := [2,6,11,14,17,25,29]
private noncomputable def box272 : List (Fin 31) := [5,8,10,13,18,23,26]
private noncomputable def box273 : List (Fin 31) := [1,5,10,15,21,26,29]
private noncomputable def box274 : List (Fin 31) := [4,7,12,15,18,22,26]
private noncomputable def box275 : List (Fin 31) := [1,5,10,16,21,25,29]
private noncomputable def box276 : List (Fin 31) := [4,6,8,12,18,24,29]
private noncomputable def box277 : List (Fin 31) := [5,9,11,14,17,21,26]
private noncomputable def box278 : List (Fin 31) := [5,7,11,13,16,22,28]
private noncomputable def box279 : List (Fin 31) := [1,6,11,13,21,24,30]
private noncomputable def box280 : List (Fin 31) := [2,9,13,15,19,24,25]
private noncomputable def box281 : List (Fin 31) := [2,7,12,14,18,23,28]
private noncomputable def box282 : List (Fin 31) := [5,8,13,15,18,20,25]
private noncomputable def box283 : List (Fin 31) := [6,8,11,14,19,22,24]
private noncomputable def leaf43 : SignCertificate.Tree 31 := .leaf [(41230,box72),(4371,box256),(18383,box257),(19530,box258),(3255,box259),(65317,box88),(23591,box260),(1767,box261),(1333,box262),(6882,box263),(9176,box264),(10137,box265),(3255,box266),(20367,box267),(6045,box268),(11687,box269),(23374,box270),(2511,box271),(7440,box272),(15841,box273),(20925,box274),(31093,box275),(15872,box276),(18383,box277),(6851,box278),(17329,box279),(19933,box280),(13454,box281),(4371,box282),(28148,box283)] [] 106547
private theorem checked43 : leaf43.checkCount tally 6 593775 mask41 pos41 neg20 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 30 6 pos41 neg20 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf43 thresholdOK eq41 checked43
private theorem ok41 : SignCertificate.Excludes 30 6 pos39 neg20 := SignCertificate.splitExcludes box238 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 30 6 pos37 neg20 := SignCertificate.splitExcludes box219 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 30 6 pos35 neg20 := SignCertificate.splitExcludes box200 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 30 6 pos33 neg20 := SignCertificate.splitExcludes box184 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 30 6 pos31 neg20 := SignCertificate.splitExcludes box168 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 30 6 pos29 neg20 := SignCertificate.splitExcludes box156 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 30 6 pos27 neg20 := SignCertificate.splitExcludes box143 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 30 6 pos25 neg20 := SignCertificate.splitExcludes box126 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 30 6 pos23 neg20 := SignCertificate.splitExcludes box111 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 30 6 pos21 neg20 := SignCertificate.splitExcludes box98 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 30 6 pos18 neg20 := SignCertificate.splitExcludes box89 (by decide) ok23 ok22
private noncomputable def box284 : List (Fin 31) := [1,5,8,11,15,21,30]
private noncomputable def pos44 := box284 :: pos20
private noncomputable def neg44 := box284 :: neg15
private noncomputable def mask44 := fullMask 1 box284 ||| mask20
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box284 ||| a) eq20
private noncomputable def box285 : List (Fin 31) := [2,8,13,15,19,24,28]
private noncomputable def box286 : List (Fin 31) := [3,6,12,14,18,24,29]
private noncomputable def box287 : List (Fin 31) := [3,7,14,17,20,24,26]
private noncomputable def box288 : List (Fin 31) := [3,7,14,16,20,25,26]
private noncomputable def box289 : List (Fin 31) := [3,7,13,17,21,24,26]
private noncomputable def box290 : List (Fin 31) := [6,8,12,14,19,23,26]
private noncomputable def box291 : List (Fin 31) := [3,6,13,18,20,22,28]
private noncomputable def box292 : List (Fin 31) := [5,6,11,13,19,25,28]
private noncomputable def box293 : List (Fin 31) := [4,6,10,13,20,26,28]
private noncomputable def box294 : List (Fin 31) := [3,7,10,16,18,25,28]
private noncomputable def box295 : List (Fin 31) := [4,10,13,16,20,23,25]
private noncomputable def box296 : List (Fin 31) := [4,9,10,17,19,25,26]
private noncomputable def box297 : List (Fin 31) := [4,6,12,17,19,22,28]
private noncomputable def box298 : List (Fin 31) := [4,7,13,14,17,22,29]
private noncomputable def box299 : List (Fin 31) := [4,7,11,13,19,24,28]
private noncomputable def box300 : List (Fin 31) := [3,7,10,14,20,24,28]
private noncomputable def leaf45 : SignCertificate.Tree 31 := .leaf [(1085,box285),(15035,box72),(2635,box286),(21204,box284),(4588,box287),(9579,box288),(124,box289),(527,box290),(6169,box10),(1829,box291),(1302,box292),(1519,box293),(2108,box294),(3348,box295),(2325,box296),(7006,box297),(992,box298),(3472,box299),(341,box300)] [(2542,box88)] 18662
private theorem checked45 : leaf45.checkCount tally 6 593775 mask20 pos20 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 30 6 pos20 neg44 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf45 thresholdOK eq20 checked45
private noncomputable def box301 : List (Fin 31) := [1,3,10,15,19,21,28]
private noncomputable def pos46 := box301 :: pos44
private noncomputable def neg46 := box301 :: neg15
private noncomputable def mask46 := fullMask 1 box301 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box301 ||| a) eq44
private noncomputable def box302 : List (Fin 31) := [4,6,7,14,21,25,30]
private noncomputable def box303 : List (Fin 31) := [6,7,12,16,18,23,26]
private noncomputable def box304 : List (Fin 31) := [5,8,13,14,18,23,26]
private noncomputable def box305 : List (Fin 31) := [4,8,12,14,19,24,26]
private noncomputable def box306 : List (Fin 31) := [4,6,9,14,17,24,30]
private noncomputable def box307 : List (Fin 31) := [5,7,8,13,17,25,30]
private noncomputable def box308 : List (Fin 31) := [5,6,10,13,16,25,30]
private noncomputable def box309 : List (Fin 31) := [6,7,12,14,20,23,26]
private noncomputable def box310 : List (Fin 31) := [4,8,10,16,20,24,26]
private noncomputable def box311 : List (Fin 31) := [4,7,11,15,20,25,26]
private noncomputable def leaf47 : SignCertificate.Tree 31 := .leaf [(62,box302),(248,box72),(620,box301),(62,box303),(124,box304),(93,box305),(186,box10),(31,box306),(186,box307),(155,box308),(93,box309),(31,box310),(31,box311)] [] 434
private theorem checked47 : leaf47.checkCount tally 6 593775 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 30 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box312 : List (Fin 31) := [3,5,7,13,15,22,26]
private noncomputable def pos48 := box312 :: pos46
private noncomputable def neg48 := box312 :: neg15
private noncomputable def mask48 := fullMask 1 box312 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box312 ||| a) eq46
private noncomputable def box313 : List (Fin 31) := [1,7,10,19,21,25,30]
private noncomputable def box314 : List (Fin 31) := [4,10,12,15,16,20,30]
private noncomputable def box315 : List (Fin 31) := [4,8,12,17,19,20,28]
private noncomputable def box316 : List (Fin 31) := [1,9,14,20,21,24,28]
private noncomputable def box317 : List (Fin 31) := [1,10,12,17,19,24,30]
private noncomputable def box318 : List (Fin 31) := [4,11,13,17,20,21,25]
private noncomputable def box319 : List (Fin 31) := [5,10,12,16,20,21,25]
private noncomputable def box320 : List (Fin 31) := [6,10,11,15,17,20,28]
private noncomputable def box321 : List (Fin 31) := [6,9,11,14,18,20,28]
private noncomputable def leaf49 : SignCertificate.Tree 31 := .leaf [(682,box312),(155,box313),(434,box72),(31,box314),(62,box315),(31,box316),(248,box317),(93,box318),(93,box319),(31,box320),(62,box321)] [] 434
private theorem checked49 : leaf49.checkCount tally 6 593775 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 30 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box322 : List (Fin 31) := [1,7,11,16,17,21,24]
private noncomputable def pos50 := box322 :: pos48
private noncomputable def neg50 := box322 :: neg15
private noncomputable def mask50 := fullMask 1 box322 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box322 ||| a) eq48
private noncomputable def box323 : List (Fin 31) := [3,8,10,13,15,28,30]
private noncomputable def box324 : List (Fin 31) := [5,8,13,15,19,21,26]
private noncomputable def box325 : List (Fin 31) := [4,5,12,14,20,22,30]
private noncomputable def box326 : List (Fin 31) := [3,4,10,14,20,26,30]
private noncomputable def box327 : List (Fin 31) := [6,8,12,13,15,22,30]
private noncomputable def box328 : List (Fin 31) := [4,6,10,13,20,25,28]
private noncomputable def box329 : List (Fin 31) := [3,6,11,14,19,26,28]
private noncomputable def box330 : List (Fin 31) := [4,6,8,13,19,25,30]
private noncomputable def box331 : List (Fin 31) := [5,8,12,14,19,22,26]
private noncomputable def box332 : List (Fin 31) := [3,5,12,15,22,24,28]
private noncomputable def box333 : List (Fin 31) := [3,5,10,15,20,23,30]
private noncomputable def box334 : List (Fin 31) := [3,6,14,15,18,24,28]
private noncomputable def leaf51 : SignCertificate.Tree 31 := .leaf [(31,box323),(217,box72),(31,box324),(217,box322),(31,box325),(62,box326),(31,box327),(93,box328),(31,box329),(31,box330),(93,box331),(31,box332),(31,box333),(31,box334)] [] 217
private theorem checked51 : leaf51.checkCount tally 6 593775 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 30 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box335 : List (Fin 31) := [1,4,8,10,16,26,28]
private noncomputable def pos52 := box335 :: pos50
private noncomputable def neg52 := box335 :: neg15
private noncomputable def mask52 := fullMask 1 box335 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box335 ||| a) eq50
private noncomputable def box336 : List (Fin 31) := [6,10,14,16,19,20,25]
private noncomputable def box337 : List (Fin 31) := [5,11,12,15,18,22,25]
private noncomputable def box338 : List (Fin 31) := [3,6,13,14,20,22,29]
private noncomputable def box339 : List (Fin 31) := [3,10,14,17,20,22,25]
private noncomputable def box340 : List (Fin 31) := [5,7,13,15,20,24,25]
private noncomputable def box341 : List (Fin 31) := [5,6,12,15,17,21,30]
private noncomputable def box342 : List (Fin 31) := [3,6,11,16,19,21,30]
private noncomputable def box343 : List (Fin 31) := [3,5,11,13,19,24,30]
private noncomputable def box344 : List (Fin 31) := [2,6,9,14,21,24,30]
private noncomputable def box345 : List (Fin 31) := [7,10,12,15,18,21,25]
private noncomputable def box346 : List (Fin 31) := [2,7,13,15,18,22,30]
private noncomputable def box347 : List (Fin 31) := [5,7,14,15,21,23,25]
private noncomputable def box348 : List (Fin 31) := [2,7,12,14,20,22,30]
private noncomputable def box349 : List (Fin 31) := [5,11,15,17,19,21,24]
private noncomputable def leaf53 : SignCertificate.Tree 31 := .leaf [(899,box72),(155,box336),(1302,box335),(93,box172),(93,box337),(403,box338),(31,box339),(434,box340),(31,box341),(589,box342),(279,box343),(31,box344),(186,box345),(403,box10),(93,box346),(310,box347),(279,box348),(155,box349)] [] 1302
private theorem checked53 : leaf53.checkCount tally 6 593775 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 30 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box350 : List (Fin 31) := [4,7,10,12,16,19,25]
private noncomputable def pos54 := box350 :: pos52
private noncomputable def neg54 := box350 :: neg15
private noncomputable def mask54 := fullMask 1 box350 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box350 ||| a) eq52
private noncomputable def box351 : List (Fin 31) := [3,6,13,15,21,22,28]
private noncomputable def box352 : List (Fin 31) := [1,6,12,15,22,25,30]
private noncomputable def box353 : List (Fin 31) := [1,8,14,18,22,24,28]
private noncomputable def box354 : List (Fin 31) := [1,5,14,17,23,24,30]
private noncomputable def box355 : List (Fin 31) := [3,5,8,15,21,24,30]
private noncomputable def box356 : List (Fin 31) := [1,6,11,16,21,26,30]
private noncomputable def box357 : List (Fin 31) := [1,8,11,14,20,26,30]
private noncomputable def leaf55 : SignCertificate.Tree 31 := .leaf [(248,box72),(341,box350),(155,box351),(31,box352),(31,box353),(62,box354),(31,box355),(31,box356),(31,box357)] [] 217
private theorem checked55 : leaf55.checkCount tally 6 593775 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 30 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box358 : List (Fin 31) := [0,9,14,16,20,24,26]
private noncomputable def pos56 := box358 :: pos54
private noncomputable def neg56 := box358 :: neg15
private noncomputable def mask56 := fullMask 1 box358 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box358 ||| a) eq54
private noncomputable def box359 : List (Fin 31) := [3,5,6,10,13,23,30]
private noncomputable def pos57 := box359 :: pos54
private noncomputable def neg57 := box359 :: neg56
private noncomputable def mask57 := fullMask 1 box359 ||| mask54
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box359 ||| a) eq54
private noncomputable def box360 : List (Fin 31) := [4,8,10,14,21,22,27]
private noncomputable def box361 : List (Fin 31) := [4,6,11,16,21,22,27]
private noncomputable def box362 : List (Fin 31) := [1,8,12,18,21,25,28]
private noncomputable def box363 : List (Fin 31) := [3,8,11,15,20,21,28]
private noncomputable def box364 : List (Fin 31) := [4,8,12,15,19,22,26]
private noncomputable def box365 : List (Fin 31) := [2,8,12,17,19,22,28]
private noncomputable def box366 : List (Fin 31) := [1,7,15,17,19,25,29]
private noncomputable def box367 : List (Fin 31) := [4,7,12,15,18,21,28]
private noncomputable def leaf58 : SignCertificate.Tree 31 := .leaf [(124,box72),(31,box360),(62,box361),(217,box359),(31,box362),(31,box363),(31,box364),(186,box358),(93,box365),(93,box366),(62,box367)] [] 217
private theorem checked58 : leaf58.checkCount tally 6 593775 mask54 pos54 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 30 6 pos54 neg57 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf58 thresholdOK eq54 checked58
private noncomputable def box368 : List (Fin 31) := [3,5,8,16,18,20,25]
private noncomputable def pos59 := box368 :: pos57
private noncomputable def neg59 := box368 :: neg56
private noncomputable def mask59 : Nat := unionDigits% 31 1 1 mask20 [1,5,8,11,15,21,30] [1,3,10,15,19,21,28] [3,5,7,13,15,22,26] [1,7,11,16,17,21,24] [1,4,8,10,16,26,28] [4,7,10,12,16,19,25] [3,5,6,10,13,23,30] [3,5,8,16,18,20,25]
private theorem cached59 : fullMask 1 box368 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box368 ||| a) eq57).trans cached59
private noncomputable def box369 : List (Fin 31) := [2,6,9,14,19,24,30]
private noncomputable def box370 : List (Fin 31) := [2,6,9,13,20,24,30]
private noncomputable def box371 : List (Fin 31) := [1,6,12,15,21,24,30]
private noncomputable def box372 : List (Fin 31) := [4,7,12,13,17,22,29]
private noncomputable def box373 : List (Fin 31) := [4,7,13,14,17,22,28]
private noncomputable def box374 : List (Fin 31) := [2,10,13,15,19,24,26]
private noncomputable def box375 : List (Fin 31) := [4,10,11,14,15,25,28]
private noncomputable def box376 : List (Fin 31) := [1,7,11,14,22,26,29]
private noncomputable def box377 : List (Fin 31) := [1,7,11,13,21,26,30]
private noncomputable def box378 : List (Fin 31) := [4,7,11,14,17,23,28]
private noncomputable def box379 : List (Fin 31) := [1,7,10,15,22,24,30]
private noncomputable def box380 : List (Fin 31) := [6,9,10,12,17,23,28]
private noncomputable def box381 : List (Fin 31) := [2,6,12,13,21,26,28]
private noncomputable def box382 : List (Fin 31) := [2,6,11,13,17,26,30]
private noncomputable def box383 : List (Fin 31) := [2,11,12,14,19,22,28]
private noncomputable def box384 : List (Fin 31) := [4,9,11,13,17,24,27]
private noncomputable def box385 : List (Fin 31) := [4,6,10,13,21,23,28]
private noncomputable def box386 : List (Fin 31) := [6,10,13,14,15,21,28]
private noncomputable def leaf60 : SignCertificate.Tree 31 := .leaf [(744,box369),(248,box370),(4805,box371),(7595,box72),(11594,box368),(1271,box372),(2294,box373),(465,box374),(3224,box375),(1550,box376),(3069,box377),(2821,box10),(1240,box378),(992,box379),(713,box380),(372,box381),(558,box382),(434,box383),(341,box384),(868,box385),(930,box386)] [] 10416
private theorem checked60 : leaf60.checkCount tally 6 593775 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 30 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box387 : List (Fin 31) := [1,10,13,15,17,20,25]
private noncomputable def pos61 := box387 :: pos59
private noncomputable def neg61 := box387 :: neg56
private noncomputable def mask61 := fullMask 1 box387 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box387 ||| a) eq59
private noncomputable def box388 : List (Fin 31) := [3,6,10,14,20,22,29]
private noncomputable def box389 : List (Fin 31) := [4,6,11,16,20,22,27]
private noncomputable def box390 : List (Fin 31) := [4,7,12,16,19,22,26]
private noncomputable def box391 : List (Fin 31) := [3,6,7,12,21,26,30]
private noncomputable def box392 : List (Fin 31) := [5,8,11,12,16,24,28]
private noncomputable def box393 : List (Fin 31) := [5,6,8,14,20,24,28]
private noncomputable def box394 : List (Fin 31) := [3,7,11,15,19,22,28]
private noncomputable def box395 : List (Fin 31) := [3,7,11,16,18,22,28]
private noncomputable def box396 : List (Fin 31) := [5,8,10,12,19,22,28]
private noncomputable def box397 : List (Fin 31) := [2,5,11,16,22,24,28]
private noncomputable def box398 : List (Fin 31) := [4,6,10,12,21,24,28]
private noncomputable def box399 : List (Fin 31) := [4,5,8,14,19,24,30]
private noncomputable def box400 : List (Fin 31) := [3,6,8,14,22,25,28]
private noncomputable def box401 : List (Fin 31) := [4,5,11,14,21,23,28]
private noncomputable def box402 : List (Fin 31) := [4,6,8,11,19,26,30]
private noncomputable def leaf62 : SignCertificate.Tree 31 := .leaf [(589,box72),(62,box358),(651,box387),(62,box388),(62,box389),(155,box390),(310,box391),(124,box392),(62,box393),(124,box394),(62,box395),(31,box396),(62,box397),(31,box398),(310,box399),(93,box400),(62,box401),(31,box402)] [] 651
private theorem checked62 : leaf62.checkCount tally 6 593775 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 30 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box403 : List (Fin 31) := [6,8,11,13,15,19,24]
private noncomputable def pos63 := box403 :: pos61
private noncomputable def neg63 := box403 :: neg56
private noncomputable def mask63 := fullMask 1 box403 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box403 ||| a) eq61
private noncomputable def box404 : List (Fin 31) := [2,5,7,17,20,25,30]
private noncomputable def box405 : List (Fin 31) := [4,7,10,17,20,22,26]
private noncomputable def box406 : List (Fin 31) := [4,7,11,14,18,22,27]
private noncomputable def box407 : List (Fin 31) := [1,4,14,15,21,25,30]
private noncomputable def box408 : List (Fin 31) := [3,4,10,16,20,26,28]
private noncomputable def box409 : List (Fin 31) := [3,4,12,14,21,25,28]
private noncomputable def box410 : List (Fin 31) := [1,7,12,16,21,25,28]
private noncomputable def box411 : List (Fin 31) := [1,3,14,17,21,26,30]
private noncomputable def box412 : List (Fin 31) := [3,5,11,17,20,22,28]
private noncomputable def box413 : List (Fin 31) := [3,5,10,15,17,23,30]
private noncomputable def box414 : List (Fin 31) := [3,5,7,14,22,25,29]
private noncomputable def box415 : List (Fin 31) := [1,5,11,14,20,26,30]
private noncomputable def box416 : List (Fin 31) := [1,5,9,15,21,26,30]
private noncomputable def box417 : List (Fin 31) := [4,7,11,16,19,22,26]
private noncomputable def box418 : List (Fin 31) := [1,4,11,17,21,25,30]
private noncomputable def box419 : List (Fin 31) := [4,7,10,15,17,22,28]
private noncomputable def box420 : List (Fin 31) := [1,5,10,16,22,24,30]
private noncomputable def box421 : List (Fin 31) := [3,5,10,13,20,25,28]
private noncomputable def box422 : List (Fin 31) := [3,7,12,14,20,21,28]
private noncomputable def box423 : List (Fin 31) := [3,5,8,12,20,25,30]
private noncomputable def leaf64 : SignCertificate.Tree 31 := .leaf [(62,box404),(1674,box72),(434,box405),(62,box406),(1736,box403),(62,box407),(124,box408),(372,box409),(310,box410),(279,box411),(310,box412),(62,box413),(155,box358),(248,box414),(310,box415),(341,box416),(93,box417),(217,box418),(372,box419),(217,box420),(93,box421),(155,box422),(93,box423)] [(93,box32)] 1736
private theorem checked64 : leaf64.checkCount tally 6 593775 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 30 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box424 : List (Fin 31) := [5,7,8,13,19,24,27]
private noncomputable def box425 : List (Fin 31) := [4,6,8,14,20,24,27]
private noncomputable def box426 : List (Fin 31) := [4,6,10,13,20,25,26]
private noncomputable def box427 : List (Fin 31) := [1,5,10,16,18,26,30]
private noncomputable def box428 : List (Fin 31) := [1,4,12,15,21,24,30]
private noncomputable def box429 : List (Fin 31) := [3,5,10,15,17,25,28]
private noncomputable def box430 : List (Fin 31) := [5,7,9,13,17,22,28]
private noncomputable def box431 : List (Fin 31) := [4,7,10,12,16,21,30]
private noncomputable def box432 : List (Fin 31) := [4,8,10,12,16,22,29]
private noncomputable def box433 : List (Fin 31) := [1,7,10,16,21,23,29]
private noncomputable def box434 : List (Fin 31) := [4,7,8,13,17,23,29]
private noncomputable def box435 : List (Fin 31) := [4,7,8,12,20,23,28]
private noncomputable def box436 : List (Fin 31) := [1,6,11,13,20,24,30]
private noncomputable def box437 : List (Fin 31) := [5,6,11,13,19,22,27]
private noncomputable def box438 : List (Fin 31) := [2,6,10,14,19,24,28]
private noncomputable def box439 : List (Fin 31) := [4,8,12,14,19,21,26]
private noncomputable def box440 : List (Fin 31) := [2,8,10,14,18,23,28]
private noncomputable def box441 : List (Fin 31) := [3,6,10,14,19,23,27]
private noncomputable def box442 : List (Fin 31) := [4,7,11,16,19,21,26]
private noncomputable def box443 : List (Fin 31) := [1,4,11,15,20,25,30]
private noncomputable def box444 : List (Fin 31) := [2,8,12,16,20,22,26]
private noncomputable def box445 : List (Fin 31) := [2,5,7,15,21,25,29]
private noncomputable def box446 : List (Fin 31) := [2,5,8,17,20,25,28]
private noncomputable def box447 : List (Fin 31) := [3,7,11,13,18,22,28]
private noncomputable def box448 : List (Fin 31) := [3,6,12,15,17,22,28]
private noncomputable def box449 : List (Fin 31) := [1,6,12,16,21,25,28]
private noncomputable def box450 : List (Fin 31) := [3,8,12,17,19,22,25]
private noncomputable def leaf65 : SignCertificate.Tree 31 := .leaf [(2790,box424),(217,box425),(10106,box72),(248,box426),(3813,box427),(403,box428),(2449,box429),(1736,box430),(8122,box358),(2139,box431),(744,box432),(1984,box433),(2449,box434),(31,box435),(5239,box436),(2201,box437),(1457,box438),(4774,box439),(744,box440),(2914,box441),(589,box442),(6634,box443),(682,box444),(2945,box445),(2294,box446),(3565,box447),(5797,box448),(155,box449),(3503,box450)] [] 18228
private theorem checked65 : leaf65.checkCount tally 6 593775 mask63 pos63 neg56 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 30 6 pos63 neg56 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf65 thresholdOK eq63 checked65
private theorem ok63 : SignCertificate.Excludes 30 6 pos61 neg56 := SignCertificate.splitExcludes box403 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 30 6 pos59 neg56 := SignCertificate.splitExcludes box387 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 30 6 pos57 neg56 := SignCertificate.splitExcludes box368 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 30 6 pos54 neg56 := SignCertificate.splitExcludes box359 (by decide) ok59 ok58
private noncomputable def box451 : List (Fin 31) := [3,5,7,12,17,22,28]
private noncomputable def pos66 := box451 :: pos56
private noncomputable def neg66 := box451 :: neg15
private noncomputable def mask66 : Nat := unionDigits% 31 1 1 mask20 [1,5,8,11,15,21,30] [1,3,10,15,19,21,28] [3,5,7,13,15,22,26] [1,7,11,16,17,21,24] [1,4,8,10,16,26,28] [4,7,10,12,16,19,25] [0,9,14,16,20,24,26] [3,5,7,12,17,22,28]
private theorem cached66 : fullMask 1 box451 ||| mask56 = mask66 := by decide +kernel
private theorem eq66 : fullUnion 1 pos66 = mask66 := (congrArg (fun a => fullMask 1 box451 ||| a) eq56).trans cached66
private noncomputable def box452 : List (Fin 31) := [4,9,13,15,18,21,26]
private noncomputable def box453 : List (Fin 31) := [1,8,11,15,20,24,30]
private noncomputable def box454 : List (Fin 31) := [1,7,10,15,20,25,30]
private noncomputable def box455 : List (Fin 31) := [6,8,11,14,19,21,26]
private noncomputable def box456 : List (Fin 31) := [4,8,11,16,19,24,25]
private noncomputable def box457 : List (Fin 31) := [6,10,14,15,16,21,26]
private noncomputable def box458 : List (Fin 31) := [4,6,12,14,21,24,26]
private noncomputable def box459 : List (Fin 31) := [1,6,13,14,20,25,30]
private noncomputable def leaf67 : SignCertificate.Tree 31 := .leaf [(217,box72),(217,box451),(93,box452),(93,box453),(31,box454),(31,box455),(93,box456),(62,box457),(31,box458),(93,box459)] [] 217
private theorem checked67 : leaf67.checkCount tally 6 593775 mask56 pos56 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 30 6 pos56 neg66 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf67 thresholdOK eq56 checked67
private noncomputable def box460 : List (Fin 31) := [5,8,12,14,17,19,22]
private noncomputable def pos68 := box460 :: pos66
private noncomputable def neg68 := box460 :: neg15
private noncomputable def mask68 := fullMask 1 box460 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box460 ||| a) eq66
private noncomputable def box461 : List (Fin 31) := [2,4,12,16,21,25,28]
private noncomputable def box462 : List (Fin 31) := [4,7,11,13,16,25,28]
private noncomputable def box463 : List (Fin 31) := [5,7,11,16,20,22,25]
private noncomputable def box464 : List (Fin 31) := [3,7,13,15,20,22,26]
private noncomputable def box465 : List (Fin 31) := [4,6,11,15,19,24,26]
private noncomputable def box466 : List (Fin 31) := [1,4,11,16,22,25,30]
private noncomputable def box467 : List (Fin 31) := [3,9,10,15,16,21,30]
private noncomputable def box468 : List (Fin 31) := [3,6,7,12,21,25,30]
private noncomputable def box469 : List (Fin 31) := [2,6,11,13,21,25,28]
private noncomputable def box470 : List (Fin 31) := [3,7,10,13,20,23,28]
private noncomputable def box471 : List (Fin 31) := [3,6,8,15,21,24,28]
private noncomputable def box472 : List (Fin 31) := [3,6,11,16,17,24,28]
private noncomputable def box473 : List (Fin 31) := [3,6,10,12,21,25,28]
private noncomputable def box474 : List (Fin 31) := [1,4,10,16,21,26,30]
private noncomputable def box475 : List (Fin 31) := [1,7,13,15,21,26,28]
private noncomputable def box476 : List (Fin 31) := [1,5,10,14,21,26,30]
private noncomputable def box477 : List (Fin 31) := [1,6,9,16,20,25,30]
private noncomputable def box478 : List (Fin 31) := [1,6,10,14,21,25,30]
private noncomputable def box479 : List (Fin 31) := [1,6,13,15,19,24,30]
private noncomputable def box480 : List (Fin 31) := [1,6,11,15,19,25,30]
private noncomputable def leaf69 : SignCertificate.Tree 31 := .leaf [(10416,box72),(9269,box460),(620,box461),(2914,box462),(589,box463),(2914,box464),(2108,box465),(403,box466),(62,box467),(403,box468),(868,box469),(3131,box470),(1147,box471),(1147,box472),(124,box473),(4371,box474),(465,box475),(558,box476),(310,box477),(1798,box478),(124,box479),(2387,box480)] [] 10416
private theorem checked69 : leaf69.checkCount tally 6 593775 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 30 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box481 : List (Fin 31) := [5,7,10,13,16,21,28]
private noncomputable def pos70 := box481 :: pos68
private noncomputable def neg70 := box481 :: neg15
private noncomputable def mask70 := fullMask 1 box481 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box481 ||| a) eq68
private noncomputable def box482 : List (Fin 31) := [3,8,12,15,21,22,25]
private noncomputable def box483 : List (Fin 31) := [1,8,14,15,20,22,29]
private noncomputable def box484 : List (Fin 31) := [1,4,11,14,21,25,30]
private noncomputable def box485 : List (Fin 31) := [1,4,11,17,20,24,30]
private noncomputable def box486 : List (Fin 31) := [3,6,8,14,17,25,29]
private noncomputable def box487 : List (Fin 31) := [3,6,10,14,20,25,26]
private noncomputable def box488 : List (Fin 31) := [4,7,13,15,19,22,25]
private noncomputable def box489 : List (Fin 31) := [3,6,12,14,18,22,28]
private noncomputable def box490 : List (Fin 31) := [1,8,12,15,18,22,30]
private noncomputable def box491 : List (Fin 31) := [1,6,8,16,19,26,30]
private noncomputable def box492 : List (Fin 31) := [2,6,12,13,20,22,29]
private noncomputable def box493 : List (Fin 31) := [2,8,11,15,19,24,26]
private noncomputable def box494 : List (Fin 31) := [2,6,9,13,20,22,30]
private noncomputable def box495 : List (Fin 31) := [2,8,13,15,19,23,26]
private noncomputable def box496 : List (Fin 31) := [1,6,11,14,20,23,30]
private noncomputable def box497 : List (Fin 31) := [4,8,11,15,17,23,26]
private noncomputable def box498 : List (Fin 31) := [3,8,11,14,19,23,26]
private noncomputable def box499 : List (Fin 31) := [3,7,11,15,20,22,26]
private noncomputable def box500 : List (Fin 31) := [4,8,12,16,19,21,25]
private noncomputable def box501 : List (Fin 31) := [4,5,12,17,20,22,26]
private noncomputable def box502 : List (Fin 31) := [3,4,8,12,20,25,30]
private noncomputable def box503 : List (Fin 31) := [2,8,12,15,19,22,27]
private noncomputable def box504 : List (Fin 31) := [4,7,12,15,19,21,26]
private noncomputable def box505 : List (Fin 31) := [1,5,12,15,19,24,30]
private noncomputable def leaf71 : SignCertificate.Tree 31 := .leaf [(46159,box72),(43710,box481),(93,box482),(713,box483),(8711,box484),(23560,box485),(14446,box486),(17701,box487),(11594,box488),(15469,box10),(15996,box489),(310,box490),(9331,box491),(310,box492),(7223,box493),(217,box494),(5797,box495),(3627,box496),(5611,box497),(434,box498),(12462,box499),(8587,box500),(2542,box501),(496,box502),(1922,box503),(527,box504),(15376,box505)] [] 61628
private theorem checked71 : leaf71.checkCount tally 6 593775 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 30 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box506 : List (Fin 31) := [1,6,11,12,13,27,30]
private noncomputable def box507 : List (Fin 31) := [1,6,10,16,19,23,27]
private noncomputable def box508 : List (Fin 31) := [1,6,10,14,15,23,30]
private noncomputable def box509 : List (Fin 31) := [1,5,12,16,20,22,27]
private noncomputable def box510 : List (Fin 31) := [2,6,9,12,17,25,28]
private noncomputable def box511 : List (Fin 31) := [0,6,10,14,18,27,30]
private noncomputable def box512 : List (Fin 31) := [0,6,10,18,21,25,29]
private noncomputable def box513 : List (Fin 31) := [0,6,8,18,21,27,29]
private noncomputable def box514 : List (Fin 31) := [3,4,9,13,20,24,26]
private noncomputable def box515 : List (Fin 31) := [2,3,16,18,19,22,26]
private noncomputable def box516 : List (Fin 31) := [2,3,14,17,20,22,26]
private noncomputable def leaf72 : SignCertificate.Tree 31 := .leaf [(31,box506),(155,box507),(124,box508),(31,box509),(93,box510),(62,box511),(124,box512),(31,box513),(155,box514),(31,box515),(124,box516)] [] 217
private theorem checked72 : leaf72.checkCount tally 6 593775 mask70 pos70 neg15 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 30 6 pos70 neg15 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf72 thresholdOK eq70 checked72
private theorem ok70 : SignCertificate.Excludes 30 6 pos68 neg15 := SignCertificate.splitExcludes box481 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 30 6 pos66 neg15 := SignCertificate.splitExcludes box460 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 30 6 pos56 neg15 := SignCertificate.splitExcludes box451 (by decide) ok68 ok67
private theorem ok56 : SignCertificate.Excludes 30 6 pos54 neg15 := SignCertificate.splitExcludes box358 (by decide) ok66 ok57
private theorem ok54 : SignCertificate.Excludes 30 6 pos52 neg15 := SignCertificate.splitExcludes box350 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 30 6 pos50 neg15 := SignCertificate.splitExcludes box335 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 30 6 pos48 neg15 := SignCertificate.splitExcludes box322 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 30 6 pos46 neg15 := SignCertificate.splitExcludes box312 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 30 6 pos44 neg15 := SignCertificate.splitExcludes box301 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 30 6 pos20 neg15 := SignCertificate.splitExcludes box284 (by decide) ok46 ok45
private theorem ok20 : SignCertificate.Excludes 30 6 pos18 neg15 := SignCertificate.splitExcludes box88 (by decide) ok44 ok21
private theorem ok18 : SignCertificate.Excludes 30 6 pos16 neg15 := SignCertificate.splitExcludes box83 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 30 6 pos13 neg15 := SignCertificate.splitExcludes box73 (by decide) ok18 ok17
private noncomputable def box517 : List (Fin 31) := [1,3,5,13,18,25,29]
private noncomputable def pos73 := box517 :: pos15
private noncomputable def neg73 := box517 :: neg0
private noncomputable def mask73 := fullMask 1 box517 ||| mask15
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box517 ||| a) eq15
private noncomputable def box518 : List (Fin 31) := [5,8,11,15,16,23,28]
private noncomputable def box519 : List (Fin 31) := [6,7,11,16,19,23,26]
private noncomputable def box520 : List (Fin 31) := [7,8,10,14,16,21,30]
private noncomputable def box521 : List (Fin 31) := [4,8,14,16,17,21,28]
private noncomputable def box522 : List (Fin 31) := [6,8,10,14,20,21,28]
private noncomputable def box523 : List (Fin 31) := [2,6,11,16,20,23,30]
private noncomputable def box524 : List (Fin 31) := [2,7,10,15,20,23,30]
private noncomputable def box525 : List (Fin 31) := [2,8,11,17,20,24,28]
private noncomputable def box526 : List (Fin 31) := [4,7,10,15,18,23,28]
private noncomputable def box527 : List (Fin 31) := [3,7,10,16,20,23,28]
private noncomputable def box528 : List (Fin 31) := [7,10,11,15,20,21,26]
private noncomputable def leaf74 : SignCertificate.Tree 31 := .leaf [(651,box517),(434,box10),(124,box518),(31,box519),(31,box520),(124,box521),(62,box522),(62,box523),(124,box524),(31,box525),(31,box526),(62,box527),(155,box528)] [] 434
private theorem checked74 : leaf74.checkCount tally 6 593775 mask15 pos15 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 30 6 pos15 neg73 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf74 thresholdOK eq15 checked74
private noncomputable def box529 : List (Fin 31) := [3,4,6,13,15,21,25]
private noncomputable def pos75 := box529 :: pos73
private noncomputable def neg75 := box529 :: neg0
private noncomputable def mask75 : Nat := unionDigits% 31 1 1 seedMask [1,4,7,11,19,23,26] [2,4,6,10,15,20,29] [0,8,11,12,19,24,29] [1,3,10,15,18,20,25] [3,6,7,10,14,18,23] [0,2,9,18,23,27,29] [1,3,5,13,18,25,29] [3,4,6,13,15,21,25]
private theorem cached75 : fullMask 1 box529 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box529 ||| a) eq73).trans cached75
private noncomputable def box530 : List (Fin 31) := [1,7,14,19,20,27,29]
private noncomputable def box531 : List (Fin 31) := [1,8,11,16,19,28,30]
private noncomputable def box532 : List (Fin 31) := [2,9,11,16,19,23,29]
private noncomputable def box533 : List (Fin 31) := [2,7,11,17,19,27,28]
private noncomputable def box534 : List (Fin 31) := [2,5,13,18,20,23,30]
private noncomputable def box535 : List (Fin 31) := [1,8,10,16,20,28,30]
private noncomputable def box536 : List (Fin 31) := [1,7,10,16,23,26,30]
private noncomputable def box537 : List (Fin 31) := [1,7,11,17,19,29,30]
private noncomputable def box538 : List (Fin 31) := [2,8,10,14,20,26,29]
private noncomputable def leaf76 : SignCertificate.Tree 31 := .leaf [(31,box530),(310,box529),(217,box10),(93,box531),(62,box532),(31,box533),(31,box534),(31,box535),(31,box536),(31,box537),(93,box538)] [] 217
private theorem checked76 : leaf76.checkCount tally 6 593775 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 30 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box539 : List (Fin 31) := [1,6,10,13,15,20,26]
private noncomputable def pos77 := box539 :: pos75
private noncomputable def neg77 := box539 :: neg0
private noncomputable def mask77 := fullMask 1 box539 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box539 ||| a) eq75
private noncomputable def box540 : List (Fin 31) := [3,4,8,17,22,28,30]
private noncomputable def box541 : List (Fin 31) := [3,4,7,20,25,28,30]
private noncomputable def box542 : List (Fin 31) := [3,5,8,16,21,25,30]
private noncomputable def box543 : List (Fin 31) := [3,5,14,17,19,23,29]
private noncomputable def box544 : List (Fin 31) := [4,6,8,18,19,25,29]
private noncomputable def box545 : List (Fin 31) := [4,5,10,17,19,24,29]
private noncomputable def box546 : List (Fin 31) := [2,4,8,19,23,29,30]
private noncomputable def leaf78 : SignCertificate.Tree 31 := .leaf [(31,box540),(31,box541),(372,box539),(93,box542),(217,box10),(62,box543),(31,box544),(62,box545),(62,box546)] [] 217
private theorem checked78 : leaf78.checkCount tally 6 593775 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 30 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf78 thresholdOK eq75 checked78
private theorem ok77 : SignCertificate.Excludes 30 6 pos75 neg0 := SignCertificate.splitExcludes box539 (by decide) region10 ok78
private theorem ok75 : SignCertificate.Excludes 30 6 pos73 neg0 := SignCertificate.splitExcludes box529 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 30 6 pos15 neg0 := SignCertificate.splitExcludes box517 (by decide) ok75 ok74
private theorem ok15 : SignCertificate.Excludes 30 6 pos13 neg0 := SignCertificate.splitExcludes box72 (by decide) ok73 ok16
private theorem ok13 : SignCertificate.Excludes 30 6 pos11 neg0 := SignCertificate.splitExcludes box62 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 30 6 pos5 neg0 := SignCertificate.splitExcludes box50 (by decide) ok13 ok12
private theorem ok5 : SignCertificate.Excludes 30 6 pos3 neg0 := SignCertificate.splitExcludes box32 (by decide) ok11 ok6
private theorem ok3 : SignCertificate.Excludes 30 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 30 6 seedPos neg0 := SignCertificate.splitExcludes box11 (by decide) ok3 ok2
private noncomputable def box547 : List (Fin 31) := [0,5,8,15,20,26,30]
private noncomputable def pos80 := box547 :: pos0
private noncomputable def neg80 := box547 :: seedNeg
private noncomputable def mask80 := fullMask 1 box547 ||| mask0
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box547 ||| a) eq0
private noncomputable def box548 : List (Fin 31) := [1,4,12,13,16,21,27]
private noncomputable def pos81 := box548 :: pos0
private noncomputable def neg81 := box548 :: neg80
private noncomputable def mask81 := fullMask 1 box548 ||| mask0
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box548 ||| a) eq0
private noncomputable def box549 : List (Fin 31) := [2,6,10,18,23,24,29]
private noncomputable def box550 : List (Fin 31) := [2,8,11,17,23,24,28]
private noncomputable def box551 : List (Fin 31) := [3,6,9,17,19,25,29]
private noncomputable def box552 : List (Fin 31) := [3,7,10,18,19,24,28]
private noncomputable def box553 : List (Fin 31) := [3,7,11,18,19,23,28]
private noncomputable def box554 : List (Fin 31) := [6,10,11,18,22,23,25]
private noncomputable def box555 : List (Fin 31) := [2,7,11,14,21,25,29]
private noncomputable def box556 : List (Fin 31) := [7,9,11,17,21,24,25]
private noncomputable def box557 : List (Fin 31) := [3,8,10,14,19,23,29]
private noncomputable def box558 : List (Fin 31) := [3,9,10,18,19,23,28]
private noncomputable def leaf82 : SignCertificate.Tree 31 := .leaf [(217,box547),(279,box548),(62,box549),(31,box550),(62,box551),(62,box552),(31,box553),(31,box554),(62,box555),(62,box556),(31,box557),(31,box558)] [] 217
private theorem checked82 : leaf82.checkCount tally 6 593775 mask0 pos0 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 30 6 pos0 neg81 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf82 thresholdOK eq0 checked82
private noncomputable def box559 : List (Fin 31) := [1,4,9,14,19,23,25]
private noncomputable def pos83 := box559 :: pos81
private noncomputable def neg83 := box559 :: neg80
private noncomputable def mask83 := fullMask 1 box559 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box559 ||| a) eq81
private noncomputable def box560 : List (Fin 31) := [8,11,12,13,19,22,27]
private noncomputable def box561 : List (Fin 31) := [4,9,13,16,18,21,28]
private noncomputable def box562 : List (Fin 31) := [3,8,11,13,17,26,29]
private noncomputable def box563 : List (Fin 31) := [3,6,12,13,18,28,29]
private noncomputable def box564 : List (Fin 31) := [3,10,12,16,17,22,29]
private noncomputable def box565 : List (Fin 31) := [3,7,12,16,18,22,29]
private noncomputable def leaf84 : SignCertificate.Tree 31 := .leaf [(31,box560),(217,box547),(62,box561),(434,box559),(31,box562),(93,box563),(31,box564),(62,box565)] [] 217
private theorem checked84 : leaf84.checkCount tally 6 593775 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 30 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box566 : List (Fin 31) := [1,3,6,11,17,23,29]
private noncomputable def pos85 := box566 :: pos83
private noncomputable def neg85 := box566 :: neg80
private noncomputable def mask85 := fullMask 1 box566 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box566 ||| a) eq83
private noncomputable def box567 : List (Fin 31) := [4,7,11,16,19,24,27]
private noncomputable def box568 : List (Fin 31) := [4,7,10,14,19,24,28]
private noncomputable def box569 : List (Fin 31) := [2,11,14,16,21,25,27]
private noncomputable def box570 : List (Fin 31) := [2,10,13,18,22,24,27]
private noncomputable def box571 : List (Fin 31) := [4,7,13,18,19,22,27]
private noncomputable def box572 : List (Fin 31) := [4,8,12,15,20,22,27]
private noncomputable def box573 : List (Fin 31) := [4,9,12,14,18,22,28]
private noncomputable def box574 : List (Fin 31) := [4,10,11,15,19,21,28]
private noncomputable def box575 : List (Fin 31) := [7,9,13,15,19,24,25]
private noncomputable def box576 : List (Fin 31) := [2,10,12,19,21,25,27]
private noncomputable def box577 : List (Fin 31) := [7,10,12,16,20,22,25]
private noncomputable def box578 : List (Fin 31) := [2,10,14,16,19,24,28]
private noncomputable def box579 : List (Fin 31) := [2,9,13,16,20,24,28]
private noncomputable def box580 : List (Fin 31) := [4,7,13,14,19,25,27]
private noncomputable def box581 : List (Fin 31) := [2,9,13,18,21,25,27]
private noncomputable def leaf86 : SignCertificate.Tree 31 := .leaf [(1736,box547),(1736,box566),(124,box567),(496,box568),(248,box569),(310,box570),(279,box571),(31,box572),(651,box573),(62,box574),(279,box575),(155,box576),(465,box577),(248,box578),(279,box579),(93,box580),(496,box581)] [] 1736
private theorem checked86 : leaf86.checkCount tally 6 593775 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 30 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box582 : List (Fin 31) := [0,5,10,12,20,25,30]
private noncomputable def pos87 := box582 :: pos85
private noncomputable def neg87 := box582 :: neg80
private noncomputable def mask87 := fullMask 1 box582 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box582 ||| a) eq85
private noncomputable def box583 : List (Fin 31) := [3,6,9,12,15,17,23]
private noncomputable def pos88 := box583 :: pos85
private noncomputable def neg88 := box583 :: neg87
private noncomputable def mask88 := fullMask 1 box583 ||| mask85
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box583 ||| a) eq85
private noncomputable def box584 : List (Fin 31) := [2,4,14,18,22,27,29]
private noncomputable def box585 : List (Fin 31) := [2,4,13,18,24,26,29]
private noncomputable def box586 : List (Fin 31) := [2,7,11,17,22,25,28]
private noncomputable def box587 : List (Fin 31) := [1,8,13,20,22,25,29]
private noncomputable def box588 : List (Fin 31) := [1,8,14,18,21,26,29]
private noncomputable def box589 : List (Fin 31) := [2,4,14,20,21,27,29]
private noncomputable def box590 : List (Fin 31) := [1,7,17,21,23,27,28]
private noncomputable def box591 : List (Fin 31) := [1,11,14,19,22,26,28]
private noncomputable def box592 : List (Fin 31) := [2,8,11,16,21,25,28]
private noncomputable def box593 : List (Fin 31) := [1,8,10,19,24,27,29]
private noncomputable def leaf89 : SignCertificate.Tree 31 := .leaf [(217,box547),(620,box583),(93,box584),(31,box585),(217,box582),(155,box586),(31,box587),(31,box588),(124,box589),(93,box590),(155,box591),(31,box592),(124,box593)] [] 434
private theorem checked89 : leaf89.checkCount tally 6 593775 mask85 pos85 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 30 6 pos85 neg88 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf89 thresholdOK eq85 checked89
private noncomputable def box594 : List (Fin 31) := [1,6,8,13,17,22,28]
private noncomputable def pos90 := box594 :: pos88
private noncomputable def neg90 := box594 :: neg87
private noncomputable def mask90 := fullMask 1 box594 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box594 ||| a) eq88
private noncomputable def box595 : List (Fin 31) := [2,4,15,18,24,25,29]
private noncomputable def box596 : List (Fin 31) := [3,7,14,16,19,24,27]
private noncomputable def box597 : List (Fin 31) := [4,9,11,16,19,24,26]
private noncomputable def box598 : List (Fin 31) := [2,4,14,19,21,26,29]
private noncomputable def box599 : List (Fin 31) := [3,7,11,18,20,24,27]
private noncomputable def box600 : List (Fin 31) := [3,9,11,16,21,23,27]
private noncomputable def box601 : List (Fin 31) := [4,10,14,15,18,23,26]
private noncomputable def leaf91 : SignCertificate.Tree 31 := .leaf [(310,box594),(31,box595),(93,box596),(217,box582),(31,box597),(93,box598),(31,box599),(93,box600),(62,box601)] [] 217
private theorem checked91 : leaf91.checkCount tally 6 593775 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 30 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box602 : List (Fin 31) := [3,4,6,11,15,22,26]
private noncomputable def pos92 := box602 :: pos90
private noncomputable def neg92 := box602 :: neg87
private noncomputable def mask92 := fullMask 1 box602 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box602 ||| a) eq90
private noncomputable def box603 : List (Fin 31) := [1,9,13,18,20,26,29]
private noncomputable def box604 : List (Fin 31) := [1,8,14,19,23,24,29]
private noncomputable def box605 : List (Fin 31) := [2,8,13,17,21,23,28]
private noncomputable def box606 : List (Fin 31) := [1,12,15,17,21,24,29]
private noncomputable def box607 : List (Fin 31) := [2,9,14,16,19,24,28]
private noncomputable def box608 : List (Fin 31) := [1,9,16,18,19,27,29]
private noncomputable def leaf93 : SignCertificate.Tree 31 := .leaf [(310,box602),(217,box582),(31,box603),(31,box604),(124,box605),(62,box606),(93,box607),(93,box608)] [] 217
private theorem checked93 : leaf93.checkCount tally 6 593775 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 30 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box609 : List (Fin 31) := [1,8,11,14,17,19,23]
private noncomputable def pos94 := box609 :: pos92
private noncomputable def neg94 := box609 :: neg87
private noncomputable def mask94 : Nat := unionDigits% 31 1 1 seedMask [0,9,12,17,22,24,27] [1,4,12,13,16,21,27] [1,4,9,14,19,23,25] [1,3,6,11,17,23,29] [3,6,9,12,15,17,23] [1,6,8,13,17,22,28] [3,4,6,11,15,22,26] [1,8,11,14,17,19,23]
private theorem cached94 : fullMask 1 box609 ||| mask92 = mask94 := by decide +kernel
private theorem eq94 : fullUnion 1 pos94 = mask94 := (congrArg (fun a => fullMask 1 box609 ||| a) eq92).trans cached94
private noncomputable def box610 : List (Fin 31) := [4,6,7,15,23,27,29]
private noncomputable def box611 : List (Fin 31) := [3,5,7,18,24,27,29]
private noncomputable def box612 : List (Fin 31) := [3,6,13,16,20,26,27]
private noncomputable def box613 : List (Fin 31) := [3,6,10,16,22,24,28]
private noncomputable def box614 : List (Fin 31) := [3,6,9,15,22,27,28]
private noncomputable def box615 : List (Fin 31) := [3,4,12,16,23,25,29]
private noncomputable def box616 : List (Fin 31) := [2,4,14,23,24,26,28]
private noncomputable def box617 : List (Fin 31) := [2,7,13,16,19,26,28]
private noncomputable def box618 : List (Fin 31) := [2,4,13,18,21,26,29]
private noncomputable def box619 : List (Fin 31) := [4,6,7,18,21,26,29]
private noncomputable def leaf95 : SignCertificate.Tree 31 := .leaf [(93,box547),(1736,box609),(341,box610),(62,box611),(124,box612),(155,box116),(93,box613),(775,box614),(93,box615),(1209,box582),(62,box616),(217,box617),(589,box618),(217,box619)] [] 1302
private theorem checked95 : leaf95.checkCount tally 6 593775 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 30 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box620 : List (Fin 31) := [2,6,8,14,17,19,26]
private noncomputable def pos96 := box620 :: pos94
private noncomputable def neg96 := box620 :: neg87
private noncomputable def mask96 := fullMask 1 box620 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box620 ||| a) eq94
private noncomputable def box621 : List (Fin 31) := [1,10,13,18,22,24,29]
private noncomputable def box622 : List (Fin 31) := [1,12,14,16,23,24,29]
private noncomputable def box623 : List (Fin 31) := [1,4,16,20,23,28,29]
private noncomputable def box624 : List (Fin 31) := [4,8,9,13,23,24,28]
private noncomputable def box625 : List (Fin 31) := [3,8,11,13,21,24,28]
private noncomputable def box626 : List (Fin 31) := [4,8,11,13,21,24,27]
private noncomputable def leaf97 : SignCertificate.Tree 31 := .leaf [(403,box620),(31,box621),(217,box582),(62,box622),(124,box623),(31,box299),(31,box624),(31,box625),(31,box626)] [] 217
private theorem checked97 : leaf97.checkCount tally 6 593775 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 30 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box627 : List (Fin 31) := [2,4,9,12,14,19,28]
private noncomputable def pos98 := box627 :: pos96
private noncomputable def neg98 := box627 :: neg87
private noncomputable def mask98 := fullMask 1 box627 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box627 ||| a) eq96
private noncomputable def box628 : List (Fin 31) := [5,7,14,16,22,23,25]
private noncomputable def box629 : List (Fin 31) := [1,7,11,20,23,25,29]
private noncomputable def box630 : List (Fin 31) := [1,11,16,21,23,25,27]
private noncomputable def box631 : List (Fin 31) := [3,7,14,18,20,24,26]
private noncomputable def box632 : List (Fin 31) := [3,6,16,18,23,24,26]
private noncomputable def box633 : List (Fin 31) := [3,7,11,17,20,24,27]
private noncomputable def box634 : List (Fin 31) := [1,7,16,18,22,24,29]
private noncomputable def box635 : List (Fin 31) := [6,8,10,17,18,22,27]
private noncomputable def box636 : List (Fin 31) := [6,8,13,15,18,22,26]
private noncomputable def box637 : List (Fin 31) := [5,8,11,16,18,24,26]
private noncomputable def leaf99 : SignCertificate.Tree 31 := .leaf [(279,box547),(31,box628),(651,box627),(31,box629),(217,box630),(31,box631),(31,box632),(155,box633),(155,box582),(186,box634),(62,box635),(62,box636),(31,box637)] [] 434
private theorem checked99 : leaf99.checkCount tally 6 593775 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 30 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box638 : List (Fin 31) := [1,4,6,11,18,24,29]
private noncomputable def pos100 := box638 :: pos98
private noncomputable def neg100 := box638 :: neg87
private noncomputable def mask100 := fullMask 1 box638 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box638 ||| a) eq98
private noncomputable def box639 : List (Fin 31) := [2,8,14,16,21,23,28]
private noncomputable def box640 : List (Fin 31) := [2,8,13,17,21,25,27]
private noncomputable def box641 : List (Fin 31) := [3,9,13,15,19,23,27]
private noncomputable def box642 : List (Fin 31) := [3,9,14,16,19,22,27]
private noncomputable def box643 : List (Fin 31) := [3,7,14,17,19,23,27]
private noncomputable def box644 : List (Fin 31) := [3,8,10,15,21,25,27]
private noncomputable def box645 : List (Fin 31) := [3,8,12,15,20,22,28]
private noncomputable def box646 : List (Fin 31) := [6,9,13,16,17,22,26]
private noncomputable def box647 : List (Fin 31) := [3,7,9,15,20,26,28]
private noncomputable def box648 : List (Fin 31) := [2,9,14,15,21,26,27]
private noncomputable def box649 : List (Fin 31) := [2,6,13,15,22,26,28]
private noncomputable def box650 : List (Fin 31) := [2,8,12,17,19,25,28]
private noncomputable def box651 : List (Fin 31) := [5,8,13,17,19,21,26]
private noncomputable def leaf101 : SignCertificate.Tree 31 := .leaf [(496,box639),(62,box640),(868,box638),(806,box582),(186,box641),(341,box642),(186,box643),(62,box644),(31,box645),(248,box646),(62,box547),(62,box647),(31,box648),(248,box649),(31,box650),(124,box651)] [] 868
private theorem checked101 : leaf101.checkCount tally 6 593775 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 30 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box652 : List (Fin 31) := [1,7,10,14,16,21,27]
private noncomputable def pos102 := box652 :: pos100
private noncomputable def neg102 := box652 :: neg87
private noncomputable def mask102 := fullMask 1 box652 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box652 ||| a) eq100
private noncomputable def box653 : List (Fin 31) := [4,6,13,17,20,24,26]
private noncomputable def box654 : List (Fin 31) := [4,6,12,18,20,24,26]
private noncomputable def box655 : List (Fin 31) := [3,6,9,18,19,24,29]
private noncomputable def box656 : List (Fin 31) := [2,4,18,22,23,25,28]
private noncomputable def box657 : List (Fin 31) := [3,4,9,18,22,26,29]
private noncomputable def leaf103 : SignCertificate.Tree 31 := .leaf [(403,box652),(31,box547),(186,box582),(31,box653),(62,box654),(124,box655),(31,box656),(93,box657)] [] 217
private theorem checked103 : leaf103.checkCount tally 6 593775 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 30 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box658 : List (Fin 31) := [1,3,9,14,17,23,29]
private noncomputable def pos104 := box658 :: pos102
private noncomputable def neg104 := box658 :: neg87
private noncomputable def mask104 := fullMask 1 box658 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box658 ||| a) eq102
private noncomputable def box659 : List (Fin 31) := [2,8,13,17,19,24,28]
private noncomputable def box660 : List (Fin 31) := [4,7,12,15,18,22,28]
private noncomputable def box661 : List (Fin 31) := [2,11,14,15,21,24,27]
private noncomputable def box662 : List (Fin 31) := [2,8,14,16,22,24,27]
private noncomputable def box663 : List (Fin 31) := [2,6,11,15,22,27,28]
private noncomputable def box664 : List (Fin 31) := [5,7,11,16,18,25,26]
private noncomputable def box665 : List (Fin 31) := [2,8,11,18,21,26,27]
private noncomputable def box666 : List (Fin 31) := [6,7,11,13,19,24,27]
private noncomputable def box667 : List (Fin 31) := [4,7,11,16,20,22,27]
private noncomputable def box668 : List (Fin 31) := [4,6,10,15,19,24,28]
private noncomputable def box669 : List (Fin 31) := [2,6,14,17,21,24,28]
private noncomputable def box670 : List (Fin 31) := [4,6,13,16,19,23,27]
private noncomputable def box671 : List (Fin 31) := [2,6,12,16,22,25,28]
private noncomputable def box672 : List (Fin 31) := [5,8,12,16,18,22,26]
private noncomputable def box673 : List (Fin 31) := [4,7,13,16,21,22,26]
private noncomputable def box674 : List (Fin 31) := [6,10,11,15,19,21,26]
private noncomputable def box675 : List (Fin 31) := [5,7,13,16,19,22,26]
private noncomputable def leaf105 : SignCertificate.Tree 31 := .leaf [(434,box659),(155,box660),(775,box582),(310,box547),(1085,box658),(62,box661),(31,box662),(93,box663),(124,box664),(279,box665),(155,box666),(341,box667),(217,box668),(62,box669),(124,box670),(124,box671),(62,box150),(31,box672),(248,box673),(31,box674),(62,box675)] [] 1085
private theorem checked105 : leaf105.checkCount tally 6 593775 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 30 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box676 : List (Fin 31) := [1,2,8,15,21,24,29]
private noncomputable def pos106 := box676 :: pos104
private noncomputable def neg106 := box676 :: neg87
private noncomputable def mask106 := fullMask 1 box676 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box676 ||| a) eq104
private noncomputable def box677 : List (Fin 31) := [4,6,14,17,18,22,28]
private noncomputable def box678 : List (Fin 31) := [4,8,11,14,19,23,27]
private noncomputable def box679 : List (Fin 31) := [4,8,13,14,19,22,27]
private noncomputable def box680 : List (Fin 31) := [4,8,12,14,18,23,27]
private noncomputable def box681 : List (Fin 31) := [4,6,13,16,18,24,27]
private noncomputable def box682 : List (Fin 31) := [6,8,13,16,17,22,26]
private noncomputable def box683 : List (Fin 31) := [3,6,14,17,20,23,27]
private noncomputable def box684 : List (Fin 31) := [3,9,14,16,19,23,26]
private noncomputable def box685 : List (Fin 31) := [3,6,11,16,18,26,28]
private noncomputable def box686 : List (Fin 31) := [3,6,9,16,20,26,28]
private noncomputable def box687 : List (Fin 31) := [6,7,13,16,18,22,26]
private noncomputable def box688 : List (Fin 31) := [4,7,10,17,19,23,27]
private noncomputable def box689 : List (Fin 31) := [5,9,11,14,17,23,27]
private noncomputable def box690 : List (Fin 31) := [3,7,11,16,19,23,28]
private noncomputable def box691 : List (Fin 31) := [4,7,11,13,17,26,28]
private noncomputable def box692 : List (Fin 31) := [3,8,14,16,19,22,27]
private noncomputable def box693 : List (Fin 31) := [4,6,9,16,22,25,27]
private noncomputable def leaf107 : SignCertificate.Tree 31 := .leaf [(1395,box582),(124,box547),(1519,box676),(155,box677),(93,box678),(372,box679),(372,box680),(62,box681),(62,box682),(124,box683),(93,box684),(434,box685),(31,box686),(496,box687),(124,box688),(93,box689),(620,box690),(279,box691),(217,box692),(62,box693)] [] 1519
private theorem checked107 : leaf107.checkCount tally 6 593775 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 30 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box694 : List (Fin 31) := [1,6,11,16,19,21,24]
private noncomputable def pos108 := box694 :: pos106
private noncomputable def neg108 := box694 :: neg87
private noncomputable def mask108 := fullMask 1 box694 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box694 ||| a) eq106
private noncomputable def box695 : List (Fin 31) := [2,8,10,17,18,25,29]
private noncomputable def box696 : List (Fin 31) := [2,8,10,15,21,26,28]
private noncomputable def box697 : List (Fin 31) := [2,8,10,14,19,26,29]
private noncomputable def box698 : List (Fin 31) := [3,8,10,17,20,23,27]
private noncomputable def box699 : List (Fin 31) := [4,8,9,14,18,25,28]
private noncomputable def box700 : List (Fin 31) := [4,7,10,14,17,25,28]
private noncomputable def box701 : List (Fin 31) := [3,4,9,17,21,28,29]
private noncomputable def box702 : List (Fin 31) := [3,9,12,14,18,23,28]
private noncomputable def box703 : List (Fin 31) := [3,4,12,14,23,26,29]
private noncomputable def box704 : List (Fin 31) := [2,4,13,15,22,27,29]
private noncomputable def box705 : List (Fin 31) := [3,7,9,13,18,27,29]
private noncomputable def box706 : List (Fin 31) := [3,8,9,16,18,26,28]
private noncomputable def leaf109 : SignCertificate.Tree 31 := .leaf [(62,box695),(31,box696),(62,box697),(93,box698),(1519,box694),(155,box699),(310,box700),(527,box582),(558,box547),(62,box701),(403,box702),(62,box703),(496,box704),(341,box705),(124,box706)] [] 1085
private theorem checked109 : leaf109.checkCount tally 6 593775 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 30 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box707 : List (Fin 31) := [1,7,8,11,16,21,29]
private noncomputable def pos110 := box707 :: pos108
private noncomputable def neg110 := box707 :: neg87
private noncomputable def mask110 : Nat := unionDigits% 31 1 1 mask94 [2,6,8,14,17,19,26] [2,4,9,12,14,19,28] [1,4,6,11,18,24,29] [1,7,10,14,16,21,27] [1,3,9,14,17,23,29] [1,2,8,15,21,24,29] [1,6,11,16,19,21,24] [1,7,8,11,16,21,29]
private theorem cached110 : fullMask 1 box707 ||| mask108 = mask110 := by decide +kernel
private theorem eq110 : fullUnion 1 pos110 = mask110 := (congrArg (fun a => fullMask 1 box707 ||| a) eq108).trans cached110
private noncomputable def box708 : List (Fin 31) := [4,9,12,14,18,23,26]
private noncomputable def box709 : List (Fin 31) := [3,6,14,16,19,24,27]
private noncomputable def box710 : List (Fin 31) := [2,4,15,18,22,26,28]
private noncomputable def box711 : List (Fin 31) := [3,6,13,15,21,24,27]
private noncomputable def box712 : List (Fin 31) := [3,6,9,17,22,24,28]
private noncomputable def box713 : List (Fin 31) := [2,8,14,17,22,23,27]
private noncomputable def box714 : List (Fin 31) := [2,9,13,17,19,23,28]
private noncomputable def leaf111 : SignCertificate.Tree 31 := .leaf [(217,box707),(93,box708),(217,box582),(124,box709),(124,box710),(62,box711),(31,box712),(31,box713),(62,box714)] [] 217
private theorem checked111 : leaf111.checkCount tally 6 593775 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 30 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box715 : List (Fin 31) := [1,2,7,17,21,26,29]
private noncomputable def pos112 := box715 :: pos110
private noncomputable def neg112 := box715 :: neg87
private noncomputable def mask112 := fullMask 1 box715 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box715 ||| a) eq110
private noncomputable def box716 : List (Fin 31) := [4,8,11,14,16,24,28]
private noncomputable def box717 : List (Fin 31) := [3,6,12,16,19,23,28]
private noncomputable def box718 : List (Fin 31) := [3,8,15,16,18,22,27]
private noncomputable def box719 : List (Fin 31) := [3,9,12,15,18,23,27]
private noncomputable def box720 : List (Fin 31) := [6,9,13,15,19,22,24]
private noncomputable def box721 : List (Fin 31) := [4,9,10,14,18,23,27]
private noncomputable def box722 : List (Fin 31) := [4,8,11,14,19,22,27]
private noncomputable def box723 : List (Fin 31) := [3,9,11,14,18,23,28]
private noncomputable def box724 : List (Fin 31) := [4,6,13,14,18,23,28]
private noncomputable def box725 : List (Fin 31) := [4,6,11,15,18,23,28]
private noncomputable def box726 : List (Fin 31) := [3,8,9,16,23,24,27]
private noncomputable def leaf113 : SignCertificate.Tree 31 := .leaf [(217,box582),(217,box715),(62,box716),(62,box717),(62,box718),(31,box719),(93,box720),(31,box721),(62,box722),(31,box723),(31,box724),(31,box725),(31,box726)] [] 217
private theorem checked113 : leaf113.checkCount tally 6 593775 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 30 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box727 : List (Fin 31) := [1,4,8,11,21,26,28]
private noncomputable def pos114 := box727 :: pos112
private noncomputable def neg114 := box727 :: neg87
private noncomputable def mask114 := fullMask 1 box727 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box727 ||| a) eq112
private noncomputable def box728 : List (Fin 31) := [2,6,15,16,18,24,29]
private noncomputable def box729 : List (Fin 31) := [2,6,13,17,19,23,29]
private noncomputable def box730 : List (Fin 31) := [3,7,13,16,19,22,27]
private noncomputable def box731 : List (Fin 31) := [6,9,13,17,18,21,24]
private noncomputable def box732 : List (Fin 31) := [3,7,9,15,18,24,29]
private noncomputable def box733 : List (Fin 31) := [2,9,14,16,17,23,29]
private noncomputable def box734 : List (Fin 31) := [3,9,13,15,17,23,27]
private noncomputable def box735 : List (Fin 31) := [7,9,14,15,18,21,24]
private noncomputable def box736 : List (Fin 31) := [2,6,14,17,23,24,27]
private noncomputable def leaf115 : SignCertificate.Tree 31 := .leaf [(217,box727),(217,box582),(62,box728),(93,box729),(124,box730),(31,box731),(31,box732),(31,box733),(62,box734),(62,box735),(31,box736)] [] 217
private theorem checked115 : leaf115.checkCount tally 6 593775 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 30 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box737 : List (Fin 31) := [2,4,7,9,16,24,29]
private noncomputable def pos116 := box737 :: pos114
private noncomputable def neg116 := box737 :: neg87
private noncomputable def mask116 := fullMask 1 box737 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box737 ||| a) eq114
private noncomputable def box738 : List (Fin 31) := [1,9,14,18,20,26,28]
private noncomputable def box739 : List (Fin 31) := [1,11,14,18,21,24,28]
private noncomputable def box740 : List (Fin 31) := [1,11,16,17,19,27,28]
private noncomputable def box741 : List (Fin 31) := [2,10,14,18,19,21,28]
private noncomputable def box742 : List (Fin 31) := [5,6,13,15,19,21,27]
private noncomputable def box743 : List (Fin 31) := [4,6,13,17,19,21,27]
private noncomputable def box744 : List (Fin 31) := [3,11,13,15,18,22,26]
private noncomputable def box745 : List (Fin 31) := [3,8,13,15,18,22,27]
private noncomputable def box746 : List (Fin 31) := [3,7,13,15,19,22,27]
private noncomputable def box747 : List (Fin 31) := [3,8,12,15,19,23,26]
private noncomputable def box748 : List (Fin 31) := [1,10,15,19,22,23,28]
private noncomputable def box749 : List (Fin 31) := [1,6,16,18,23,26,28]
private noncomputable def box750 : List (Fin 31) := [3,6,11,17,20,23,27]
private noncomputable def box751 : List (Fin 31) := [3,6,13,17,20,22,27]
private noncomputable def box752 : List (Fin 31) := [3,6,13,14,19,23,28]
private noncomputable def box753 : List (Fin 31) := [3,8,14,17,18,21,27]
private noncomputable def box754 : List (Fin 31) := [5,8,11,14,17,21,27]
private noncomputable def box755 : List (Fin 31) := [6,8,13,14,19,20,26]
private noncomputable def box756 : List (Fin 31) := [1,10,14,17,21,23,29]
private noncomputable def box757 : List (Fin 31) := [1,10,14,18,23,26,27]
private noncomputable def box758 : List (Fin 31) := [1,13,14,17,23,26,27]
private noncomputable def leaf117 : SignCertificate.Tree 31 := .leaf [(15376,box737),(1519,box547),(13888,box582),(837,box738),(1550,box739),(1333,box740),(31,box741),(155,box742),(31,box743),(2511,box744),(3131,box745),(31,box746),(1519,box747),(6541,box748),(3255,box749),(341,box750),(3193,box751),(1860,box752),(2821,box753),(2511,box754),(3906,box755),(31,box756),(1271,box757),(589,box758)] [] 15407
private theorem checked117 : leaf117.checkCount tally 6 593775 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 30 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box759 : List (Fin 31) := [1,3,12,18,21,24,26]
private noncomputable def pos118 := box759 :: pos116
private noncomputable def neg118 := box759 :: neg87
private noncomputable def mask118 := fullMask 1 box759 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box759 ||| a) eq116
private noncomputable def box760 : List (Fin 31) := [2,6,13,16,19,23,29]
private noncomputable def box761 : List (Fin 31) := [4,7,9,14,19,22,28]
private noncomputable def box762 : List (Fin 31) := [4,7,11,14,17,23,27]
private noncomputable def box763 : List (Fin 31) := [4,8,11,14,16,22,28]
private noncomputable def box764 : List (Fin 31) := [2,7,11,17,21,23,28]
private noncomputable def box765 : List (Fin 31) := [4,7,11,16,17,22,27]
private noncomputable def box766 : List (Fin 31) := [2,8,10,15,17,27,29]
private noncomputable def box767 : List (Fin 31) := [5,7,9,14,16,23,29]
private noncomputable def box768 : List (Fin 31) := [6,7,9,11,17,25,29]
private noncomputable def box769 : List (Fin 31) := [4,6,9,13,17,25,29]
private noncomputable def box770 : List (Fin 31) := [4,6,9,15,17,26,28]
private noncomputable def box771 : List (Fin 31) := [6,8,9,14,17,23,27]
private noncomputable def box772 : List (Fin 31) := [2,9,14,15,17,25,28]
private noncomputable def box773 : List (Fin 31) := [2,6,9,16,23,27,28]
private noncomputable def box774 : List (Fin 31) := [2,9,11,16,17,24,29]
private noncomputable def box775 : List (Fin 31) := [2,8,11,15,19,23,29]
private noncomputable def box776 : List (Fin 31) := [2,6,9,14,21,27,29]
private noncomputable def box777 : List (Fin 31) := [5,7,10,15,16,22,28]
private noncomputable def leaf119 : SignCertificate.Tree 31 := .leaf [(434,box760),(1302,box759),(992,box582),(310,box547),(465,box761),(62,box762),(248,box763),(93,box764),(310,box765),(155,box766),(62,box767),(155,box768),(31,box769),(186,box770),(186,box771),(93,box772),(62,box773),(31,box774),(403,box775),(31,box776),(155,box777)] [] 1302
private theorem checked119 : leaf119.checkCount tally 6 593775 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 30 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box778 : List (Fin 31) := [1,4,10,13,18,25,29]
private noncomputable def pos120 := box778 :: pos118
private noncomputable def neg120 := box778 :: neg87
private noncomputable def mask120 := fullMask 1 box778 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box778 ||| a) eq118
private noncomputable def box779 : List (Fin 31) := [2,6,14,16,21,23,28]
private noncomputable def box780 : List (Fin 31) := [2,8,12,16,21,23,27]
private noncomputable def box781 : List (Fin 31) := [6,8,12,15,17,23,24]
private noncomputable def box782 : List (Fin 31) := [2,9,14,17,19,22,27]
private noncomputable def box783 : List (Fin 31) := [2,7,11,17,19,24,28]
private noncomputable def box784 : List (Fin 31) := [3,7,10,14,19,24,27]
private noncomputable def box785 : List (Fin 31) := [3,7,9,16,21,22,28]
private noncomputable def box786 : List (Fin 31) := [3,7,9,15,21,24,27]
private noncomputable def box787 : List (Fin 31) := [3,6,10,17,19,24,27]
private noncomputable def box788 : List (Fin 31) := [6,9,12,15,19,22,23]
private noncomputable def leaf121 : SignCertificate.Tree 31 := .leaf [(93,box582),(124,box547),(217,box778),(93,box779),(31,box780),(62,box781),(62,box782),(31,box783),(62,box784),(93,box785),(31,box786),(31,box787),(31,box788)] [] 217
private theorem checked121 : leaf121.checkCount tally 6 593775 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 30 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box789 : List (Fin 31) := [2,7,11,14,18,21,24]
private noncomputable def pos122 := box789 :: pos120
private noncomputable def neg122 := box789 :: neg87
private noncomputable def mask122 := fullMask 1 box789 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box789 ||| a) eq120
private noncomputable def box790 : List (Fin 31) := [1,6,12,17,21,27,29]
private noncomputable def box791 : List (Fin 31) := [4,8,9,14,17,22,28]
private noncomputable def box792 : List (Fin 31) := [3,9,10,16,17,23,27]
private noncomputable def box793 : List (Fin 31) := [1,8,10,16,23,26,29]
private noncomputable def box794 : List (Fin 31) := [3,6,9,14,19,25,28]
private noncomputable def box795 : List (Fin 31) := [4,6,9,13,19,23,28]
private noncomputable def box796 : List (Fin 31) := [1,9,13,16,22,26,28]
private noncomputable def box797 : List (Fin 31) := [1,4,13,18,23,28,29]
private noncomputable def box798 : List (Fin 31) := [1,4,14,17,25,27,29]
private noncomputable def box799 : List (Fin 31) := [3,8,12,13,19,22,27]
private noncomputable def box800 : List (Fin 31) := [3,4,9,17,21,26,29]
private noncomputable def box801 : List (Fin 31) := [3,6,12,15,17,23,28]
private noncomputable def box802 : List (Fin 31) := [3,6,13,15,19,22,27]
private noncomputable def leaf123 : SignCertificate.Tree 31 := .leaf [(31,box790),(124,box582),(93,box547),(217,box789),(31,box791),(31,box792),(62,box793),(31,box794),(62,box795),(31,box796),(31,box797),(62,box798),(31,box799),(31,box800),(31,box801),(62,box802)] [] 217
private theorem checked123 : leaf123.checkCount tally 6 593775 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 30 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box803 : List (Fin 31) := [2,7,9,15,17,22,27]
private noncomputable def pos124 := box803 :: pos122
private noncomputable def neg124 := box803 :: neg87
private noncomputable def mask124 := fullMask 1 box803 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box803 ||| a) eq122
private noncomputable def box804 : List (Fin 31) := [3,4,10,16,21,24,29]
private noncomputable def box805 : List (Fin 31) := [1,4,14,17,24,26,29]
private noncomputable def box806 : List (Fin 31) := [4,7,8,14,19,21,29]
private noncomputable def box807 : List (Fin 31) := [3,6,11,14,18,23,28]
private noncomputable def box808 : List (Fin 31) := [3,6,11,13,19,23,28]
private noncomputable def box809 : List (Fin 31) := [1,11,13,16,21,24,28]
private noncomputable def box810 : List (Fin 31) := [4,8,12,15,16,24,25]
private noncomputable def box811 : List (Fin 31) := [3,8,13,15,19,21,26]
private noncomputable def box812 : List (Fin 31) := [1,6,15,18,22,23,29]
private noncomputable def box813 : List (Fin 31) := [4,6,8,12,20,24,28]
private noncomputable def box814 : List (Fin 31) := [4,8,11,14,18,21,26]
private noncomputable def box815 : List (Fin 31) := [1,6,11,18,21,26,29]
private noncomputable def box816 : List (Fin 31) := [1,7,14,19,20,23,29]
private noncomputable def box817 : List (Fin 31) := [4,6,8,15,19,24,27]
private noncomputable def leaf125 : SignCertificate.Tree 31 := .leaf [(31,box804),(434,box803),(31,box547),(403,box582),(217,box805),(62,box806),(93,box807),(186,box808),(93,box809),(31,box810),(124,box811),(62,box812),(31,box813),(31,box814),(31,box815),(31,box816),(31,box817)] [] 434
private theorem checked125 : leaf125.checkCount tally 6 593775 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 30 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box818 : List (Fin 31) := [0,1,17,19,24,27,29]
private noncomputable def pos126 := box818 :: pos124
private noncomputable def neg126 := box818 :: neg87
private noncomputable def mask126 : Nat := unionDigits% 31 1 1 mask110 [1,2,7,17,21,26,29] [1,4,8,11,21,26,28] [2,4,7,9,16,24,29] [1,3,12,18,21,24,26] [1,4,10,13,18,25,29] [2,7,11,14,18,21,24] [2,7,9,15,17,22,27] [0,1,17,19,24,27,29]
private theorem cached126 : fullMask 1 box818 ||| mask124 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box818 ||| a) eq124).trans cached126
private noncomputable def box819 : List (Fin 31) := [3,8,9,13,18,23,28]
private noncomputable def box820 : List (Fin 31) := [2,5,13,16,22,23,28]
private noncomputable def box821 : List (Fin 31) := [2,7,14,16,20,23,27]
private noncomputable def box822 : List (Fin 31) := [2,6,12,19,21,23,27]
private noncomputable def box823 : List (Fin 31) := [3,6,11,14,18,24,27]
private noncomputable def box824 : List (Fin 31) := [4,6,9,16,18,22,27]
private noncomputable def box825 : List (Fin 31) := [4,6,11,13,18,22,27]
private noncomputable def box826 : List (Fin 31) := [2,8,12,15,18,22,29]
private noncomputable def box827 : List (Fin 31) := [2,7,14,15,21,22,28]
private noncomputable def box828 : List (Fin 31) := [2,8,11,14,19,24,28]
private noncomputable def box829 : List (Fin 31) := [2,7,11,16,18,23,29]
private noncomputable def box830 : List (Fin 31) := [4,9,11,12,16,23,26]
private noncomputable def box831 : List (Fin 31) := [6,9,12,13,16,21,24]
private noncomputable def box832 : List (Fin 31) := [4,9,11,15,17,22,24]
private noncomputable def box833 : List (Fin 31) := [4,9,12,14,17,22,24]
private noncomputable def box834 : List (Fin 31) := [4,9,11,13,16,23,25]
private noncomputable def box835 : List (Fin 31) := [4,8,13,15,17,21,24]
private noncomputable def box836 : List (Fin 31) := [6,8,10,13,16,22,25]
private noncomputable def box837 : List (Fin 31) := [3,8,12,15,16,21,28]
private noncomputable def box838 : List (Fin 31) := [4,8,10,12,17,22,27]
private noncomputable def box839 : List (Fin 31) := [2,6,8,16,22,26,28]
private noncomputable def box840 : List (Fin 31) := [2,7,13,18,21,23,26]
private noncomputable def box841 : List (Fin 31) := [2,6,9,15,17,24,30]
private noncomputable def box842 : List (Fin 31) := [5,7,9,13,18,22,26]
private noncomputable def box843 : List (Fin 31) := [6,8,9,13,17,21,26]
private noncomputable def leaf127 : SignCertificate.Tree 31 := .leaf [(93868,box818),(38347,box819),(2263,box820),(15779,box821),(4867,box822),(21948,box823),(12927,box824),(4371,box825),(82429,box582),(5642,box826),(34720,box827),(1085,box828),(310,box829),(32736,box499),(20522,box830),(7223,box831),(2263,box832),(26288,box833),(16585,box834),(279,box835),(806,box836),(6789,box837),(16585,box838),(16616,box839),(1147,box840),(17391,box841),(15128,box842),(13671,box843)] [(70525,box10)] 99820
private theorem checked127 : leaf127.checkCount tally 6 593775 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 30 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box844 : List (Fin 31) := [2,3,8,14,22,26,30]
private noncomputable def box845 : List (Fin 31) := [2,10,15,17,19,21,25]
private noncomputable def box846 : List (Fin 31) := [0,6,13,19,22,27,29]
private noncomputable def box847 : List (Fin 31) := [1,7,11,19,22,26,27]
private noncomputable def box848 : List (Fin 31) := [1,4,11,17,19,25,30]
private noncomputable def box849 : List (Fin 31) := [4,9,11,14,17,20,24]
private noncomputable def box850 : List (Fin 31) := [3,4,11,17,19,23,28]
private noncomputable def box851 : List (Fin 31) := [4,8,12,16,17,19,24]
private noncomputable def box852 : List (Fin 31) := [3,5,9,15,19,24,27]
private noncomputable def box853 : List (Fin 31) := [3,4,8,16,20,24,29]
private noncomputable def box854 : List (Fin 31) := [1,4,9,18,23,27,29]
private noncomputable def box855 : List (Fin 31) := [1,9,13,15,21,23,28]
private noncomputable def box856 : List (Fin 31) := [2,4,9,14,20,28,29]
private noncomputable def box857 : List (Fin 31) := [1,7,15,16,21,23,28]
private noncomputable def box858 : List (Fin 31) := [2,4,15,16,22,23,28]
private noncomputable def box859 : List (Fin 31) := [2,6,13,16,18,23,28]
private noncomputable def box860 : List (Fin 31) := [3,6,10,13,17,21,29]
private noncomputable def box861 : List (Fin 31) := [3,7,12,14,18,22,26]
private noncomputable def box862 : List (Fin 31) := [3,8,11,14,17,22,26]
private noncomputable def box863 : List (Fin 31) := [2,6,12,16,18,22,29]
private noncomputable def box864 : List (Fin 31) := [6,7,8,13,18,20,27]
private noncomputable def box865 : List (Fin 31) := [2,6,8,14,21,24,29]
private noncomputable def box866 : List (Fin 31) := [2,6,7,17,19,26,29]
private noncomputable def box867 : List (Fin 31) := [4,9,11,13,15,19,27]
private noncomputable def leaf128 : SignCertificate.Tree 31 := .leaf [(806,box844),(806,box845),(1240,box846),(2449,box847),(434,box848),(2201,box849),(992,box850),(17205,box582),(1829,box851),(3689,box852),(1271,box853),(6386,box854),(2542,box855),(558,box856),(6634,box857),(1705,box858),(6014,box859),(434,box860),(1953,box861),(9300,box862),(992,box863),(1612,box864),(3627,box865),(3937,box866),(3069,box867)] [] 18445
private theorem checked128 : leaf128.checkCount tally 6 593775 mask126 pos126 neg87 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 30 6 pos126 neg87 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 30 6 pos124 neg87 := SignCertificate.splitExcludes box818 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 30 6 pos122 neg87 := SignCertificate.splitExcludes box803 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 30 6 pos120 neg87 := SignCertificate.splitExcludes box789 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 30 6 pos118 neg87 := SignCertificate.splitExcludes box778 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 30 6 pos116 neg87 := SignCertificate.splitExcludes box759 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 30 6 pos114 neg87 := SignCertificate.splitExcludes box737 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 30 6 pos112 neg87 := SignCertificate.splitExcludes box727 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 30 6 pos110 neg87 := SignCertificate.splitExcludes box715 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 30 6 pos108 neg87 := SignCertificate.splitExcludes box707 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 30 6 pos106 neg87 := SignCertificate.splitExcludes box694 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 30 6 pos104 neg87 := SignCertificate.splitExcludes box676 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 30 6 pos102 neg87 := SignCertificate.splitExcludes box658 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 30 6 pos100 neg87 := SignCertificate.splitExcludes box652 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 30 6 pos98 neg87 := SignCertificate.splitExcludes box638 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 30 6 pos96 neg87 := SignCertificate.splitExcludes box627 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 30 6 pos94 neg87 := SignCertificate.splitExcludes box620 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 30 6 pos92 neg87 := SignCertificate.splitExcludes box609 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 30 6 pos90 neg87 := SignCertificate.splitExcludes box602 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 30 6 pos88 neg87 := SignCertificate.splitExcludes box594 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 30 6 pos85 neg87 := SignCertificate.splitExcludes box583 (by decide) ok90 ok89
private noncomputable def box868 : List (Fin 31) := [1,6,9,13,14,19,28]
private noncomputable def pos129 := box868 :: pos87
private noncomputable def neg129 := box868 :: neg80
private noncomputable def mask129 := fullMask 1 box868 ||| mask87
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box868 ||| a) eq87
private noncomputable def box869 : List (Fin 31) := [3,4,12,19,21,25,29]
private noncomputable def box870 : List (Fin 31) := [3,7,11,18,20,23,27]
private noncomputable def box871 : List (Fin 31) := [4,9,11,17,21,24,25]
private noncomputable def box872 : List (Fin 31) := [2,9,12,17,23,24,27]
private noncomputable def box873 : List (Fin 31) := [2,7,12,18,23,25,27]
private noncomputable def box874 : List (Fin 31) := [3,9,12,16,18,23,27]
private noncomputable def box875 : List (Fin 31) := [3,4,15,18,22,24,29]
private noncomputable def leaf130 : SignCertificate.Tree 31 := .leaf [(217,box547),(310,box868),(62,box869),(62,box870),(93,box871),(62,box872),(62,box873),(31,box874),(62,box875)] [] 217
private theorem checked130 : leaf130.checkCount tally 6 593775 mask87 pos87 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 30 6 pos87 neg129 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf130 thresholdOK eq87 checked130
private noncomputable def box876 : List (Fin 31) := [2,4,7,11,18,21,27]
private noncomputable def pos131 := box876 :: pos129
private noncomputable def neg131 := box876 :: neg80
private noncomputable def mask131 := fullMask 1 box876 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box876 ||| a) eq129
private noncomputable def box877 : List (Fin 31) := [2,10,13,15,17,25,29]
private noncomputable def box878 : List (Fin 31) := [1,10,14,19,23,25,28]
private noncomputable def box879 : List (Fin 31) := [1,6,15,22,23,25,29]
private noncomputable def box880 : List (Fin 31) := [8,10,12,16,17,23,25]
private noncomputable def box881 : List (Fin 31) := [1,13,14,17,22,24,29]
private noncomputable def box882 : List (Fin 31) := [1,11,14,16,22,25,29]
private noncomputable def box883 : List (Fin 31) := [3,8,12,15,16,24,29]
private noncomputable def leaf132 : SignCertificate.Tree 31 := .leaf [(31,box877),(434,box547),(806,box876),(62,box878),(62,box879),(186,box880),(217,box881),(93,box882),(31,box883)] [] 434
private theorem checked132 : leaf132.checkCount tally 6 593775 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 30 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box884 : List (Fin 31) := [1,7,10,14,17,21,25]
private noncomputable def pos133 := box884 :: pos131
private noncomputable def neg133 := box884 :: neg80
private noncomputable def mask133 : Nat := unionDigits% 31 1 1 seedMask [0,9,12,17,22,24,27] [1,4,12,13,16,21,27] [1,4,9,14,19,23,25] [1,3,6,11,17,23,29] [0,5,10,12,20,25,30] [1,6,9,13,14,19,28] [2,4,7,11,18,21,27] [1,7,10,14,17,21,25]
private theorem cached133 : fullMask 1 box884 ||| mask131 = mask133 := by decide +kernel
private theorem eq133 : fullUnion 1 pos133 = mask133 := (congrArg (fun a => fullMask 1 box884 ||| a) eq131).trans cached133
private noncomputable def box885 : List (Fin 31) := [3,4,13,19,22,24,29]
private noncomputable def box886 : List (Fin 31) := [4,6,10,12,23,26,28]
private noncomputable def box887 : List (Fin 31) := [4,6,12,13,18,26,28]
private noncomputable def box888 : List (Fin 31) := [3,6,9,13,19,28,29]
private noncomputable def box889 : List (Fin 31) := [3,6,10,13,22,24,29]
private noncomputable def box890 : List (Fin 31) := [2,5,11,19,23,24,29]
private noncomputable def box891 : List (Fin 31) := [3,6,12,15,19,24,28]
private noncomputable def leaf134 : SignCertificate.Tree 31 := .leaf [(217,box547),(403,box884),(124,box885),(62,box886),(31,box887),(31,box888),(31,box889),(31,box890),(31,box891)] [] 217
private theorem checked134 : leaf134.checkCount tally 6 593775 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 30 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box892 : List (Fin 31) := [0,3,13,18,20,24,30]
private noncomputable def pos135 := box892 :: pos133
private noncomputable def neg135 := box892 :: neg80
private noncomputable def mask135 := fullMask 1 box892 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box892 ||| a) eq133
private noncomputable def box893 : List (Fin 31) := [1,3,7,16,19,24,27]
private noncomputable def pos136 := box893 :: pos133
private noncomputable def neg136 := box893 :: neg135
private noncomputable def mask136 := fullMask 1 box893 ||| mask133
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box893 ||| a) eq133
private noncomputable def box894 : List (Fin 31) := [2,9,12,17,19,24,28]
private noncomputable def box895 : List (Fin 31) := [2,9,12,14,19,24,29]
private noncomputable def box896 : List (Fin 31) := [2,9,14,15,21,23,28]
private noncomputable def box897 : List (Fin 31) := [7,9,12,13,17,21,28]
private noncomputable def box898 : List (Fin 31) := [5,6,11,13,18,23,29]
private noncomputable def box899 : List (Fin 31) := [6,10,11,14,21,23,25]
private noncomputable def box900 : List (Fin 31) := [6,8,10,12,18,22,29]
private noncomputable def box901 : List (Fin 31) := [2,10,12,15,21,22,29]
private noncomputable def box902 : List (Fin 31) := [4,10,11,13,17,23,28]
private noncomputable def box903 : List (Fin 31) := [4,8,12,14,17,22,28]
private noncomputable def box904 : List (Fin 31) := [2,8,13,14,22,23,29]
private noncomputable def box905 : List (Fin 31) := [10,11,13,14,17,21,26]
private noncomputable def box906 : List (Fin 31) := [9,10,13,14,18,22,25]
private noncomputable def box907 : List (Fin 31) := [6,9,12,14,17,23,26]
private noncomputable def box908 : List (Fin 31) := [6,8,12,14,18,23,26]
private noncomputable def leaf137 : SignCertificate.Tree 31 := .leaf [(93,box894),(124,box895),(186,box896),(4216,box893),(527,box892),(248,box897),(775,box898),(2294,box547),(403,box899),(899,box900),(341,box901),(279,box902),(620,box903),(682,box904),(31,box905),(279,box906),(155,box907),(341,box908)] [] 2821
private theorem checked137 : leaf137.checkCount tally 6 593775 mask133 pos133 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 30 6 pos133 neg136 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf137 thresholdOK eq133 checked137
private noncomputable def box909 : List (Fin 31) := [4,6,7,10,14,21,22]
private noncomputable def pos138 := box909 :: pos136
private noncomputable def neg138 := box909 :: neg135
private noncomputable def mask138 := fullMask 1 box909 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box909 ||| a) eq136
private noncomputable def box910 : List (Fin 31) := [2,9,12,14,21,25,28]
private noncomputable def box911 : List (Fin 31) := [2,5,12,16,19,28,29]
private noncomputable def box912 : List (Fin 31) := [1,8,16,17,24,26,28]
private noncomputable def box913 : List (Fin 31) := [2,10,12,15,19,25,28]
private noncomputable def box914 : List (Fin 31) := [2,12,15,16,17,26,28]
private noncomputable def box915 : List (Fin 31) := [1,10,14,17,19,27,29]
private noncomputable def box916 : List (Fin 31) := [2,10,15,16,19,25,27]
private noncomputable def box917 : List (Fin 31) := [2,5,11,17,23,27,28]
private noncomputable def box918 : List (Fin 31) := [1,5,12,18,26,27,29]
private noncomputable def box919 : List (Fin 31) := [1,8,12,17,22,26,29]
private noncomputable def box920 : List (Fin 31) := [1,8,12,16,22,27,29]
private noncomputable def box921 : List (Fin 31) := [2,8,9,16,19,27,29]
private noncomputable def leaf139 : SignCertificate.Tree 31 := .leaf [(31,box910),(434,box892),(620,box909),(62,box911),(155,box912),(62,box913),(31,box914),(62,box915),(62,box916),(93,box917),(93,box918),(93,box919),(31,box920),(93,box921)] [] 434
private theorem checked139 : leaf139.checkCount tally 6 593775 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 30 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box922 : List (Fin 31) := [4,6,9,12,14,19,23]
private noncomputable def pos140 := box922 :: pos138
private noncomputable def neg140 := box922 :: neg135
private noncomputable def mask140 := fullMask 1 box922 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box922 ||| a) eq138
private noncomputable def box923 : List (Fin 31) := [2,5,11,17,22,27,28]
private noncomputable def box924 : List (Fin 31) := [1,6,12,17,24,26,29]
private noncomputable def box925 : List (Fin 31) := [1,8,14,17,20,26,29]
private noncomputable def box926 : List (Fin 31) := [1,9,10,17,24,26,29]
private noncomputable def box927 : List (Fin 31) := [1,10,11,16,22,26,29]
private noncomputable def box928 : List (Fin 31) := [1,8,10,16,24,27,29]
private noncomputable def box929 : List (Fin 31) := [1,7,11,18,21,27,29]
private noncomputable def box930 : List (Fin 31) := [2,7,10,16,22,25,28]
private noncomputable def box931 : List (Fin 31) := [2,8,10,16,21,25,28]
private noncomputable def leaf141 : SignCertificate.Tree 31 := .leaf [(217,box892),(310,box922),(124,box923),(31,box924),(31,box925),(93,box547),(31,box926),(31,box927),(62,box928),(31,box929),(62,box930),(31,box931)] [(93,box582)] 217
private theorem checked141 : leaf141.checkCount tally 6 593775 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 30 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box932 : List (Fin 31) := [4,5,7,11,12,22,26]
private noncomputable def pos142 := box932 :: pos140
private noncomputable def neg142 := box932 :: neg135
private noncomputable def mask142 := fullMask 1 box932 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box932 ||| a) eq140
private noncomputable def box933 : List (Fin 31) := [2,8,10,16,19,27,28]
private noncomputable def box934 : List (Fin 31) := [2,8,10,15,21,23,29]
private noncomputable def box935 : List (Fin 31) := [1,10,14,18,21,25,28]
private noncomputable def box936 : List (Fin 31) := [1,9,15,16,20,25,29]
private noncomputable def box937 : List (Fin 31) := [1,6,10,17,25,27,29]
private noncomputable def box938 : List (Fin 31) := [2,8,14,16,19,23,28]
private noncomputable def leaf143 : SignCertificate.Tree 31 := .leaf [(93,box933),(31,box934),(310,box932),(217,box892),(62,box935),(31,box733),(124,box936),(31,box937),(62,box938)] [] 217
private theorem checked143 : leaf143.checkCount tally 6 593775 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 30 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box939 : List (Fin 31) := [1,3,8,10,19,24,29]
private noncomputable def pos144 := box939 :: pos142
private noncomputable def neg144 := box939 :: neg135
private noncomputable def mask144 := fullMask 1 box939 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box939 ||| a) eq142
private noncomputable def box940 : List (Fin 31) := [2,9,12,17,22,23,27]
private noncomputable def box941 : List (Fin 31) := [2,10,13,16,20,23,27]
private noncomputable def box942 : List (Fin 31) := [4,7,12,15,17,22,28]
private noncomputable def box943 : List (Fin 31) := [5,7,11,14,17,23,28]
private noncomputable def box944 : List (Fin 31) := [2,6,13,16,21,24,28]
private noncomputable def box945 : List (Fin 31) := [6,11,13,14,18,22,25]
private noncomputable def box946 : List (Fin 31) := [4,6,11,16,20,23,27]
private noncomputable def box947 : List (Fin 31) := [6,7,12,16,18,22,26]
private noncomputable def box948 : List (Fin 31) := [4,7,12,14,18,24,27]
private noncomputable def box949 : List (Fin 31) := [4,9,12,14,18,22,27]
private noncomputable def leaf145 : SignCertificate.Tree 31 := .leaf [(217,box939),(62,box892),(31,box940),(93,box941),(155,box547),(62,box942),(62,box943),(93,box944),(31,box945),(31,box946),(62,box947),(31,box948),(31,box949)] [] 217
private theorem checked145 : leaf145.checkCount tally 6 593775 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 30 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box950 : List (Fin 31) := [2,4,10,14,17,19,26]
private noncomputable def pos146 := box950 :: pos144
private noncomputable def neg146 := box950 :: neg135
private noncomputable def mask146 := fullMask 1 box950 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box950 ||| a) eq144
private noncomputable def box951 : List (Fin 31) := [1,7,12,16,21,27,29]
private noncomputable def box952 : List (Fin 31) := [1,7,12,17,23,25,29]
private noncomputable def box953 : List (Fin 31) := [1,7,13,16,23,25,29]
private noncomputable def box954 : List (Fin 31) := [3,6,9,16,21,24,28]
private noncomputable def box955 : List (Fin 31) := [5,7,9,12,22,24,28]
private noncomputable def box956 : List (Fin 31) := [6,9,11,12,18,22,28]
private noncomputable def box957 : List (Fin 31) := [6,8,11,12,19,22,28]
private noncomputable def box958 : List (Fin 31) := [6,8,11,15,21,22,25]
private noncomputable def box959 : List (Fin 31) := [1,9,11,19,23,24,29]
private noncomputable def leaf147 : SignCertificate.Tree 31 := .leaf [(62,box951),(31,box952),(248,box953),(186,box892),(558,box950),(248,box547),(124,box954),(124,box955),(93,box956),(93,box957),(62,box958),(93,box959)] [] 434
private theorem checked147 : leaf147.checkCount tally 6 593775 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 30 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box960 : List (Fin 31) := [1,7,8,11,17,23,28]
private noncomputable def pos148 := box960 :: pos146
private noncomputable def neg148 := box960 :: neg135
private noncomputable def mask148 := fullMask 1 box960 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box960 ||| a) eq146
private noncomputable def box961 : List (Fin 31) := [4,9,12,15,18,22,26]
private noncomputable def box962 : List (Fin 31) := [3,6,13,19,21,22,27]
private noncomputable def box963 : List (Fin 31) := [2,5,12,14,20,27,29]
private noncomputable def box964 : List (Fin 31) := [2,6,14,19,21,24,27]
private noncomputable def box965 : List (Fin 31) := [3,6,12,14,22,25,27]
private noncomputable def box966 : List (Fin 31) := [4,10,13,15,19,22,25]
private noncomputable def box967 : List (Fin 31) := [4,9,13,16,19,22,25]
private noncomputable def box968 : List (Fin 31) := [5,10,13,14,16,22,27]
private noncomputable def box969 : List (Fin 31) := [3,9,11,16,19,22,27]
private noncomputable def box970 : List (Fin 31) := [4,6,12,16,18,24,27]
private noncomputable def box971 : List (Fin 31) := [2,6,10,15,19,26,29]
private noncomputable def box972 : List (Fin 31) := [2,5,10,18,22,24,29]
private noncomputable def box973 : List (Fin 31) := [2,6,14,16,21,22,29]
private noncomputable def box974 : List (Fin 31) := [2,5,12,16,21,24,29]
private noncomputable def box975 : List (Fin 31) := [3,5,9,15,20,25,29]
private noncomputable def box976 : List (Fin 31) := [2,5,10,17,19,27,29]
private noncomputable def box977 : List (Fin 31) := [4,6,10,14,20,26,27]
private noncomputable def leaf149 : SignCertificate.Tree 31 := .leaf [(8556,box960),(5146,box892),(496,box961),(248,box962),(682,box963),(2666,box547),(465,box964),(930,box965),(2077,box966),(1674,box967),(682,box968),(1023,box969),(1023,box970),(2108,box971),(186,box972),(2666,box176),(496,box973),(248,box974),(465,box975),(217,box976),(2542,box977)] [] 7812
private theorem checked149 : leaf149.checkCount tally 6 593775 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 30 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box978 : List (Fin 31) := [1,2,6,13,21,27,29]
private noncomputable def pos150 := box978 :: pos148
private noncomputable def neg150 := box978 :: neg135
private noncomputable def mask150 : Nat := unionDigits% 31 1 1 mask133 [1,3,7,16,19,24,27] [4,6,7,10,14,21,22] [4,6,9,12,14,19,23] [4,5,7,11,12,22,26] [1,3,8,10,19,24,29] [2,4,10,14,17,19,26] [1,7,8,11,17,23,28] [1,2,6,13,21,27,29]
private theorem cached150 : fullMask 1 box978 ||| mask148 = mask150 := by decide +kernel
private theorem eq150 : fullUnion 1 pos150 = mask150 := (congrArg (fun a => fullMask 1 box978 ||| a) eq148).trans cached150
private noncomputable def box979 : List (Fin 31) := [7,10,11,16,18,21,25]
private noncomputable def box980 : List (Fin 31) := [3,9,11,16,19,24,26]
private noncomputable def box981 : List (Fin 31) := [4,7,10,12,19,25,28]
private noncomputable def box982 : List (Fin 31) := [6,9,12,16,17,22,25]
private noncomputable def box983 : List (Fin 31) := [5,11,12,15,17,23,25]
private noncomputable def box984 : List (Fin 31) := [4,8,11,14,17,22,28]
private noncomputable def box985 : List (Fin 31) := [5,7,10,14,17,23,28]
private noncomputable def box986 : List (Fin 31) := [5,8,10,15,16,23,28]
private noncomputable def box987 : List (Fin 31) := [5,8,10,15,19,23,26]
private noncomputable def box988 : List (Fin 31) := [4,7,13,16,21,23,25]
private noncomputable def box989 : List (Fin 31) := [4,9,11,17,19,23,25]
private noncomputable def box990 : List (Fin 31) := [4,8,11,16,21,23,25]
private noncomputable def box991 : List (Fin 31) := [4,9,12,16,17,23,26]
private noncomputable def box992 : List (Fin 31) := [7,10,12,16,18,22,24]
private noncomputable def box993 : List (Fin 31) := [3,9,12,14,18,22,28]
private noncomputable def leaf151 : SignCertificate.Tree 31 := .leaf [(434,box978),(31,box979),(217,box892),(124,box980),(124,box981),(62,box982),(31,box983),(93,box984),(93,box985),(31,box986),(62,box987),(217,box547),(31,box988),(124,box989),(31,box990),(31,box991),(93,box992),(93,box993)] [] 434
private theorem checked151 : leaf151.checkCount tally 6 593775 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 30 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box994 : List (Fin 31) := [2,6,9,11,15,21,28]
private noncomputable def pos152 := box994 :: pos150
private noncomputable def neg152 := box994 :: neg135
private noncomputable def mask152 := fullMask 1 box994 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box994 ||| a) eq150
private noncomputable def box995 : List (Fin 31) := [4,8,13,16,18,23,25]
private noncomputable def box996 : List (Fin 31) := [1,5,12,17,23,27,29]
private noncomputable def box997 : List (Fin 31) := [4,5,12,17,19,25,27]
private noncomputable def box998 : List (Fin 31) := [4,8,10,13,19,24,27]
private noncomputable def box999 : List (Fin 31) := [1,10,14,19,22,25,27]
private noncomputable def box1000 : List (Fin 31) := [1,4,13,18,24,27,29]
private noncomputable def box1001 : List (Fin 31) := [5,7,12,17,18,23,25]
private noncomputable def box1002 : List (Fin 31) := [4,7,12,14,20,23,26]
private noncomputable def box1003 : List (Fin 31) := [1,7,10,16,24,26,29]
private noncomputable def box1004 : List (Fin 31) := [1,7,14,17,22,24,29]
private noncomputable def box1005 : List (Fin 31) := [3,7,13,17,18,25,26]
private noncomputable def box1006 : List (Fin 31) := [1,5,14,17,22,26,29]
private noncomputable def box1007 : List (Fin 31) := [4,7,10,15,19,23,27]
private noncomputable def box1008 : List (Fin 31) := [3,8,12,14,19,23,27]
private noncomputable def box1009 : List (Fin 31) := [4,8,11,17,19,23,25]
private noncomputable def leaf153 : SignCertificate.Tree 31 := .leaf [(248,box892),(31,box995),(558,box994),(31,box996),(31,box997),(186,box547),(93,box998),(124,box999),(62,box1000),(62,box1001),(62,box1002),(31,box1003),(62,box1004),(31,box1005),(124,box1006),(62,box1007),(31,box1008),(93,box1009)] [] 434
private theorem checked153 : leaf153.checkCount tally 6 593775 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 30 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1010 : List (Fin 31) := [1,4,10,16,19,22,28]
private noncomputable def pos154 := box1010 :: pos152
private noncomputable def neg154 := box1010 :: neg135
private noncomputable def mask154 := fullMask 1 box1010 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1010 ||| a) eq152
private noncomputable def box1011 : List (Fin 31) := [6,7,11,13,18,25,26]
private noncomputable def box1012 : List (Fin 31) := [8,10,12,13,17,23,25]
private noncomputable def box1013 : List (Fin 31) := [3,7,11,14,21,23,27]
private noncomputable def box1014 : List (Fin 31) := [3,10,13,14,17,23,27]
private noncomputable def box1015 : List (Fin 31) := [5,7,12,14,17,22,27]
private noncomputable def box1016 : List (Fin 31) := [3,9,12,14,17,24,27]
private noncomputable def box1017 : List (Fin 31) := [6,8,12,15,18,21,25]
private noncomputable def box1018 : List (Fin 31) := [7,9,13,15,17,23,24]
private noncomputable def box1019 : List (Fin 31) := [2,8,9,13,22,25,29]
private noncomputable def box1020 : List (Fin 31) := [2,9,11,13,18,25,29]
private noncomputable def box1021 : List (Fin 31) := [2,7,12,13,19,25,29]
private noncomputable def box1022 : List (Fin 31) := [5,7,9,13,20,24,27]
private noncomputable def box1023 : List (Fin 31) := [2,6,9,16,20,25,29]
private noncomputable def box1024 : List (Fin 31) := [2,6,12,16,18,24,29]
private noncomputable def leaf155 : SignCertificate.Tree 31 := .leaf [(682,box892),(3069,box1010),(2356,box547),(682,box1011),(155,box1012),(1457,box1013),(93,box1014),(403,box1015),(806,box1016),(372,box1017),(93,box1018),(806,box1019),(124,box1020),(496,box169),(124,box1021),(279,box1022),(279,box1023),(1178,box1024)] [] 3038
private theorem checked155 : leaf155.checkCount tally 6 593775 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 30 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1025 : List (Fin 31) := [1,3,12,16,19,24,28]
private noncomputable def pos156 := box1025 :: pos154
private noncomputable def neg156 := box1025 :: neg135
private noncomputable def mask156 := fullMask 1 box1025 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1025 ||| a) eq154
private noncomputable def box1026 : List (Fin 31) := [4,7,9,14,21,23,27]
private noncomputable def box1027 : List (Fin 31) := [4,9,10,16,17,22,27]
private noncomputable def box1028 : List (Fin 31) := [5,7,10,14,18,22,27]
private noncomputable def box1029 : List (Fin 31) := [5,7,11,14,17,22,27]
private noncomputable def box1030 : List (Fin 31) := [4,9,11,13,18,22,27]
private noncomputable def box1031 : List (Fin 31) := [2,7,13,17,21,23,27]
private noncomputable def box1032 : List (Fin 31) := [2,7,11,17,18,23,29]
private noncomputable def box1033 : List (Fin 31) := [2,7,11,13,21,24,29]
private noncomputable def box1034 : List (Fin 31) := [2,6,9,14,22,25,29]
private noncomputable def box1035 : List (Fin 31) := [4,6,10,13,18,23,29]
private noncomputable def box1036 : List (Fin 31) := [4,10,13,14,20,21,25]
private noncomputable def box1037 : List (Fin 31) := [4,9,11,17,18,22,25]
private noncomputable def box1038 : List (Fin 31) := [2,10,11,16,21,23,27]
private noncomputable def box1039 : List (Fin 31) := [6,9,10,14,18,23,25]
private noncomputable def leaf157 : SignCertificate.Tree 31 := .leaf [(31,box1026),(31,box1027),(217,box1025),(217,box547),(31,box1028),(31,box1029),(31,box1030),(31,box1031),(31,box1032),(62,box1033),(62,box1034),(62,box1035),(31,box1036),(31,box1037),(31,box1038),(31,box1039)] [] 217
private theorem checked157 : leaf157.checkCount tally 6 593775 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 30 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1040 : List (Fin 31) := [2,4,11,14,16,23,27]
private noncomputable def pos158 := box1040 :: pos156
private noncomputable def neg158 := box1040 :: neg135
private noncomputable def mask158 := fullMask 1 box1040 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1040 ||| a) eq156
private noncomputable def box1041 : List (Fin 31) := [5,8,10,15,19,22,25]
private noncomputable def box1042 : List (Fin 31) := [1,7,10,17,22,26,29]
private noncomputable def box1043 : List (Fin 31) := [5,7,9,12,18,24,28]
private noncomputable def box1044 : List (Fin 31) := [6,8,9,12,19,22,28]
private noncomputable def box1045 : List (Fin 31) := [6,9,10,16,18,21,25]
private noncomputable def box1046 : List (Fin 31) := [3,9,10,13,19,21,29]
private noncomputable def box1047 : List (Fin 31) := [3,6,10,13,21,24,28]
private noncomputable def box1048 : List (Fin 31) := [1,6,12,17,21,26,29]
private noncomputable def box1049 : List (Fin 31) := [1,6,15,19,22,25,28]
private noncomputable def box1050 : List (Fin 31) := [1,7,12,17,21,25,29]
private noncomputable def box1051 : List (Fin 31) := [3,7,9,15,19,24,28]
private noncomputable def leaf159 : SignCertificate.Tree 31 := .leaf [(124,box892),(217,box1040),(93,box547),(62,box1041),(62,box1042),(62,box1043),(62,box1044),(31,box1045),(31,box1046),(31,box1047),(62,box1048),(31,box1049),(62,box1050),(31,box1051)] [] 217
private theorem checked159 : leaf159.checkCount tally 6 593775 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 30 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1052 : List (Fin 31) := [2,6,7,11,19,24,27]
private noncomputable def pos160 := box1052 :: pos158
private noncomputable def neg160 := box1052 :: neg135
private noncomputable def mask160 := fullMask 1 box1052 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1052 ||| a) eq158
private noncomputable def box1053 : List (Fin 31) := [1,5,9,20,23,26,29]
private noncomputable def box1054 : List (Fin 31) := [3,8,12,14,17,22,28]
private noncomputable def box1055 : List (Fin 31) := [4,10,12,15,16,22,26]
private noncomputable def box1056 : List (Fin 31) := [4,9,13,15,16,22,26]
private noncomputable def box1057 : List (Fin 31) := [1,9,13,17,20,23,29]
private noncomputable def box1058 : List (Fin 31) := [3,4,10,14,23,25,29]
private noncomputable def box1059 : List (Fin 31) := [3,4,10,18,22,25,28]
private noncomputable def box1060 : List (Fin 31) := [4,9,10,14,16,22,28]
private noncomputable def box1061 : List (Fin 31) := [1,10,15,18,20,23,28]
private noncomputable def box1062 : List (Fin 31) := [1,5,14,18,21,25,29]
private noncomputable def box1063 : List (Fin 31) := [3,9,10,16,18,21,28]
private noncomputable def box1064 : List (Fin 31) := [1,5,10,16,23,28,29]
private noncomputable def box1065 : List (Fin 31) := [4,8,11,12,17,23,28]
private noncomputable def box1066 : List (Fin 31) := [4,8,12,16,17,23,25]
private noncomputable def leaf161 : SignCertificate.Tree 31 := .leaf [(310,box892),(651,box1052),(31,box1053),(341,box547),(217,box1054),(248,box1055),(31,box1056),(310,box1057),(31,box1058),(31,box1059),(186,box1060),(31,box1061),(217,box1062),(62,box1063),(62,box1064),(62,box1065),(62,box1066)] [] 651
private theorem checked161 : leaf161.checkCount tally 6 593775 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 30 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1067 : List (Fin 31) := [1,2,9,13,23,28,29]
private noncomputable def pos162 := box1067 :: pos160
private noncomputable def neg162 := box1067 :: neg135
private noncomputable def mask162 := fullMask 1 box1067 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1067 ||| a) eq160
private noncomputable def box1068 : List (Fin 31) := [3,6,11,16,18,25,27]
private noncomputable def box1069 : List (Fin 31) := [6,7,11,16,17,22,25]
private noncomputable def box1070 : List (Fin 31) := [3,7,12,15,18,22,27]
private noncomputable def box1071 : List (Fin 31) := [4,6,10,15,20,24,26]
private noncomputable def box1072 : List (Fin 31) := [5,6,10,16,20,22,26]
private noncomputable def box1073 : List (Fin 31) := [4,7,12,17,19,21,25]
private noncomputable def box1074 : List (Fin 31) := [4,7,10,15,19,21,27]
private noncomputable def box1075 : List (Fin 31) := [6,8,11,16,17,22,24]
private noncomputable def box1076 : List (Fin 31) := [4,9,11,12,19,22,27]
private noncomputable def box1077 : List (Fin 31) := [5,6,12,15,17,22,27]
private noncomputable def box1078 : List (Fin 31) := [5,8,10,14,17,22,26]
private noncomputable def box1079 : List (Fin 31) := [5,7,10,14,17,22,27]
private noncomputable def box1080 : List (Fin 31) := [5,11,12,14,16,21,25]
private noncomputable def box1081 : List (Fin 31) := [4,10,12,16,18,21,24]
private noncomputable def box1082 : List (Fin 31) := [5,8,12,14,18,22,24]
private noncomputable def leaf163 : SignCertificate.Tree 31 := .leaf [(186,box892),(248,box547),(62,box498),(434,box1067),(155,box1068),(93,box1069),(31,box1070),(31,box1071),(31,box1072),(155,box1073),(93,box1074),(31,box1075),(62,box1076),(31,box1077),(62,box1078),(62,box1079),(31,box1080),(93,box1081),(31,box1082)] [] 434
private theorem checked163 : leaf163.checkCount tally 6 593775 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 30 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1083 : List (Fin 31) := [3,7,12,16,17,19,22]
private noncomputable def pos164 := box1083 :: pos162
private noncomputable def neg164 := box1083 :: neg135
private noncomputable def mask164 := fullMask 1 box1083 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1083 ||| a) eq162
private noncomputable def box1084 : List (Fin 31) := [3,5,9,15,21,24,28]
private noncomputable def box1085 : List (Fin 31) := [1,9,13,14,24,25,28]
private noncomputable def box1086 : List (Fin 31) := [2,9,11,13,22,25,27]
private noncomputable def box1087 : List (Fin 31) := [4,8,9,13,17,24,27]
private noncomputable def box1088 : List (Fin 31) := [4,9,11,13,16,21,27]
private noncomputable def box1089 : List (Fin 31) := [4,7,10,13,17,23,27]
private noncomputable def box1090 : List (Fin 31) := [2,9,11,12,19,24,29]
private noncomputable def box1091 : List (Fin 31) := [1,10,12,15,19,24,29]
private noncomputable def box1092 : List (Fin 31) := [1,5,12,17,22,25,29]
private noncomputable def box1093 : List (Fin 31) := [1,5,12,19,22,24,29]
private noncomputable def box1094 : List (Fin 31) := [2,5,10,17,21,25,28]
private noncomputable def box1095 : List (Fin 31) := [2,5,11,14,20,25,29]
private noncomputable def box1096 : List (Fin 31) := [1,6,11,14,21,28,29]
private noncomputable def box1097 : List (Fin 31) := [2,6,11,17,21,23,28]
private noncomputable def box1098 : List (Fin 31) := [2,6,11,14,21,25,28]
private noncomputable def box1099 : List (Fin 31) := [1,6,9,18,23,25,29]
private noncomputable def box1100 : List (Fin 31) := [1,6,9,16,23,26,29]
private noncomputable def box1101 : List (Fin 31) := [1,4,10,18,23,27,29]
private noncomputable def box1102 : List (Fin 31) := [2,6,10,13,22,24,29]
private noncomputable def box1103 : List (Fin 31) := [6,9,10,14,17,23,24]
private noncomputable def box1104 : List (Fin 31) := [4,9,10,15,20,22,24]
private noncomputable def box1105 : List (Fin 31) := [4,8,11,14,19,23,24]
private noncomputable def box1106 : List (Fin 31) := [4,9,11,13,21,23,24]
private noncomputable def box1107 : List (Fin 31) := [4,9,10,14,21,23,24]
private noncomputable def leaf165 : SignCertificate.Tree 31 := .leaf [(930,box1084),(23963,box547),(4464,box892),(5208,box1085),(2852,box1086),(6448,box1087),(930,box1088),(5394,box1089),(1550,box1090),(3503,box1091),(62,box1092),(279,box1093),(23033,box1083),(1705,box1094),(1488,box1095),(1922,box1096),(1736,box1097),(16926,box1098),(186,box1099),(4464,box1100),(12803,box1101),(2170,box1102),(1023,box1103),(31,box1104),(62,box1105),(961,box1106),(1798,box1107)] [] 28427
private theorem checked165 : leaf165.checkCount tally 6 593775 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 30 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1108 : List (Fin 31) := [2,9,14,16,19,22,25]
private noncomputable def box1109 : List (Fin 31) := [1,7,12,14,21,27,28]
private noncomputable def box1110 : List (Fin 31) := [2,7,11,13,16,25,29]
private noncomputable def box1111 : List (Fin 31) := [2,7,12,15,18,23,28]
private noncomputable def box1112 : List (Fin 31) := [4,9,11,14,17,19,27]
private noncomputable def box1113 : List (Fin 31) := [3,7,11,14,18,24,26]
private noncomputable def box1114 : List (Fin 31) := [3,9,10,13,17,23,27]
private noncomputable def box1115 : List (Fin 31) := [3,8,11,15,17,21,27]
private noncomputable def box1116 : List (Fin 31) := [1,6,12,15,21,24,29]
private noncomputable def box1117 : List (Fin 31) := [2,6,11,17,21,23,27]
private noncomputable def box1118 : List (Fin 31) := [1,6,10,17,21,24,29]
private noncomputable def box1119 : List (Fin 31) := [1,4,11,16,22,27,29]
private noncomputable def box1120 : List (Fin 31) := [4,6,11,14,16,22,28]
private noncomputable def box1121 : List (Fin 31) := [3,6,10,16,19,22,27]
private noncomputable def box1122 : List (Fin 31) := [3,5,12,14,17,22,29]
private noncomputable def box1123 : List (Fin 31) := [2,4,9,14,21,26,29]
private noncomputable def box1124 : List (Fin 31) := [4,8,10,12,16,23,27]
private noncomputable def box1125 : List (Fin 31) := [1,5,12,18,22,25,28]
private noncomputable def box1126 : List (Fin 31) := [1,9,12,14,21,25,28]
private noncomputable def box1127 : List (Fin 31) := [2,8,11,13,19,24,28]
private noncomputable def box1128 : List (Fin 31) := [4,7,11,13,19,23,25]
private noncomputable def box1129 : List (Fin 31) := [3,6,9,14,19,25,27]
private noncomputable def box1130 : List (Fin 31) := [3,7,12,13,17,22,28]
private noncomputable def box1131 : List (Fin 31) := [3,8,10,13,16,23,28]
private noncomputable def box1132 : List (Fin 31) := [1,7,11,16,22,25,28]
private noncomputable def box1133 : List (Fin 31) := [3,7,9,13,18,23,28]
private noncomputable def leaf166 : SignCertificate.Tree 31 := .leaf [(19561,box1108),(24304,box892),(57288,box547),(4650,box1109),(10509,box1110),(18321,box1111),(15438,box1112),(6293,box1113),(3038,box1114),(2108,box1115),(3875,box1116),(9083,box1117),(41013,box1118),(4309,box1119),(5208,box1120),(16709,box1121),(3875,box1122),(18011,box1123),(20553,box1124),(20429,box1125),(2852,box1126),(6107,box1127),(18073,box1128),(5704,box1129),(7037,box1130),(279,box1131),(4464,box1132),(12245,box1133)] [] 81592
private theorem checked166 : leaf166.checkCount tally 6 593775 mask164 pos164 neg135 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 30 6 pos164 neg135 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf166 thresholdOK eq164 checked166
private theorem ok164 : SignCertificate.Excludes 30 6 pos162 neg135 := SignCertificate.splitExcludes box1083 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 30 6 pos160 neg135 := SignCertificate.splitExcludes box1067 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 30 6 pos158 neg135 := SignCertificate.splitExcludes box1052 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 30 6 pos156 neg135 := SignCertificate.splitExcludes box1040 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 30 6 pos154 neg135 := SignCertificate.splitExcludes box1025 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 30 6 pos152 neg135 := SignCertificate.splitExcludes box1010 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 30 6 pos150 neg135 := SignCertificate.splitExcludes box994 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 30 6 pos148 neg135 := SignCertificate.splitExcludes box978 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 30 6 pos146 neg135 := SignCertificate.splitExcludes box960 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 30 6 pos144 neg135 := SignCertificate.splitExcludes box950 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 30 6 pos142 neg135 := SignCertificate.splitExcludes box939 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 30 6 pos140 neg135 := SignCertificate.splitExcludes box932 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 30 6 pos138 neg135 := SignCertificate.splitExcludes box922 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 30 6 pos136 neg135 := SignCertificate.splitExcludes box909 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 30 6 pos133 neg135 := SignCertificate.splitExcludes box893 (by decide) ok138 ok137
private noncomputable def box1134 : List (Fin 31) := [3,6,9,12,14,19,24]
private noncomputable def pos167 := box1134 :: pos135
private noncomputable def neg167 := box1134 :: neg80
private noncomputable def mask167 := fullMask 1 box1134 ||| mask135
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1134 ||| a) eq135
private noncomputable def box1135 : List (Fin 31) := [1,7,16,20,23,25,28]
private noncomputable def box1136 : List (Fin 31) := [2,4,11,16,23,27,29]
private noncomputable def box1137 : List (Fin 31) := [2,10,14,17,19,22,28]
private noncomputable def box1138 : List (Fin 31) := [1,10,13,18,21,27,28]
private noncomputable def box1139 : List (Fin 31) := [1,11,16,18,21,23,29]
private noncomputable def box1140 : List (Fin 31) := [2,6,11,16,22,25,28]
private noncomputable def box1141 : List (Fin 31) := [1,7,15,18,21,25,29]
private noncomputable def leaf168 : SignCertificate.Tree 31 := .leaf [(31,box1135),(217,box547),(310,box1134),(124,box1136),(31,box1137),(93,box1138),(62,box1139),(62,box1140),(31,box1141)] [] 217
private theorem checked168 : leaf168.checkCount tally 6 593775 mask135 pos135 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 30 6 pos135 neg167 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf168 thresholdOK eq135 checked168
private noncomputable def box1142 : List (Fin 31) := [1,9,12,14,18,19,24]
private noncomputable def pos169 := box1142 :: pos167
private noncomputable def neg169 := box1142 :: neg80
private noncomputable def mask169 := fullMask 1 box1142 ||| mask167
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1142 ||| a) eq167
private noncomputable def box1143 : List (Fin 31) := [2,6,7,17,23,28,29]
private noncomputable def box1144 : List (Fin 31) := [3,7,11,15,20,22,28]
private noncomputable def box1145 : List (Fin 31) := [3,4,10,16,22,25,29]
private noncomputable def box1146 : List (Fin 31) := [2,4,10,16,23,27,29]
private noncomputable def box1147 : List (Fin 31) := [4,7,10,13,17,25,28]
private noncomputable def box1148 : List (Fin 31) := [3,6,10,17,20,25,27]
private noncomputable def box1149 : List (Fin 31) := [3,6,11,13,21,23,29]
private noncomputable def box1150 : List (Fin 31) := [4,7,11,13,21,23,27]
private noncomputable def box1151 : List (Fin 31) := [2,6,13,17,22,25,27]
private noncomputable def box1152 : List (Fin 31) := [2,6,11,15,22,25,28]
private noncomputable def leaf170 : SignCertificate.Tree 31 := .leaf [(31,box1143),(217,box547),(217,box1142),(93,box1144),(31,box1145),(93,box1146),(62,box1147),(31,box1148),(62,box1149),(31,box1150),(62,box1151),(31,box1152)] [] 217
private theorem checked170 : leaf170.checkCount tally 6 593775 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 30 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1153 : List (Fin 31) := [2,4,10,13,16,22,27]
private noncomputable def pos171 := box1153 :: pos169
private noncomputable def neg171 := box1153 :: neg80
private noncomputable def mask171 := fullMask 1 box1153 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1153 ||| a) eq169
private noncomputable def box1154 : List (Fin 31) := [1,6,14,20,23,24,29]
private noncomputable def box1155 : List (Fin 31) := [1,8,11,19,21,25,29]
private noncomputable def box1156 : List (Fin 31) := [6,9,12,18,19,22,24]
private noncomputable def box1157 : List (Fin 31) := [6,9,11,18,19,21,25]
private noncomputable def box1158 : List (Fin 31) := [3,7,9,16,19,24,28]
private noncomputable def box1159 : List (Fin 31) := [1,7,15,18,21,24,29]
private noncomputable def leaf172 : SignCertificate.Tree 31 := .leaf [(31,box1154),(217,box547),(403,box1153),(93,box1155),(62,box952),(31,box1156),(62,box1157),(31,box1158),(31,box1159)] [] 217
private theorem checked172 : leaf172.checkCount tally 6 593775 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 30 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1160 : List (Fin 31) := [1,3,7,18,21,23,27]
private noncomputable def pos173 := box1160 :: pos171
private noncomputable def neg173 := box1160 :: neg80
private noncomputable def mask173 := fullMask 1 box1160 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1160 ||| a) eq171
private noncomputable def box1161 : List (Fin 31) := [4,6,10,14,16,25,29]
private noncomputable def box1162 : List (Fin 31) := [7,10,12,13,19,23,25]
private noncomputable def box1163 : List (Fin 31) := [6,10,13,14,17,19,28]
private noncomputable def box1164 : List (Fin 31) := [2,8,11,14,19,26,28]
private noncomputable def box1165 : List (Fin 31) := [8,10,11,16,17,22,25]
private noncomputable def box1166 : List (Fin 31) := [5,10,11,16,18,22,25]
private noncomputable def box1167 : List (Fin 31) := [2,6,12,14,23,25,28]
private noncomputable def box1168 : List (Fin 31) := [2,9,12,16,19,23,28]
private noncomputable def box1169 : List (Fin 31) := [2,8,13,14,17,25,29]
private noncomputable def box1170 : List (Fin 31) := [2,9,11,14,18,24,29]
private noncomputable def box1171 : List (Fin 31) := [4,9,12,13,17,22,28]
private noncomputable def box1172 : List (Fin 31) := [4,9,10,12,17,25,28]
private noncomputable def box1173 : List (Fin 31) := [9,11,12,14,17,22,25]
private noncomputable def box1174 : List (Fin 31) := [4,8,11,17,19,24,25]
private noncomputable def leaf174 : SignCertificate.Tree 31 := .leaf [(3255,box1160),(3255,box547),(1023,box1161),(186,box1162),(62,box1163),(31,box1164),(124,box1165),(434,box1166),(527,box1167),(465,box1168),(248,box1169),(1209,box181),(775,box1170),(2108,box1171),(31,box1172),(589,box1173),(93,box1174)] [] 3255
private theorem checked174 : leaf174.checkCount tally 6 593775 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 30 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1175 : List (Fin 31) := [2,3,6,11,17,25,28]
private noncomputable def pos175 := box1175 :: pos173
private noncomputable def neg175 := box1175 :: neg80
private noncomputable def mask175 := fullMask 1 box1175 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1175 ||| a) eq173
private noncomputable def box1176 : List (Fin 31) := [5,8,10,14,18,22,27]
private noncomputable def box1177 : List (Fin 31) := [4,9,16,17,19,22,24]
private noncomputable def box1178 : List (Fin 31) := [1,11,13,17,22,23,29]
private noncomputable def box1179 : List (Fin 31) := [4,7,12,15,19,21,27]
private noncomputable def box1180 : List (Fin 31) := [5,7,13,14,18,21,27]
private noncomputable def box1181 : List (Fin 31) := [1,10,14,18,20,23,29]
private noncomputable def box1182 : List (Fin 31) := [1,8,13,17,21,24,29]
private noncomputable def box1183 : List (Fin 31) := [4,10,12,14,16,23,27]
private noncomputable def box1184 : List (Fin 31) := [4,10,13,16,21,22,24]
private noncomputable def box1185 : List (Fin 31) := [1,9,13,16,22,24,29]
private noncomputable def box1186 : List (Fin 31) := [6,9,12,17,18,22,24]
private noncomputable def box1187 : List (Fin 31) := [7,9,12,16,19,21,24]
private noncomputable def box1188 : List (Fin 31) := [5,7,10,13,19,23,27]
private noncomputable def box1189 : List (Fin 31) := [4,8,12,14,19,21,27]
private noncomputable def box1190 : List (Fin 31) := [4,9,12,17,21,23,24]
private noncomputable def box1191 : List (Fin 31) := [1,7,12,19,22,24,29]
private noncomputable def leaf176 : SignCertificate.Tree 31 := .leaf [(7595,box1175),(279,box1176),(7595,box547),(1829,box1177),(1054,box1178),(341,box1179),(775,box1180),(2201,box1181),(992,box1182),(2325,box1183),(930,box1184),(1984,box1185),(155,box1186),(186,box1187),(1860,box1188),(2015,box1189),(155,box1190),(1364,box1191)] [] 7595
private theorem checked176 : leaf176.checkCount tally 6 593775 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 30 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1192 : List (Fin 31) := [3,7,10,13,17,19,23]
private noncomputable def pos177 := box1192 :: pos175
private noncomputable def neg177 := box1192 :: neg80
private noncomputable def mask177 := fullMask 1 box1192 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1192 ||| a) eq175
private noncomputable def box1193 : List (Fin 31) := [1,6,12,18,23,27,28]
private noncomputable def box1194 : List (Fin 31) := [1,4,15,18,22,27,29]
private noncomputable def box1195 : List (Fin 31) := [2,4,11,16,21,27,29]
private noncomputable def box1196 : List (Fin 31) := [2,4,12,16,23,25,29]
private noncomputable def box1197 : List (Fin 31) := [1,9,14,16,22,25,28]
private noncomputable def box1198 : List (Fin 31) := [1,12,14,16,22,24,28]
private noncomputable def box1199 : List (Fin 31) := [1,9,12,15,21,25,29]
private noncomputable def box1200 : List (Fin 31) := [1,8,12,16,22,27,28]
private noncomputable def box1201 : List (Fin 31) := [1,10,12,21,22,24,28]
private noncomputable def box1202 : List (Fin 31) := [2,6,11,16,22,24,28]
private noncomputable def leaf178 : SignCertificate.Tree 31 := .leaf [(310,box1193),(930,box1192),(62,box1194),(651,box547),(248,box1195),(248,box1034),(62,box1196),(62,box1197),(62,box1198),(31,box1199),(31,box1200),(93,box1201),(93,box1202)] [] 651
private theorem checked178 : leaf178.checkCount tally 6 593775 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 30 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1203 : List (Fin 31) := [2,6,9,12,18,23,25]
private noncomputable def pos179 := box1203 :: pos177
private noncomputable def neg179 := box1203 :: neg80
private noncomputable def mask179 : Nat := unionDigits% 31 1 1 mask133 [0,3,13,18,20,24,30] [3,6,9,12,14,19,24] [1,9,12,14,18,19,24] [2,4,10,13,16,22,27] [1,3,7,18,21,23,27] [2,3,6,11,17,25,28] [3,7,10,13,17,19,23] [2,6,9,12,18,23,25]
private theorem cached179 : fullMask 1 box1203 ||| mask177 = mask179 := by decide +kernel
private theorem eq179 : fullUnion 1 pos179 = mask179 := (congrArg (fun a => fullMask 1 box1203 ||| a) eq177).trans cached179
private noncomputable def box1204 : List (Fin 31) := [3,10,12,14,17,22,28]
private noncomputable def box1205 : List (Fin 31) := [1,4,17,19,21,26,29]
private noncomputable def box1206 : List (Fin 31) := [3,4,11,16,21,24,29]
private noncomputable def box1207 : List (Fin 31) := [1,7,14,16,21,26,28]
private noncomputable def box1208 : List (Fin 31) := [3,8,11,15,18,22,28]
private noncomputable def box1209 : List (Fin 31) := [4,7,11,14,16,21,29]
private noncomputable def box1210 : List (Fin 31) := [4,7,11,13,16,22,29]
private noncomputable def box1211 : List (Fin 31) := [1,11,14,16,21,24,28]
private noncomputable def box1212 : List (Fin 31) := [1,10,14,17,20,24,28]
private noncomputable def leaf180 : SignCertificate.Tree 31 := .leaf [(217,box547),(310,box1203),(62,box1204),(93,box1205),(31,box1206),(31,box1207),(31,box1208),(31,box1209),(62,box1210),(31,box1211),(62,box1212)] [] 217
private theorem checked180 : leaf180.checkCount tally 6 593775 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 30 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1213 : List (Fin 31) := [1,2,4,13,24,27,29]
private noncomputable def pos181 := box1213 :: pos179
private noncomputable def neg181 := box1213 :: neg80
private noncomputable def mask181 := fullMask 1 box1213 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1213 ||| a) eq179
private noncomputable def box1214 : List (Fin 31) := [6,9,10,16,18,22,25]
private noncomputable def box1215 : List (Fin 31) := [3,9,12,17,20,23,25]
private noncomputable def box1216 : List (Fin 31) := [3,9,11,14,19,21,28]
private noncomputable def box1217 : List (Fin 31) := [3,13,14,18,19,21,25]
private noncomputable def box1218 : List (Fin 31) := [6,7,10,12,17,23,28]
private noncomputable def box1219 : List (Fin 31) := [9,11,12,16,18,22,23]
private noncomputable def box1220 : List (Fin 31) := [6,9,15,17,19,21,23]
private noncomputable def box1221 : List (Fin 31) := [7,11,12,16,20,21,23]
private noncomputable def box1222 : List (Fin 31) := [6,7,12,15,19,22,25]
private noncomputable def box1223 : List (Fin 31) := [7,10,11,14,17,22,25]
private noncomputable def box1224 : List (Fin 31) := [3,8,10,14,18,23,28]
private noncomputable def box1225 : List (Fin 31) := [3,9,11,15,18,21,28]
private noncomputable def box1226 : List (Fin 31) := [3,6,13,16,18,22,28]
private noncomputable def leaf182 : SignCertificate.Tree 31 := .leaf [(1953,box1213),(155,box1214),(1953,box547),(124,box1215),(341,box1216),(248,box1217),(372,box1218),(310,box1219),(372,box1220),(155,box1221),(992,box1222),(434,box1223),(620,box1224),(558,box1225),(62,box1226)] [] 1953
private theorem checked182 : leaf182.checkCount tally 6 593775 mask179 pos179 neg181 := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 30 6 pos179 neg181 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf182 thresholdOK eq179 checked182
private noncomputable def box1227 : List (Fin 31) := [3,6,9,13,17,22,25]
private noncomputable def pos183 := box1227 :: pos181
private noncomputable def neg183 := box1227 :: neg80
private noncomputable def mask183 := fullMask 1 box1227 ||| mask181
private theorem eq183 : fullUnion 1 pos183 = mask183 := congrArg (fun a => fullMask 1 box1227 ||| a) eq181
private noncomputable def box1228 : List (Fin 31) := [1,11,12,18,20,24,28]
private noncomputable def box1229 : List (Fin 31) := [2,7,12,17,21,23,27]
private noncomputable def box1230 : List (Fin 31) := [2,4,11,16,19,27,29]
private noncomputable def box1231 : List (Fin 31) := [1,11,12,14,21,24,29]
private noncomputable def box1232 : List (Fin 31) := [1,4,10,19,22,28,29]
private noncomputable def box1233 : List (Fin 31) := [1,8,11,16,21,24,29]
private noncomputable def box1234 : List (Fin 31) := [2,7,12,16,18,24,28]
private noncomputable def box1235 : List (Fin 31) := [1,10,13,18,21,23,28]
private noncomputable def leaf184 : SignCertificate.Tree 31 := .leaf [(217,box547),(310,box1227),(31,box1228),(31,box1229),(93,box1230),(62,box1231),(31,box1232),(31,box1233),(93,box1234),(62,box1235)] [] 217
private theorem checked184 : leaf184.checkCount tally 6 593775 mask181 pos181 neg183 := by decide +kernel
private theorem ok184 : SignCertificate.Excludes 30 6 pos181 neg183 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf184 thresholdOK eq181 checked184
private noncomputable def box1236 : List (Fin 31) := [2,4,13,16,19,22,25]
private noncomputable def pos185 := box1236 :: pos183
private noncomputable def neg185 := box1236 :: neg80
private noncomputable def mask185 := fullMask 1 box1236 ||| mask183
private theorem eq185 : fullUnion 1 pos185 = mask185 := congrArg (fun a => fullMask 1 box1236 ||| a) eq183
private noncomputable def box1237 : List (Fin 31) := [6,7,10,14,18,21,27]
private noncomputable def box1238 : List (Fin 31) := [4,7,12,14,17,22,27]
private noncomputable def box1239 : List (Fin 31) := [3,6,11,12,18,24,29]
private noncomputable def box1240 : List (Fin 31) := [3,6,11,14,20,24,27]
private noncomputable def box1241 : List (Fin 31) := [1,7,10,14,21,26,29]
private noncomputable def box1242 : List (Fin 31) := [1,7,13,14,23,26,28]
private noncomputable def box1243 : List (Fin 31) := [1,7,14,16,22,24,28]
private noncomputable def box1244 : List (Fin 31) := [3,7,10,17,18,24,27]
private noncomputable def box1245 : List (Fin 31) := [5,9,10,12,17,23,27]
private noncomputable def box1246 : List (Fin 31) := [1,7,12,17,21,25,28]
private noncomputable def box1247 : List (Fin 31) := [5,7,9,12,17,24,28]
private noncomputable def box1248 : List (Fin 31) := [1,9,11,17,20,23,29]
private noncomputable def box1249 : List (Fin 31) := [4,7,9,14,18,24,27]
private noncomputable def box1250 : List (Fin 31) := [1,7,11,17,20,27,28]
private noncomputable def box1251 : List (Fin 31) := [2,9,11,15,18,23,28]
private noncomputable def box1252 : List (Fin 31) := [1,8,13,17,20,24,28]
private noncomputable def box1253 : List (Fin 31) := [3,7,12,15,18,23,27]
private noncomputable def box1254 : List (Fin 31) := [1,6,13,18,21,23,29]
private noncomputable def box1255 : List (Fin 31) := [1,7,12,19,21,24,28]
private noncomputable def leaf186 : SignCertificate.Tree 31 := .leaf [(9982,box1236),(10416,box547),(3813,box1224),(93,box1237),(93,box1238),(5022,box1239),(1116,box1240),(3379,box1241),(62,box1242),(1519,box1243),(341,box1244),(2790,box1245),(434,box1246),(1147,box1247),(1767,box1248),(341,box1249),(2077,box1250),(434,box1251),(124,box1252),(124,box1253),(248,box1254),(806,box1255)] [] 10416
private theorem checked186 : leaf186.checkCount tally 6 593775 mask183 pos183 neg185 := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 30 6 pos183 neg185 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf186 thresholdOK eq183 checked186
private noncomputable def box1256 : List (Fin 31) := [4,7,11,14,16,19,24]
private noncomputable def pos187 := box1256 :: pos185
private noncomputable def neg187 := box1256 :: neg80
private noncomputable def mask187 := fullMask 1 box1256 ||| mask185
private theorem eq187 : fullUnion 1 pos187 = mask187 := congrArg (fun a => fullMask 1 box1256 ||| a) eq185
private noncomputable def box1257 : List (Fin 31) := [3,9,12,13,21,23,26]
private noncomputable def box1258 : List (Fin 31) := [2,6,10,13,22,25,28]
private noncomputable def box1259 : List (Fin 31) := [3,6,10,13,21,25,27]
private noncomputable def box1260 : List (Fin 31) := [1,3,12,18,25,26,29]
private noncomputable def box1261 : List (Fin 31) := [1,10,13,15,21,23,28]
private noncomputable def box1262 : List (Fin 31) := [1,9,13,17,18,25,28]
private noncomputable def box1263 : List (Fin 31) := [1,7,9,18,23,25,28]
private noncomputable def box1264 : List (Fin 31) := [3,6,12,15,21,22,27]
private noncomputable def box1265 : List (Fin 31) := [1,9,12,19,20,23,28]
private noncomputable def box1266 : List (Fin 31) := [2,9,12,17,18,23,27]
private noncomputable def box1267 : List (Fin 31) := [1,6,13,18,20,23,29]
private noncomputable def box1268 : List (Fin 31) := [2,3,11,19,22,25,29]
private noncomputable def box1269 : List (Fin 31) := [1,4,10,16,22,27,29]
private noncomputable def box1270 : List (Fin 31) := [2,6,9,14,21,23,29]
private noncomputable def box1271 : List (Fin 31) := [1,6,10,16,22,24,29]
private noncomputable def box1272 : List (Fin 31) := [3,7,10,13,21,22,28]
private noncomputable def box1273 : List (Fin 31) := [3,6,9,14,17,23,29]
private noncomputable def box1274 : List (Fin 31) := [3,6,10,12,20,24,28]
private noncomputable def leaf188 : SignCertificate.Tree 31 := .leaf [(1922,box1256),(186,box1257),(620,box1258),(93,box1259),(2387,box547),(434,box1260),(186,box1261),(558,box1262),(62,box1263),(217,box1264),(31,box801),(124,box1265),(992,box1266),(341,box1267),(465,box1268),(465,box1269),(310,box1270),(217,box1271),(403,box1272),(155,box1273),(403,box1274)] [] 2387
private theorem checked188 : leaf188.checkCount tally 6 593775 mask185 pos185 neg187 := by decide +kernel
private theorem ok188 : SignCertificate.Excludes 30 6 pos185 neg187 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf188 thresholdOK eq185 checked188
private noncomputable def box1275 : List (Fin 31) := [3,7,8,14,20,22,28]
private noncomputable def box1276 : List (Fin 31) := [3,7,8,15,19,24,27]
private noncomputable def box1277 : List (Fin 31) := [6,9,12,13,19,21,24]
private noncomputable def box1278 : List (Fin 31) := [8,9,12,13,17,22,24]
private noncomputable def box1279 : List (Fin 31) := [4,10,14,16,17,20,25]
private noncomputable def box1280 : List (Fin 31) := [2,7,11,16,19,21,28]
private noncomputable def box1281 : List (Fin 31) := [2,6,10,15,19,23,28]
private noncomputable def box1282 : List (Fin 31) := [2,7,10,13,20,23,28]
private noncomputable def box1283 : List (Fin 31) := [3,6,11,13,17,23,28]
private noncomputable def box1284 : List (Fin 31) := [1,7,11,17,19,22,29]
private noncomputable def box1285 : List (Fin 31) := [1,6,9,16,19,25,29]
private noncomputable def box1286 : List (Fin 31) := [1,9,10,15,21,22,29]
private noncomputable def box1287 : List (Fin 31) := [1,9,10,14,18,24,29]
private noncomputable def box1288 : List (Fin 31) := [1,4,11,15,22,25,29]
private noncomputable def box1289 : List (Fin 31) := [2,9,12,14,18,23,27]
private noncomputable def box1290 : List (Fin 31) := [2,7,12,14,18,25,27]
private noncomputable def box1291 : List (Fin 31) := [3,4,10,18,22,24,27]
private noncomputable def box1292 : List (Fin 31) := [3,6,13,14,19,22,27]
private noncomputable def box1293 : List (Fin 31) := [1,4,12,18,21,24,29]
private noncomputable def leaf189 : SignCertificate.Tree 31 := .leaf [(806,box1275),(961,box1276),(1364,box1277),(589,box1278),(2325,box1279),(9982,box547),(434,box1280),(1240,box1281),(2635,box1282),(4867,box1283),(2201,box1284),(1984,box1285),(310,box1286),(651,box1287),(2728,box1288),(2728,box1289),(2945,box1290),(2821,box1291),(527,box1292),(2108,box1293)] [] 9982
private theorem checked189 : leaf189.checkCount tally 6 593775 mask187 pos187 neg80 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 30 6 pos187 neg80 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf189 thresholdOK eq187 checked189
private theorem ok187 : SignCertificate.Excludes 30 6 pos185 neg80 := SignCertificate.splitExcludes box1256 (by decide) ok189 ok188
private theorem ok185 : SignCertificate.Excludes 30 6 pos183 neg80 := SignCertificate.splitExcludes box1236 (by decide) ok187 ok186
private theorem ok183 : SignCertificate.Excludes 30 6 pos181 neg80 := SignCertificate.splitExcludes box1227 (by decide) ok185 ok184
private theorem ok181 : SignCertificate.Excludes 30 6 pos179 neg80 := SignCertificate.splitExcludes box1213 (by decide) ok183 ok182
private theorem ok179 : SignCertificate.Excludes 30 6 pos177 neg80 := SignCertificate.splitExcludes box1203 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 30 6 pos175 neg80 := SignCertificate.splitExcludes box1192 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 30 6 pos173 neg80 := SignCertificate.splitExcludes box1175 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 30 6 pos171 neg80 := SignCertificate.splitExcludes box1160 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 30 6 pos169 neg80 := SignCertificate.splitExcludes box1153 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 30 6 pos167 neg80 := SignCertificate.splitExcludes box1142 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 30 6 pos135 neg80 := SignCertificate.splitExcludes box1134 (by decide) ok169 ok168
private theorem ok135 : SignCertificate.Excludes 30 6 pos133 neg80 := SignCertificate.splitExcludes box892 (by decide) ok167 ok136
private theorem ok133 : SignCertificate.Excludes 30 6 pos131 neg80 := SignCertificate.splitExcludes box884 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 30 6 pos129 neg80 := SignCertificate.splitExcludes box876 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 30 6 pos87 neg80 := SignCertificate.splitExcludes box868 (by decide) ok131 ok130
private theorem ok87 : SignCertificate.Excludes 30 6 pos85 neg80 := SignCertificate.splitExcludes box582 (by decide) ok129 ok88
private theorem ok85 : SignCertificate.Excludes 30 6 pos83 neg80 := SignCertificate.splitExcludes box566 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 30 6 pos81 neg80 := SignCertificate.splitExcludes box559 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 30 6 pos0 neg80 := SignCertificate.splitExcludes box548 (by decide) ok83 ok82
private theorem ok80 : SignCertificate.Excludes 30 6 pos0 seedNeg := SignCertificate.splitExcludes box547 (by decide) region12 ok81
private theorem ok0 : SignCertificate.Excludes 30 6 seedPos seedNeg := SignCertificate.splitExcludes box10 (by decide) ok80 ok1

theorem region13 : SignCertificate.Excludes 30 6 [[1,4,7,10,15,19,26],[0,3,8,14,17,27,30],[2,5,8,13,14,20,23],[0,6,13,17,22,25,27],[0,6,11,16,19,24,28],[0,5,12,14,17,25,28],[0,3,6,10,15,23,29],[0,4,7,15,18,23,26],[1,4,7,11,14,18,21],[0,6,8,12,16,20,27]] [] := ok0

end MMSConjecture.N31K7
