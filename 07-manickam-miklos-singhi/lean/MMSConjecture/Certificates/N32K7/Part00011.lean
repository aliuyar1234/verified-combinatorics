import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N32K7.Part00002
import MMSConjecture.Certificates.N32K7.Part00003
import MMSConjecture.Certificates.N32K7.Part00004
import MMSConjecture.Certificates.N32K7.Part00005
import MMSConjecture.Certificates.N32K7.Part00007
import MMSConjecture.Certificates.N32K7.Part00009
import MMSConjecture.Certificates.N32K7.Part00010

namespace MMSConjecture.N32K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 32) := [0,6,12,17,21,23,28]
private noncomputable def box1 : List (Fin 32) := [0,6,10,14,18,21,25]
private noncomputable def box2 : List (Fin 32) := [1,4,8,11,15,18,22]
private noncomputable def box3 : List (Fin 32) := [0,4,9,12,20,24,27]
private noncomputable def box4 : List (Fin 32) := [0,4,8,13,17,22,29]
private noncomputable def seedPos : List (List (Fin 32)) := [box0,box1,box2,box3,box4]
private noncomputable def seedNeg : List (List (Fin 32)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 32 1 1 zeroMask [0,4,8,13,17,22,29] [0,4,9,12,20,24,27] [1,4,8,11,15,18,22] [0,6,10,14,18,21,25] [0,6,12,17,21,23,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 31 6 ≤ 736281 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1682928 5
private noncomputable def box5 : List (Fin 32) := [0,6,11,15,20,27,29]
private noncomputable def pos0 := box5 :: seedPos
private noncomputable def neg0 := box5 :: seedNeg
private noncomputable def mask0 := fullMask 1 box5 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box5 ||| a) seedEq
private noncomputable def box6 : List (Fin 32) := [2,5,8,14,18,22,25]
private noncomputable def pos1 := box6 :: seedPos
private noncomputable def neg1 := box6 :: neg0
private noncomputable def mask1 := fullMask 1 box6 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box6 ||| a) seedEq
private noncomputable def box7 : List (Fin 32) := [3,9,12,13,22,24,31]
private noncomputable def box8 : List (Fin 32) := [3,4,12,16,24,28,31]
private noncomputable def box9 : List (Fin 32) := [1,10,13,19,21,26,31]
private noncomputable def box10 : List (Fin 32) := [1,10,12,19,22,26,31]
private noncomputable def leaf2 : SignCertificate.Tree 32 := .leaf [(384,box5),(416,box6),(64,box7),(96,box8),(32,box9),(32,box10)] [] 224
private theorem checked2 : leaf2.checkCount tally 6 736281 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 31 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box11 : List (Fin 32) := [2,4,7,12,16,23,28]
private noncomputable def pos3 := box11 :: pos1
private noncomputable def neg3 := box11 :: neg0
private noncomputable def mask3 := fullMask 1 box11 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box11 ||| a) eq1
private noncomputable def box12 : List (Fin 32) := [1,9,14,19,20,26,31]
private noncomputable def box13 : List (Fin 32) := [1,10,13,18,22,25,31]
private noncomputable def box14 : List (Fin 32) := [5,9,18,21,22,25,26]
private noncomputable def box15 : List (Fin 32) := [9,10,14,19,21,24,26]
private noncomputable def box16 : List (Fin 32) := [3,9,14,17,19,22,31]
private noncomputable def box17 : List (Fin 32) := [1,8,16,21,22,26,30]
private noncomputable def leaf4 : SignCertificate.Tree 32 := .leaf [(224,box5),(416,box11),(64,box12),(128,box13),(32,box14),(96,box15),(32,box16),(32,box17)] [] 224
private theorem checked4 : leaf4.checkCount tally 6 736281 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 31 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box18 : List (Fin 32) := [1,2,7,9,17,25,30]
private noncomputable def pos5 := box18 :: pos3
private noncomputable def neg5 := box18 :: neg0
private noncomputable def mask5 := fullMask 1 box18 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box18 ||| a) eq3
private noncomputable def box19 : List (Fin 32) := [4,5,13,17,21,24,31]
private noncomputable def box20 : List (Fin 32) := [5,11,16,19,21,24,26]
private noncomputable def box21 : List (Fin 32) := [4,11,12,14,18,23,31]
private noncomputable def box22 : List (Fin 32) := [4,10,13,16,21,24,28]
private noncomputable def box23 : List (Fin 32) := [5,8,13,16,21,24,28]
private noncomputable def box24 : List (Fin 32) := [3,8,13,16,22,23,30]
private noncomputable def box25 : List (Fin 32) := [4,10,13,19,21,23,28]
private noncomputable def box26 : List (Fin 32) := [8,12,14,19,21,23,26]
private noncomputable def box27 : List (Fin 32) := [5,13,14,17,21,22,28]
private noncomputable def leaf6 : SignCertificate.Tree 32 := .leaf [(224,box5),(320,box18),(32,box19),(96,box20),(64,box21),(32,box22),(64,box23),(32,box24),(96,box25),(32,box26),(32,box27)] [] 224
private theorem checked6 : leaf6.checkCount tally 6 736281 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 31 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box28 : List (Fin 32) := [3,7,9,12,14,18,24]
private noncomputable def pos7 := box28 :: pos5
private noncomputable def neg7 := box28 :: neg0
private noncomputable def mask7 := fullMask 1 box28 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box28 ||| a) eq5
private noncomputable def box29 : List (Fin 32) := [2,5,10,18,23,27,31]
private noncomputable def box30 : List (Fin 32) := [1,10,18,19,22,25,30]
private noncomputable def box31 : List (Fin 32) := [1,5,17,22,25,26,31]
private noncomputable def box32 : List (Fin 32) := [1,4,16,21,26,28,31]
private noncomputable def box33 : List (Fin 32) := [1,8,17,19,22,26,30]
private noncomputable def box34 : List (Fin 32) := [2,5,15,20,23,26,30]
private noncomputable def box35 : List (Fin 32) := [2,4,13,19,23,27,31]
private noncomputable def leaf8 : SignCertificate.Tree 32 := .leaf [(288,box5),(352,box28),(64,box29),(32,box30),(64,box31),(32,box32),(32,box33),(96,box34),(64,box35)] [] 224
private theorem checked8 : leaf8.checkCount tally 6 736281 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 31 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box36 : List (Fin 32) := [0,7,8,14,22,26,29]
private noncomputable def pos9 := box36 :: pos7
private noncomputable def neg9 := box36 :: neg0
private noncomputable def mask9 := fullMask 1 box36 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box36 ||| a) eq7
private noncomputable def box37 : List (Fin 32) := [2,4,11,16,18,20,27]
private noncomputable def pos10 := box37 :: pos7
private noncomputable def neg10 := box37 :: neg9
private noncomputable def mask10 := fullMask 1 box37 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box37 ||| a) eq7
private noncomputable def box38 : List (Fin 32) := [5,9,10,13,21,25,30]
private noncomputable def box39 : List (Fin 32) := [1,9,13,17,22,25,31]
private noncomputable def box40 : List (Fin 32) := [3,6,12,15,24,25,30]
private noncomputable def box41 : List (Fin 32) := [1,6,15,22,24,25,31]
private noncomputable def box42 : List (Fin 32) := [4,9,10,13,21,24,31]
private noncomputable def box43 : List (Fin 32) := [6,8,10,13,19,24,31]
private noncomputable def leaf11 : SignCertificate.Tree 32 := .leaf [(32,box5),(384,box37),(288,box36),(32,box38),(64,box39),(64,box40),(64,box41),(32,box42),(64,box43)] [] 224
private theorem checked11 : leaf11.checkCount tally 6 736281 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 31 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box44 : List (Fin 32) := [1,4,9,12,17,23,30]
private noncomputable def pos12 := box44 :: pos10
private noncomputable def neg12 := box44 :: neg9
private noncomputable def mask12 := fullMask 1 box44 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box44 ||| a) eq10
private noncomputable def box45 : List (Fin 32) := [7,8,17,19,21,25,26]
private noncomputable def box46 : List (Fin 32) := [6,8,16,20,21,22,28]
private noncomputable def box47 : List (Fin 32) := [3,8,16,21,23,25,27]
private noncomputable def box48 : List (Fin 32) := [3,7,15,19,22,25,28]
private noncomputable def box49 : List (Fin 32) := [3,10,15,18,21,26,27]
private noncomputable def box50 : List (Fin 32) := [6,7,13,15,21,26,28]
private noncomputable def box51 : List (Fin 32) := [6,13,14,16,21,25,26]
private noncomputable def box52 : List (Fin 32) := [7,8,15,16,20,25,27]
private noncomputable def box53 : List (Fin 32) := [3,11,14,17,21,24,28]
private noncomputable def box54 : List (Fin 32) := [6,7,15,18,21,25,27]
private noncomputable def box55 : List (Fin 32) := [5,8,14,16,19,25,28]
private noncomputable def box56 : List (Fin 32) := [3,8,14,19,20,26,28]
private noncomputable def leaf13 : SignCertificate.Tree 32 := .leaf [(2016,box5),(7168,box44),(96,box45),(800,box46),(1568,box36),(288,box47),(1216,box48),(864,box49),(288,box50),(384,box51),(384,box52),(832,box53),(32,box54),(64,box55),(384,box56)] [] 3584
private theorem checked13 : leaf13.checkCount tally 6 736281 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 31 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf13 thresholdOK eq10 checked13
private theorem ok12 : SignCertificate.Excludes 31 6 pos10 neg9 := SignCertificate.splitExcludes box44 (by decide) region2 ok13
private theorem ok10 : SignCertificate.Excludes 31 6 pos7 neg9 := SignCertificate.splitExcludes box37 (by decide) ok12 ok11
private noncomputable def box57 : List (Fin 32) := [1,2,5,12,17,23,31]
private noncomputable def pos15 := box57 :: pos9
private noncomputable def neg15 := box57 :: neg0
private noncomputable def mask15 := fullMask 1 box57 ||| mask9
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box57 ||| a) eq9
private noncomputable def box58 : List (Fin 32) := [7,8,14,15,19,24,28]
private noncomputable def box59 : List (Fin 32) := [4,7,14,16,21,22,30]
private noncomputable def box60 : List (Fin 32) := [4,9,10,14,21,24,30]
private noncomputable def box61 : List (Fin 32) := [4,8,13,16,20,25,28]
private noncomputable def box62 : List (Fin 32) := [3,8,13,19,22,24,28]
private noncomputable def box63 : List (Fin 32) := [3,10,14,15,18,24,30]
private noncomputable def box64 : List (Fin 32) := [6,8,14,18,22,25,26]
private noncomputable def box65 : List (Fin 32) := [7,8,15,17,22,25,26]
private noncomputable def box66 : List (Fin 32) := [4,9,13,16,19,25,28]
private noncomputable def box67 : List (Fin 32) := [4,10,15,19,22,24,26]
private noncomputable def box68 : List (Fin 32) := [3,8,14,17,21,25,28]
private noncomputable def box69 : List (Fin 32) := [3,7,10,18,20,25,30]
private noncomputable def box70 : List (Fin 32) := [7,9,13,17,22,24,26]
private noncomputable def box71 : List (Fin 32) := [4,8,10,14,19,26,30]
private noncomputable def box72 : List (Fin 32) := [3,8,14,16,21,26,28]
private noncomputable def box73 : List (Fin 32) := [8,9,14,16,19,22,28]
private noncomputable def leaf16 : SignCertificate.Tree 32 := .leaf [(2016,box5),(2016,box57),(32,box58),(160,box59),(480,box60),(64,box61),(544,box62),(128,box63),(160,box64),(160,box65),(736,box66),(160,box67),(64,box68),(832,box69),(672,box70),(416,box71),(448,box72),(128,box73)] [] 2016
private theorem checked16 : leaf16.checkCount tally 6 736281 mask9 pos9 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 31 6 pos9 neg15 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf16 thresholdOK eq9 checked16
private noncomputable def box74 : List (Fin 32) := [0,8,14,16,19,24,29]
private noncomputable def pos17 := box74 :: pos15
private noncomputable def neg17 := box74 :: neg0
private noncomputable def mask17 := fullMask 1 box74 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box74 ||| a) eq15
private noncomputable def box75 : List (Fin 32) := [1,7,10,14,18,22,25]
private noncomputable def pos18 := box75 :: pos15
private noncomputable def neg18 := box75 :: neg17
private noncomputable def mask18 := fullMask 1 box75 ||| mask15
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box75 ||| a) eq15
private noncomputable def box76 : List (Fin 32) := [4,5,11,13,21,28,31]
private noncomputable def box77 : List (Fin 32) := [4,5,9,19,21,29,30]
private noncomputable def box78 : List (Fin 32) := [3,5,9,16,22,27,31]
private noncomputable def box79 : List (Fin 32) := [4,5,9,17,23,28,30]
private noncomputable def box80 : List (Fin 32) := [3,4,12,19,23,28,30]
private noncomputable def box81 : List (Fin 32) := [4,9,12,13,20,24,30]
private noncomputable def box82 : List (Fin 32) := [3,4,12,17,20,30,31]
private noncomputable def leaf19 : SignCertificate.Tree 32 := .leaf [(224,box5),(448,box75),(32,box76),(32,box77),(128,box78),(32,box79),(32,box80),(32,box81),(64,box82)] [] 224
private theorem checked19 : leaf19.checkCount tally 6 736281 mask15 pos15 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 31 6 pos15 neg18 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf19 thresholdOK eq15 checked19
private noncomputable def box83 : List (Fin 32) := [2,4,7,16,19,22,26]
private noncomputable def pos20 := box83 :: pos18
private noncomputable def neg20 := box83 :: neg17
private noncomputable def mask20 : Nat := unionDigits% 32 1 1 seedMask [2,5,8,14,18,22,25] [2,4,7,12,16,23,28] [1,2,7,9,17,25,30] [3,7,9,12,14,18,24] [0,7,8,14,22,26,29] [1,2,5,12,17,23,31] [1,7,10,14,18,22,25] [2,4,7,16,19,22,26]
private theorem cached20 : fullMask 1 box83 ||| mask18 = mask20 := by decide +kernel
private theorem eq20 : fullUnion 1 pos20 = mask20 := (congrArg (fun a => fullMask 1 box83 ||| a) eq18).trans cached20
private noncomputable def box84 : List (Fin 32) := [1,10,13,14,22,28,31]
private noncomputable def box85 : List (Fin 32) := [1,10,12,14,23,28,31]
private noncomputable def box86 : List (Fin 32) := [5,6,10,13,21,25,31]
private noncomputable def box87 : List (Fin 32) := [1,8,12,18,23,25,31]
private noncomputable def box88 : List (Fin 32) := [1,9,13,16,23,25,31]
private noncomputable def box89 : List (Fin 32) := [3,9,13,15,24,25,28]
private noncomputable def box90 : List (Fin 32) := [3,10,13,15,18,24,30]
private noncomputable def box91 : List (Fin 32) := [3,8,11,13,18,27,31]
private noncomputable def box92 : List (Fin 32) := [3,8,10,14,21,24,31]
private noncomputable def box93 : List (Fin 32) := [3,8,10,13,21,28,30]
private noncomputable def box94 : List (Fin 32) := [6,8,10,13,18,27,30]
private noncomputable def box95 : List (Fin 32) := [5,9,11,13,18,25,30]
private noncomputable def box96 : List (Fin 32) := [6,8,11,13,18,25,30]
private noncomputable def leaf21 : SignCertificate.Tree 32 := .leaf [(1568,box5),(3136,box83),(96,box84),(896,box85),(192,box86),(576,box87),(32,box88),(32,box89),(416,box90),(64,box91),(160,box92),(224,box93),(32,box94),(704,box95),(224,box96),(864,box74)] [] 2016
private theorem checked21 : leaf21.checkCount tally 6 736281 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 31 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box97 : List (Fin 32) := [1,3,7,13,21,25,28]
private noncomputable def pos22 := box97 :: pos20
private noncomputable def neg22 := box97 :: neg17
private noncomputable def mask22 := fullMask 1 box97 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box97 ||| a) eq20
private noncomputable def box98 : List (Fin 32) := [5,10,14,18,19,23,27]
private noncomputable def box99 : List (Fin 32) := [2,10,12,18,20,24,30]
private noncomputable def box100 : List (Fin 32) := [2,7,11,18,21,24,31]
private noncomputable def box101 : List (Fin 32) := [2,7,12,16,21,24,31]
private noncomputable def box102 : List (Fin 32) := [4,8,10,17,18,23,31]
private noncomputable def box103 : List (Fin 32) := [5,10,12,15,16,23,31]
private noncomputable def box104 : List (Fin 32) := [6,9,11,15,17,22,31]
private noncomputable def box105 : List (Fin 32) := [5,6,12,17,20,23,30]
private noncomputable def box106 : List (Fin 32) := [5,12,16,18,20,23,26]
private noncomputable def box107 : List (Fin 32) := [4,6,12,16,18,24,31]
private noncomputable def box108 : List (Fin 32) := [6,12,15,17,19,24,26]
private noncomputable def box109 : List (Fin 32) := [5,11,12,16,19,26,27]
private noncomputable def box110 : List (Fin 32) := [5,8,12,17,22,24,27]
private noncomputable def leaf23 : SignCertificate.Tree 32 := .leaf [(256,box5),(736,box97),(64,box98),(96,box99),(32,box100),(32,box101),(192,box74),(256,box102),(32,box103),(64,box104),(64,box105),(32,box106),(32,box107),(32,box108),(96,box109),(32,box110)] [] 448
private theorem checked23 : leaf23.checkCount tally 6 736281 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 31 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def pos24 := box44 :: pos22
private noncomputable def neg24 := box44 :: neg17
private noncomputable def mask24 := fullMask 1 box44 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box44 ||| a) eq22
private noncomputable def box111 : List (Fin 32) := [3,7,12,19,22,26,28]
private noncomputable def box112 : List (Fin 32) := [3,8,16,18,22,25,27]
private noncomputable def box113 : List (Fin 32) := [5,8,11,16,20,25,28]
private noncomputable def box114 : List (Fin 32) := [7,11,15,16,19,21,28]
private noncomputable def box115 : List (Fin 32) := [5,8,15,19,21,25,26]
private noncomputable def leaf25 : SignCertificate.Tree 32 := .leaf [(160,box5),(448,box44),(160,box111),(64,box112),(32,box113),(32,box114),(64,box74),(64,box115)] [] 224
private theorem checked25 : leaf25.checkCount tally 6 736281 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 31 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf25 thresholdOK eq22 checked25
private theorem ok24 : SignCertificate.Excludes 31 6 pos22 neg17 := SignCertificate.splitExcludes box44 (by decide) region3 ok25
private theorem ok22 : SignCertificate.Excludes 31 6 pos20 neg17 := SignCertificate.splitExcludes box97 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 31 6 pos18 neg17 := SignCertificate.splitExcludes box83 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 31 6 pos15 neg17 := SignCertificate.splitExcludes box75 (by decide) ok20 ok19
private noncomputable def box116 : List (Fin 32) := [1,4,9,13,18,21,30]
private noncomputable def pos27 := box116 :: pos17
private noncomputable def neg27 := box116 :: neg0
private noncomputable def mask27 : Nat := unionDigits% 32 1 1 seedMask [2,5,8,14,18,22,25] [2,4,7,12,16,23,28] [1,2,7,9,17,25,30] [3,7,9,12,14,18,24] [0,7,8,14,22,26,29] [1,2,5,12,17,23,31] [0,8,14,16,19,24,29] [1,4,9,13,18,21,30]
private theorem cached27 : fullMask 1 box116 ||| mask17 = mask27 := by decide +kernel
private theorem eq27 : fullUnion 1 pos27 = mask27 := (congrArg (fun a => fullMask 1 box116 ||| a) eq17).trans cached27
private noncomputable def box117 : List (Fin 32) := [6,8,14,17,21,25,26]
private noncomputable def box118 : List (Fin 32) := [3,11,12,17,24,25,27]
private noncomputable def box119 : List (Fin 32) := [3,7,11,20,23,25,28]
private noncomputable def box120 : List (Fin 32) := [3,7,12,17,22,26,28]
private noncomputable def box121 : List (Fin 32) := [3,8,14,17,22,24,28]
private noncomputable def box122 : List (Fin 32) := [3,8,12,15,24,26,28]
private noncomputable def leaf28 : SignCertificate.Tree 32 := .leaf [(224,box5),(448,box116),(128,box117),(32,box118),(64,box119),(32,box120),(32,box121),(64,box122)] [] 224
private theorem checked28 : leaf28.checkCount tally 6 736281 mask17 pos17 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 31 6 pos17 neg27 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf28 thresholdOK eq17 checked28
private noncomputable def box123 : List (Fin 32) := [3,5,9,12,16,19,26]
private noncomputable def pos29 := box123 :: pos27
private noncomputable def neg29 := box123 :: neg0
private noncomputable def mask29 := fullMask 1 box123 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box123 ||| a) eq27
private noncomputable def box124 : List (Fin 32) := [1,4,15,20,23,28,31]
private noncomputable def box125 : List (Fin 32) := [1,8,16,19,23,25,30]
private noncomputable def box126 : List (Fin 32) := [2,8,10,16,20,25,31]
private noncomputable def box127 : List (Fin 32) := [2,9,10,17,22,25,30]
private noncomputable def box128 : List (Fin 32) := [2,6,12,18,22,25,30]
private noncomputable def box129 : List (Fin 32) := [2,8,14,18,24,25,28]
private noncomputable def box130 : List (Fin 32) := [2,6,13,20,23,24,30]
private noncomputable def box131 : List (Fin 32) := [1,4,14,18,23,30,31]
private noncomputable def box132 : List (Fin 32) := [1,8,14,20,23,24,31]
private noncomputable def leaf30 : SignCertificate.Tree 32 := .leaf [(224,box5),(352,box123),(32,box124),(32,box125),(32,box126),(32,box127),(64,box128),(64,box129),(32,box130),(64,box131),(96,box132)] [] 224
private theorem checked30 : leaf30.checkCount tally 6 736281 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 31 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box133 : List (Fin 32) := [1,4,8,17,19,24,26]
private noncomputable def pos31 := box133 :: pos29
private noncomputable def neg31 := box133 :: neg0
private noncomputable def mask31 := fullMask 1 box133 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box133 ||| a) eq29
private noncomputable def box134 : List (Fin 32) := [5,10,12,14,17,23,30]
private noncomputable def box135 : List (Fin 32) := [9,11,12,13,16,25,30]
private noncomputable def box136 : List (Fin 32) := [5,9,12,15,16,23,31]
private noncomputable def box137 : List (Fin 32) := [3,10,13,14,20,22,31]
private noncomputable def box138 : List (Fin 32) := [2,7,14,16,22,23,31]
private noncomputable def box139 : List (Fin 32) := [3,7,11,13,20,25,31]
private noncomputable def box140 : List (Fin 32) := [3,7,10,14,24,25,30]
private noncomputable def box141 : List (Fin 32) := [3,10,12,16,20,22,30]
private noncomputable def box142 : List (Fin 32) := [3,9,13,16,20,23,29]
private noncomputable def box143 : List (Fin 32) := [3,7,12,14,18,28,30]
private noncomputable def box144 : List (Fin 32) := [5,10,12,13,16,27,30]
private noncomputable def box145 : List (Fin 32) := [7,9,11,14,16,23,31]
private noncomputable def box146 : List (Fin 32) := [2,9,10,14,22,28,30]
private noncomputable def box147 : List (Fin 32) := [2,7,10,13,23,27,31]
private noncomputable def leaf32 : SignCertificate.Tree 32 := .leaf [(832,box134),(3104,box5),(4576,box133),(32,box135),(384,box136),(480,box137),(448,box138),(704,box139),(256,box140),(704,box141),(352,box142),(416,box143),(32,box144),(384,box145),(96,box146),(512,box147)] [] 2912
private theorem checked32 : leaf32.checkCount tally 6 736281 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 31 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf32 thresholdOK eq29 checked32
private theorem ok31 : SignCertificate.Excludes 31 6 pos29 neg0 := SignCertificate.splitExcludes box133 (by decide) region4 ok32
private theorem ok29 : SignCertificate.Excludes 31 6 pos27 neg0 := SignCertificate.splitExcludes box123 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 31 6 pos17 neg0 := SignCertificate.splitExcludes box116 (by decide) ok29 ok28
private theorem ok17 : SignCertificate.Excludes 31 6 pos15 neg0 := SignCertificate.splitExcludes box74 (by decide) ok27 ok18
private theorem ok15 : SignCertificate.Excludes 31 6 pos9 neg0 := SignCertificate.splitExcludes box57 (by decide) ok17 ok16
private theorem ok9 : SignCertificate.Excludes 31 6 pos7 neg0 := SignCertificate.splitExcludes box36 (by decide) ok15 ok10
private theorem ok7 : SignCertificate.Excludes 31 6 pos5 neg0 := SignCertificate.splitExcludes box28 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 31 6 pos3 neg0 := SignCertificate.splitExcludes box18 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 31 6 pos1 neg0 := SignCertificate.splitExcludes box11 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 31 6 seedPos neg0 := SignCertificate.splitExcludes box6 (by decide) ok3 ok2
private noncomputable def box148 : List (Fin 32) := [0,3,9,20,22,25,30]
private noncomputable def pos34 := box148 :: pos0
private noncomputable def neg34 := box148 :: seedNeg
private noncomputable def mask34 := fullMask 1 box148 ||| mask0
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box148 ||| a) eq0
private noncomputable def box149 : List (Fin 32) := [1,7,10,13,16,21,28]
private noncomputable def pos35 := box149 :: pos0
private noncomputable def neg35 := box149 :: neg34
private noncomputable def mask35 := fullMask 1 box149 ||| mask0
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box149 ||| a) eq0
private noncomputable def box150 : List (Fin 32) := [4,5,12,18,24,27,29]
private noncomputable def box151 : List (Fin 32) := [5,12,13,17,19,24,27]
private noncomputable def box152 : List (Fin 32) := [5,8,16,18,19,26,27]
private noncomputable def box153 : List (Fin 32) := [4,11,14,18,19,25,27]
private noncomputable def box154 : List (Fin 32) := [4,6,12,15,19,24,31]
private noncomputable def box155 : List (Fin 32) := [4,6,11,15,18,26,31]
private noncomputable def box156 : List (Fin 32) := [4,6,11,14,19,25,31]
private noncomputable def box157 : List (Fin 32) := [5,6,17,20,24,26,27]
private noncomputable def box158 : List (Fin 32) := [5,8,13,15,24,26,27]
private noncomputable def box159 : List (Fin 32) := [2,5,12,16,22,27,31]
private noncomputable def box160 : List (Fin 32) := [2,5,11,19,22,26,31]
private noncomputable def box161 : List (Fin 32) := [2,5,10,19,24,26,31]
private noncomputable def box162 : List (Fin 32) := [5,6,14,17,19,26,29]
private noncomputable def box163 : List (Fin 32) := [2,6,15,19,23,27,29]
private noncomputable def leaf36 : SignCertificate.Tree 32 := .leaf [(1120,box148),(224,box150),(1856,box149),(128,box151),(224,box152),(32,box153),(416,box154),(416,box155),(32,box156),(96,box157),(160,box158),(128,box159),(32,box160),(96,box161),(32,box162),(128,box163)] [] 1120
private theorem checked36 : leaf36.checkCount tally 6 736281 mask0 pos0 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 31 6 pos0 neg35 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf36 thresholdOK eq0 checked36
private noncomputable def box164 : List (Fin 32) := [4,6,10,12,14,17,26]
private noncomputable def pos37 := box164 :: pos35
private noncomputable def neg37 := box164 :: neg34
private noncomputable def mask37 := fullMask 1 box164 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box164 ||| a) eq35
private noncomputable def box165 : List (Fin 32) := [2,6,14,19,23,28,29]
private noncomputable def box166 : List (Fin 32) := [2,8,16,19,23,24,29]
private noncomputable def box167 : List (Fin 32) := [1,8,15,19,20,28,31]
private noncomputable def box168 : List (Fin 32) := [1,7,15,18,21,28,31]
private noncomputable def box169 : List (Fin 32) := [1,8,13,18,21,28,31]
private noncomputable def box170 : List (Fin 32) := [2,8,12,16,26,27,29]
private noncomputable def leaf38 : SignCertificate.Tree 32 := .leaf [(32,box165),(320,box148),(352,box164),(160,box166),(32,box167),(64,box168),(32,box169),(32,box170)] [] 224
private theorem checked38 : leaf38.checkCount tally 6 736281 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 31 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box171 : List (Fin 32) := [0,4,8,11,16,23,30]
private noncomputable def pos39 := box171 :: pos37
private noncomputable def neg39 := box171 :: neg34
private noncomputable def mask39 := fullMask 1 box171 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box171 ||| a) eq37
private noncomputable def box172 : List (Fin 32) := [3,10,15,18,21,22,29]
private noncomputable def box173 : List (Fin 32) := [3,10,13,18,19,26,28]
private noncomputable def box174 : List (Fin 32) := [2,7,14,18,21,27,29]
private noncomputable def box175 : List (Fin 32) := [6,8,13,15,21,26,27]
private noncomputable def box176 : List (Fin 32) := [3,6,15,20,22,26,28]
private noncomputable def box177 : List (Fin 32) := [2,7,13,19,22,26,29]
private noncomputable def box178 : List (Fin 32) := [2,10,14,19,22,25,28]
private noncomputable def box179 : List (Fin 32) := [2,12,14,20,21,25,28]
private noncomputable def box180 : List (Fin 32) := [6,9,14,18,20,25,26]
private noncomputable def box181 : List (Fin 32) := [2,7,14,20,22,25,29]
private noncomputable def box182 : List (Fin 32) := [3,9,10,19,21,25,29]
private noncomputable def box183 : List (Fin 32) := [6,11,13,15,19,25,27]
private noncomputable def box184 : List (Fin 32) := [6,9,13,15,21,24,27]
private noncomputable def box185 : List (Fin 32) := [6,10,15,18,20,22,27]
private noncomputable def box186 : List (Fin 32) := [3,7,13,19,22,25,28]
private noncomputable def box187 : List (Fin 32) := [6,7,15,19,20,25,27]
private noncomputable def leaf40 : SignCertificate.Tree 32 := .leaf [(896,box171),(32,box172),(128,box173),(224,box174),(32,box175),(192,box176),(64,box177),(32,box178),(64,box179),(32,box180),(64,box181),(64,box182),(64,box183),(32,box184),(32,box185),(32,box186),(64,box187)] [] 448
private theorem checked40 : leaf40.checkCount tally 6 736281 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 31 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box188 : List (Fin 32) := [1,5,10,13,18,24,28]
private noncomputable def pos41 := box188 :: pos39
private noncomputable def neg41 := box188 :: neg34
private noncomputable def mask41 := fullMask 1 box188 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box188 ||| a) eq39
private noncomputable def box189 : List (Fin 32) := [4,8,12,16,17,23,31]
private noncomputable def box190 : List (Fin 32) := [4,8,13,16,20,21,31]
private noncomputable def box191 : List (Fin 32) := [6,8,14,17,21,23,27]
private noncomputable def box192 : List (Fin 32) := [4,7,8,15,21,26,31]
private noncomputable def box193 : List (Fin 32) := [6,7,12,14,16,27,31]
private noncomputable def box194 : List (Fin 32) := [4,12,15,17,20,23,27]
private noncomputable def leaf42 : SignCertificate.Tree 32 := .leaf [(224,box148),(448,box188),(96,box189),(32,box190),(64,box191),(32,box192),(64,box193),(64,box194)] [] 224
private theorem checked42 : leaf42.checkCount tally 6 736281 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 31 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf42 thresholdOK eq39 checked42
private theorem ok41 : SignCertificate.Excludes 31 6 pos39 neg34 := SignCertificate.splitExcludes box188 (by decide) region5 ok42
private theorem ok39 : SignCertificate.Excludes 31 6 pos37 neg34 := SignCertificate.splitExcludes box171 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 31 6 pos35 neg34 := SignCertificate.splitExcludes box164 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 31 6 pos0 neg34 := SignCertificate.splitExcludes box149 (by decide) ok37 ok36
private noncomputable def box195 : List (Fin 32) := [0,8,16,18,21,23,27]
private noncomputable def pos44 := box195 :: pos34
private noncomputable def neg44 := box195 :: seedNeg
private noncomputable def mask44 := fullMask 1 box195 ||| mask34
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box195 ||| a) eq34
private noncomputable def box196 : List (Fin 32) := [1,5,9,12,19,22,28]
private noncomputable def pos45 := box196 :: pos34
private noncomputable def neg45 := box196 :: neg44
private noncomputable def mask45 := fullMask 1 box196 ||| mask34
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box196 ||| a) eq34
private noncomputable def box197 : List (Fin 32) := [3,4,12,17,22,28,31]
private noncomputable def box198 : List (Fin 32) := [4,7,13,15,16,26,31]
private noncomputable def box199 : List (Fin 32) := [4,7,10,15,17,26,31]
private noncomputable def box200 : List (Fin 32) := [3,4,14,15,22,29,31]
private noncomputable def box201 : List (Fin 32) := [3,11,12,15,17,26,30]
private noncomputable def leaf46 : SignCertificate.Tree 32 := .leaf [(224,box195),(544,box196),(64,box197),(32,box198),(96,box199),(32,box200),(32,box201)] [] 224
private theorem checked46 : leaf46.checkCount tally 6 736281 mask34 pos34 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 31 6 pos34 neg45 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf46 thresholdOK eq34 checked46
private theorem ok45 : SignCertificate.Excludes 31 6 pos34 neg44 := SignCertificate.splitExcludes box196 (by decide) region7 ok46
private noncomputable def box202 : List (Fin 32) := [1,4,8,11,15,21,25]
private noncomputable def pos48 := box202 :: pos44
private noncomputable def neg48 := box202 :: seedNeg
private noncomputable def mask48 := fullMask 1 box202 ||| mask44
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box202 ||| a) eq44
private noncomputable def box203 : List (Fin 32) := [0,16,20,25,28,30,31]
private noncomputable def box204 : List (Fin 32) := [0,16,20,24,29,30,31]
private noncomputable def box205 : List (Fin 32) := [0,16,19,26,29,30,31]
private noncomputable def box206 : List (Fin 32) := [7,12,15,17,19,20,29]
private noncomputable def leaf49 : SignCertificate.Tree 32 := .leaf [(768,box202),(32,box203),(160,box204),(32,box205),(32,box206)] [] 224
private theorem checked49 : leaf49.checkCount tally 6 736281 mask44 pos44 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 31 6 pos44 neg48 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf49 thresholdOK eq44 checked49
private noncomputable def box207 : List (Fin 32) := [2,4,8,13,17,19,24]
private noncomputable def pos50 := box207 :: pos48
private noncomputable def neg50 := box207 :: seedNeg
private noncomputable def mask50 := fullMask 1 box207 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box207 ||| a) eq48
private noncomputable def box208 : List (Fin 32) := [0,7,12,22,27,29,31]
private noncomputable def pos51 := box208 :: pos48
private noncomputable def neg51 := box208 :: neg50
private noncomputable def mask51 := fullMask 1 box208 ||| mask48
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box208 ||| a) eq48
private noncomputable def box209 : List (Fin 32) := [1,10,13,16,26,28,30]
private noncomputable def box210 : List (Fin 32) := [1,11,15,16,23,28,30]
private noncomputable def box211 : List (Fin 32) := [1,9,11,20,25,28,30]
private noncomputable def leaf52 : SignCertificate.Tree 32 := .leaf [(224,box208),(576,box207),(32,box209),(128,box210),(64,box211)] [] 224
private theorem checked52 : leaf52.checkCount tally 6 736281 mask48 pos48 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 31 6 pos48 neg51 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf52 thresholdOK eq48 checked52
private noncomputable def box212 : List (Fin 32) := [0,11,18,23,27,28,31]
private noncomputable def pos53 := box212 :: pos51
private noncomputable def neg53 := box212 :: neg50
private noncomputable def mask53 := fullMask 1 box212 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box212 ||| a) eq51
private noncomputable def box213 : List (Fin 32) := [1,7,13,15,20,26,30]
private noncomputable def box214 : List (Fin 32) := [1,6,10,16,22,29,30]
private noncomputable def box215 : List (Fin 32) := [3,7,10,15,16,22,29]
private noncomputable def box216 : List (Fin 32) := [1,6,12,16,22,26,30]
private noncomputable def box217 : List (Fin 32) := [5,7,10,12,15,24,29]
private noncomputable def box218 : List (Fin 32) := [1,8,10,15,21,27,30]
private noncomputable def leaf54 : SignCertificate.Tree 32 := .leaf [(224,box212),(416,box207),(32,box213),(32,box214),(64,box215),(128,box216),(96,box217),(32,box218)] [] 224
private theorem checked54 : leaf54.checkCount tally 6 736281 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 31 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box219 : List (Fin 32) := [2,6,10,13,15,23,25]
private noncomputable def box220 : List (Fin 32) := [1,5,12,13,18,22,28]
private noncomputable def box221 : List (Fin 32) := [1,5,11,18,19,23,26]
private noncomputable def box222 : List (Fin 32) := [1,5,11,15,17,24,27]
private noncomputable def box223 : List (Fin 32) := [0,12,20,26,29,30,31]
private noncomputable def box224 : List (Fin 32) := [4,7,8,9,16,21,27]
private noncomputable def box225 : List (Fin 32) := [2,5,8,9,17,23,29]
private noncomputable def box226 : List (Fin 32) := [5,7,8,9,14,23,27]
private noncomputable def box227 : List (Fin 32) := [5,7,8,9,17,20,27]
private noncomputable def box228 : List (Fin 32) := [3,6,8,9,14,24,28]
private noncomputable def box229 : List (Fin 32) := [0,18,22,24,25,30,31]
private noncomputable def box230 : List (Fin 32) := [0,17,19,24,26,30,31]
private noncomputable def box231 : List (Fin 32) := [3,4,11,16,18,21,24]
private noncomputable def leaf55 : SignCertificate.Tree 32 := .leaf [(896,box219),(1088,box220),(32,box221),(224,box222),(896,box223),(256,box224),(448,box225),(64,box226),(448,box227),(256,box228),(256,box229),(192,box230),(1088,box231)] [] 1344
private theorem checked55 : leaf55.checkCount tally 6 736281 mask53 pos53 neg50 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 31 6 pos53 neg50 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf55 thresholdOK eq53 checked55
private theorem ok53 : SignCertificate.Excludes 31 6 pos51 neg50 := SignCertificate.splitExcludes box212 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 31 6 pos48 neg50 := SignCertificate.splitExcludes box208 (by decide) ok53 ok52
private noncomputable def box232 : List (Fin 32) := [0,4,10,12,20,27,31]
private noncomputable def pos56 := box232 :: pos50
private noncomputable def neg56 := box232 :: seedNeg
private noncomputable def mask56 := fullMask 1 box232 ||| mask50
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box232 ||| a) eq50
private noncomputable def box233 : List (Fin 32) := [2,6,8,11,15,18,28]
private noncomputable def pos57 := box233 :: pos50
private noncomputable def neg57 := box233 :: neg56
private noncomputable def mask57 := fullMask 1 box233 ||| mask50
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box233 ||| a) eq50
private noncomputable def box234 : List (Fin 32) := [1,12,15,20,24,26,29]
private noncomputable def box235 : List (Fin 32) := [1,9,15,18,23,26,30]
private noncomputable def box236 : List (Fin 32) := [1,12,16,19,22,25,30]
private noncomputable def box237 : List (Fin 32) := [1,7,16,21,24,26,30]
private noncomputable def box238 : List (Fin 32) := [3,5,13,17,21,25,30]
private noncomputable def box239 : List (Fin 32) := [3,5,14,19,23,25,29]
private noncomputable def box240 : List (Fin 32) := [5,8,16,20,21,24,26]
private noncomputable def box241 : List (Fin 32) := [5,8,14,19,23,24,26]
private noncomputable def box242 : List (Fin 32) := [5,11,14,17,22,23,26]
private noncomputable def box243 : List (Fin 32) := [5,13,16,22,23,24,25]
private noncomputable def leaf58 : SignCertificate.Tree 32 := .leaf [(448,box232),(704,box233),(32,box234),(64,box235),(160,box236),(192,box237),(32,box238),(160,box239),(32,box240),(96,box241),(32,box242),(96,box243)] [] 448
private theorem checked58 : leaf58.checkCount tally 6 736281 mask50 pos50 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 31 6 pos50 neg57 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf58 thresholdOK eq50 checked58
private noncomputable def box244 : List (Fin 32) := [1,5,7,14,18,24,29]
private noncomputable def pos59 := box244 :: pos57
private noncomputable def neg59 := box244 :: neg56
private noncomputable def mask59 := fullMask 1 box244 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box244 ||| a) eq57
private noncomputable def box245 : List (Fin 32) := [3,7,11,17,23,26,28]
private noncomputable def box246 : List (Fin 32) := [3,9,15,17,21,23,28]
private noncomputable def box247 : List (Fin 32) := [11,12,13,17,20,22,26]
private noncomputable def box248 : List (Fin 32) := [5,10,13,19,21,23,26]
private noncomputable def box249 : List (Fin 32) := [3,11,13,16,22,25,27]
private noncomputable def leaf60 : SignCertificate.Tree 32 := .leaf [(224,box232),(448,box244),(32,box245),(128,box246),(64,box247),(64,box248),(64,box249)] [] 224
private theorem checked60 : leaf60.checkCount tally 6 736281 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 31 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box250 : List (Fin 32) := [1,2,7,15,19,25,30]
private noncomputable def pos61 := box250 :: pos59
private noncomputable def neg61 := box250 :: neg56
private noncomputable def mask61 : Nat := unionDigits% 32 1 1 seedMask [0,6,11,15,20,27,29] [0,3,9,20,22,25,30] [0,8,16,18,21,23,27] [1,4,8,11,15,21,25] [2,4,8,13,17,19,24] [2,6,8,11,15,18,28] [1,5,7,14,18,24,29] [1,2,7,15,19,25,30]
private theorem cached61 : fullMask 1 box250 ||| mask59 = mask61 := by decide +kernel
private theorem eq61 : fullUnion 1 pos61 = mask61 := (congrArg (fun a => fullMask 1 box250 ||| a) eq59).trans cached61
private noncomputable def box251 : List (Fin 32) := [6,9,11,14,21,23,28]
private noncomputable def box252 : List (Fin 32) := [3,6,14,17,22,24,29]
private noncomputable def box253 : List (Fin 32) := [4,9,11,16,18,24,29]
private noncomputable def box254 : List (Fin 32) := [6,9,11,15,18,24,28]
private noncomputable def box255 : List (Fin 32) := [6,9,12,15,18,23,28]
private noncomputable def box256 : List (Fin 32) := [5,8,11,16,18,26,28]
private noncomputable def box257 : List (Fin 32) := [5,9,13,17,22,23,26]
private noncomputable def box258 : List (Fin 32) := [3,8,11,16,21,26,28]
private noncomputable def box259 : List (Fin 32) := [3,8,13,17,20,23,29]
private noncomputable def box260 : List (Fin 32) := [4,9,12,14,21,24,28]
private noncomputable def box261 : List (Fin 32) := [5,11,14,18,21,22,26]
private noncomputable def box262 : List (Fin 32) := [6,8,13,16,22,24,26]
private noncomputable def leaf62 : SignCertificate.Tree 32 := .leaf [(224,box232),(224,box250),(32,box251),(96,box252),(32,box253),(32,box254),(32,box255),(64,box256),(64,box257),(32,box258),(96,box259),(32,box260),(32,box261),(32,box262)] [] 224
private theorem checked62 : leaf62.checkCount tally 6 736281 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 31 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box263 : List (Fin 32) := [2,6,11,14,17,21,23]
private noncomputable def pos63 := box263 :: pos61
private noncomputable def neg63 := box263 :: neg56
private noncomputable def mask63 := fullMask 1 box263 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box263 ||| a) eq61
private noncomputable def box264 : List (Fin 32) := [3,5,9,15,26,29,30]
private noncomputable def box265 : List (Fin 32) := [3,5,8,19,25,29,30]
private noncomputable def box266 : List (Fin 32) := [1,9,15,19,25,27,29]
private noncomputable def box267 : List (Fin 32) := [1,5,18,19,27,29,30]
private noncomputable def box268 : List (Fin 32) := [5,7,9,16,24,26,28]
private noncomputable def box269 : List (Fin 32) := [5,8,9,13,25,26,29]
private noncomputable def box270 : List (Fin 32) := [1,8,15,19,23,26,30]
private noncomputable def box271 : List (Fin 32) := [1,8,16,17,22,28,30]
private noncomputable def box272 : List (Fin 32) := [1,7,15,19,22,28,30]
private noncomputable def leaf64 : SignCertificate.Tree 32 := .leaf [(32,box264),(32,box265),(224,box232),(384,box263),(64,box266),(32,box267),(64,box268),(64,box269),(64,box270),(32,box271),(32,box272)] [] 224
private theorem checked64 : leaf64.checkCount tally 6 736281 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 31 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box273 : List (Fin 32) := [1,5,8,17,21,24,26]
private noncomputable def pos65 := box273 :: pos63
private noncomputable def neg65 := box273 :: neg56
private noncomputable def mask65 := fullMask 1 box273 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box273 ||| a) eq63
private noncomputable def box274 : List (Fin 32) := [3,11,14,15,19,23,29]
private noncomputable def box275 : List (Fin 32) := [3,7,13,16,19,23,30]
private noncomputable def box276 : List (Fin 32) := [2,11,14,15,22,25,29]
private noncomputable def box277 : List (Fin 32) := [2,11,13,16,18,26,30]
private noncomputable def box278 : List (Fin 32) := [7,9,11,14,15,28,30]
private noncomputable def box279 : List (Fin 32) := [3,7,14,16,18,27,29]
private noncomputable def box280 : List (Fin 32) := [6,7,12,14,19,22,30]
private noncomputable def box281 : List (Fin 32) := [6,11,12,15,16,24,29]
private noncomputable def box282 : List (Fin 32) := [6,9,12,15,16,23,30]
private noncomputable def leaf66 : SignCertificate.Tree 32 := .leaf [(224,box232),(384,box273),(96,box274),(96,box275),(32,box276),(32,box277),(32,box278),(32,box279),(32,box280),(32,box281),(32,box282)] [] 224
private theorem checked66 : leaf66.checkCount tally 6 736281 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 31 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box283 : List (Fin 32) := [3,5,7,13,16,21,26]
private noncomputable def pos67 := box283 :: pos65
private noncomputable def neg67 := box283 :: neg56
private noncomputable def mask67 := fullMask 1 box283 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box283 ||| a) eq65
private noncomputable def box284 : List (Fin 32) := [2,8,12,17,23,25,29]
private noncomputable def box285 : List (Fin 32) := [2,9,15,17,21,24,29]
private noncomputable def box286 : List (Fin 32) := [1,9,11,18,24,28,30]
private noncomputable def box287 : List (Fin 32) := [1,11,15,18,22,25,30]
private noncomputable def box288 : List (Fin 32) := [2,9,14,17,19,27,29]
private noncomputable def box289 : List (Fin 32) := [2,8,11,19,24,25,29]
private noncomputable def leaf68 : SignCertificate.Tree 32 := .leaf [(224,box232),(352,box283),(32,box284),(128,box285),(64,box286),(160,box287),(32,box288),(32,box289)] [] 224
private theorem checked68 : leaf68.checkCount tally 6 736281 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 31 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box290 : List (Fin 32) := [0,7,10,12,18,23,31]
private noncomputable def pos69 := box290 :: pos67
private noncomputable def neg69 := box290 :: neg56
private noncomputable def mask69 := fullMask 1 box290 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box290 ||| a) eq67
private noncomputable def box291 : List (Fin 32) := [0,3,8,15,17,28,31]
private noncomputable def pos70 := box291 :: pos67
private noncomputable def neg70 := box291 :: neg69
private noncomputable def mask70 := fullMask 1 box291 ||| mask67
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box291 ||| a) eq67
private noncomputable def box292 : List (Fin 32) := [1,7,11,13,19,23,27]
private noncomputable def pos71 := box292 :: pos67
private noncomputable def neg71 := box292 :: neg70
private noncomputable def mask71 := fullMask 1 box292 ||| mask67
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box292 ||| a) eq67
private noncomputable def box293 : List (Fin 32) := [5,6,9,16,20,25,30]
private noncomputable def box294 : List (Fin 32) := [4,6,9,18,22,24,30]
private noncomputable def box295 : List (Fin 32) := [2,5,14,21,22,25,30]
private noncomputable def box296 : List (Fin 32) := [2,6,15,20,21,24,30]
private noncomputable def box297 : List (Fin 32) := [4,6,10,17,20,26,29]
private noncomputable def box298 : List (Fin 32) := [4,9,15,16,22,24,26]
private noncomputable def box299 : List (Fin 32) := [4,10,13,16,21,25,26]
private noncomputable def box300 : List (Fin 32) := [5,6,14,16,18,25,29]
private noncomputable def box301 : List (Fin 32) := [4,10,12,16,18,22,29]
private noncomputable def box302 : List (Fin 32) := [5,6,10,15,18,26,30]
private noncomputable def box303 : List (Fin 32) := [5,9,10,15,18,22,30]
private noncomputable def box304 : List (Fin 32) := [2,6,11,17,22,26,30]
private noncomputable def box305 : List (Fin 32) := [3,6,13,16,21,25,29]
private noncomputable def box306 : List (Fin 32) := [5,9,12,16,21,24,26]
private noncomputable def box307 : List (Fin 32) := [5,6,10,16,21,25,29]
private noncomputable def box308 : List (Fin 32) := [3,5,12,17,21,25,30]
private noncomputable def leaf72 : SignCertificate.Tree 32 := .leaf [(4480,box292),(2656,box291),(128,box293),(480,box294),(1472,box295),(256,box296),(1408,box297),(672,box298),(160,box299),(32,box300),(416,box301),(352,box302),(32,box303),(480,box290),(64,box304),(128,box305),(480,box306),(288,box307),(352,box308)] [] 3136
private theorem checked72 : leaf72.checkCount tally 6 736281 mask67 pos67 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 31 6 pos67 neg71 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf72 thresholdOK eq67 checked72
private noncomputable def box309 : List (Fin 32) := [1,5,8,14,19,21,30]
private noncomputable def pos73 := box309 :: pos71
private noncomputable def neg73 := box309 :: neg70
private noncomputable def mask73 := fullMask 1 box309 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box309 ||| a) eq71
private noncomputable def box310 : List (Fin 32) := [2,10,13,19,24,26,27]
private noncomputable def box311 : List (Fin 32) := [2,10,13,17,22,25,28]
private noncomputable def box312 : List (Fin 32) := [2,10,13,16,20,25,29]
private noncomputable def box313 : List (Fin 32) := [2,11,12,16,23,26,28]
private noncomputable def box314 : List (Fin 32) := [4,7,11,17,24,25,27]
private noncomputable def box315 : List (Fin 32) := [3,6,11,16,22,26,29]
private noncomputable def box316 : List (Fin 32) := [4,9,11,18,20,24,27]
private noncomputable def box317 : List (Fin 32) := [4,6,13,17,23,26,27]
private noncomputable def box318 : List (Fin 32) := [2,6,16,17,22,26,29]
private noncomputable def box319 : List (Fin 32) := [2,6,15,18,23,25,29]
private noncomputable def box320 : List (Fin 32) := [2,6,14,18,22,26,29]
private noncomputable def box321 : List (Fin 32) := [3,9,13,17,22,24,27]
private noncomputable def box322 : List (Fin 32) := [4,9,13,16,20,23,27]
private noncomputable def box323 : List (Fin 32) := [3,7,13,16,21,25,28]
private noncomputable def box324 : List (Fin 32) := [4,8,12,15,22,25,27]
private noncomputable def box325 : List (Fin 32) := [2,9,11,15,24,26,29]
private noncomputable def box326 : List (Fin 32) := [4,7,11,16,20,25,28]
private noncomputable def box327 : List (Fin 32) := [4,10,12,15,20,24,27]
private noncomputable def box328 : List (Fin 32) := [2,6,13,20,23,25,29]
private noncomputable def leaf74 : SignCertificate.Tree 32 := .leaf [(32,box310),(64,box311),(64,box312),(96,box313),(288,box291),(64,box314),(672,box309),(192,box315),(160,box316),(384,box290),(128,box317),(64,box318),(32,box319),(96,box320),(64,box321),(32,box322),(128,box323),(64,box324),(64,box325),(96,box326),(128,box327),(160,box328)] [] 672
private theorem checked74 : leaf74.checkCount tally 6 736281 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 31 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box329 : List (Fin 32) := [2,4,6,15,20,24,28]
private noncomputable def pos75 := box329 :: pos73
private noncomputable def neg75 := box329 :: neg70
private noncomputable def mask75 := fullMask 1 box329 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box329 ||| a) eq73
private noncomputable def box330 : List (Fin 32) := [1,8,14,19,22,26,30]
private noncomputable def box331 : List (Fin 32) := [1,11,13,19,20,27,30]
private noncomputable def box332 : List (Fin 32) := [1,11,14,18,23,26,29]
private noncomputable def box333 : List (Fin 32) := [1,10,11,21,22,27,30]
private noncomputable def box334 : List (Fin 32) := [1,8,13,18,22,27,30]
private noncomputable def box335 : List (Fin 32) := [9,12,14,15,17,22,27]
private noncomputable def box336 : List (Fin 32) := [7,9,12,14,17,22,29]
private noncomputable def box337 : List (Fin 32) := [5,8,11,13,17,27,29]
private noncomputable def box338 : List (Fin 32) := [9,10,11,16,17,25,27]
private noncomputable def box339 : List (Fin 32) := [5,10,13,16,17,25,27]
private noncomputable def box340 : List (Fin 32) := [3,9,13,17,21,24,27]
private noncomputable def box341 : List (Fin 32) := [3,9,11,14,17,27,30]
private noncomputable def box342 : List (Fin 32) := [3,10,13,15,17,26,29]
private noncomputable def box343 : List (Fin 32) := [5,9,11,14,19,22,29]
private noncomputable def leaf76 : SignCertificate.Tree 32 := .leaf [(64,box291),(2368,box329),(1152,box330),(224,box331),(64,box332),(96,box333),(32,box334),(1504,box290),(32,box335),(96,box336),(192,box337),(64,box338),(416,box339),(448,box340),(64,box341),(192,box342),(160,box343)] [] 1568
private theorem checked76 : leaf76.checkCount tally 6 736281 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 31 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box344 : List (Fin 32) := [4,6,8,13,16,20,26]
private noncomputable def pos77 := box344 :: pos75
private noncomputable def neg77 := box344 :: neg70
private noncomputable def mask77 := fullMask 1 box344 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box344 ||| a) eq75
private noncomputable def box345 : List (Fin 32) := [2,10,11,20,22,24,29]
private noncomputable def box346 : List (Fin 32) := [2,10,13,19,22,24,28]
private noncomputable def box347 : List (Fin 32) := [1,5,14,21,24,27,30]
private noncomputable def box348 : List (Fin 32) := [2,7,12,18,23,25,29]
private noncomputable def box349 : List (Fin 32) := [3,10,12,17,20,23,28]
private noncomputable def box350 : List (Fin 32) := [1,10,15,19,23,25,29]
private noncomputable def box351 : List (Fin 32) := [1,10,14,21,23,25,29]
private noncomputable def box352 : List (Fin 32) := [1,7,13,19,22,27,30]
private noncomputable def box353 : List (Fin 32) := [3,8,11,18,19,24,29]
private noncomputable def box354 : List (Fin 32) := [3,9,11,14,22,24,29]
private noncomputable def box355 : List (Fin 32) := [2,11,12,19,21,25,28]
private noncomputable def box356 : List (Fin 32) := [3,7,11,16,19,24,30]
private noncomputable def box357 : List (Fin 32) := [2,9,12,17,22,24,29]
private noncomputable def box358 : List (Fin 32) := [2,5,11,18,22,27,30]
private noncomputable def leaf78 : SignCertificate.Tree 32 := .leaf [(256,box345),(64,box346),(1376,box291),(2528,box344),(896,box347),(352,box348),(640,box290),(32,box349),(640,box350),(352,box351),(128,box352),(32,box353),(64,box354),(128,box308),(544,box355),(384,box356),(320,box357),(480,box358)] [] 2016
private theorem checked78 : leaf78.checkCount tally 6 736281 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 31 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box359 : List (Fin 32) := [1,5,7,11,16,27,30]
private noncomputable def pos79 := box359 :: pos77
private noncomputable def neg79 := box359 :: neg70
private noncomputable def mask79 : Nat := unionDigits% 32 1 1 mask61 [2,6,11,14,17,21,23] [1,5,8,17,21,24,26] [3,5,7,13,16,21,26] [1,7,11,13,19,23,27] [1,5,8,14,19,21,30] [2,4,6,15,20,24,28] [4,6,8,13,16,20,26] [1,5,7,11,16,27,30]
private theorem cached79 : fullMask 1 box359 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box359 ||| a) eq77).trans cached79
private noncomputable def box360 : List (Fin 32) := [6,10,13,18,20,21,26]
private noncomputable def box361 : List (Fin 32) := [4,6,14,18,21,22,29]
private noncomputable def box362 : List (Fin 32) := [4,8,13,17,21,25,26]
private noncomputable def box363 : List (Fin 32) := [4,9,14,18,19,24,26]
private noncomputable def box364 : List (Fin 32) := [2,10,14,17,20,25,28]
private noncomputable def box365 : List (Fin 32) := [2,9,13,18,22,24,28]
private noncomputable def box366 : List (Fin 32) := [4,6,13,15,19,25,29]
private noncomputable def box367 : List (Fin 32) := [2,6,15,19,21,25,29]
private noncomputable def box368 : List (Fin 32) := [3,10,14,20,22,23,26]
private noncomputable def box369 : List (Fin 32) := [3,6,12,17,21,24,29]
private noncomputable def box370 : List (Fin 32) := [3,9,14,18,22,24,26]
private noncomputable def box371 : List (Fin 32) := [4,10,13,17,20,23,26]
private noncomputable def box372 : List (Fin 32) := [4,9,13,17,21,23,26]
private noncomputable def box373 : List (Fin 32) := [4,6,12,14,20,26,29]
private noncomputable def box374 : List (Fin 32) := [2,6,13,17,22,26,29]
private noncomputable def box375 : List (Fin 32) := [4,11,14,19,21,23,25]
private noncomputable def box376 : List (Fin 32) := [3,9,12,14,20,24,29]
private noncomputable def leaf80 : SignCertificate.Tree 32 := .leaf [(352,box291),(32,box360),(64,box232),(896,box359),(96,box361),(64,box362),(96,box363),(480,box290),(96,box364),(384,box365),(160,box366),(384,box367),(64,box368),(128,box369),(320,box370),(160,box371),(64,box372),(64,box373),(32,box374),(128,box375),(32,box376)] [] 896
private theorem checked80 : leaf80.checkCount tally 6 736281 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 31 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box377 : List (Fin 32) := [0,1,6,10,18,29,31]
private noncomputable def pos81 := box377 :: pos79
private noncomputable def neg81 := box377 :: neg70
private noncomputable def mask81 := fullMask 1 box377 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box377 ||| a) eq79
private noncomputable def box378 : List (Fin 32) := [2,8,14,18,22,24,28]
private noncomputable def box379 : List (Fin 32) := [4,9,11,16,19,25,27]
private noncomputable def box380 : List (Fin 32) := [5,10,12,15,19,24,26]
private noncomputable def box381 : List (Fin 32) := [3,7,12,16,22,24,28]
private noncomputable def box382 : List (Fin 32) := [5,8,11,14,22,24,27]
private noncomputable def box383 : List (Fin 32) := [5,8,13,15,21,22,27]
private noncomputable def box384 : List (Fin 32) := [3,7,14,17,21,23,28]
private noncomputable def box385 : List (Fin 32) := [3,9,13,17,21,23,27]
private noncomputable def box386 : List (Fin 32) := [4,9,12,17,20,24,26]
private noncomputable def box387 : List (Fin 32) := [4,9,11,15,20,23,28]
private noncomputable def box388 : List (Fin 32) := [2,5,14,17,22,25,30]
private noncomputable def box389 : List (Fin 32) := [4,8,13,19,21,23,26]
private noncomputable def box390 : List (Fin 32) := [2,7,12,16,20,25,30]
private noncomputable def box391 : List (Fin 32) := [3,8,12,15,19,26,28]
private noncomputable def box392 : List (Fin 32) := [3,8,11,15,20,26,28]
private noncomputable def box393 : List (Fin 32) := [4,8,11,14,19,26,28]
private noncomputable def box394 : List (Fin 32) := [3,7,11,14,20,24,30]
private noncomputable def box395 : List (Fin 32) := [2,5,13,15,24,26,30]
private noncomputable def box396 : List (Fin 32) := [4,7,13,15,23,24,27]
private noncomputable def box397 : List (Fin 32) := [5,9,13,16,19,23,26]
private noncomputable def box398 : List (Fin 32) := [4,7,14,16,19,23,28]
private noncomputable def leaf82 : SignCertificate.Tree 32 := .leaf [(64,box378),(448,box377),(96,box379),(64,box380),(64,box381),(32,box382),(128,box383),(32,box384),(160,box385),(96,box386),(64,box387),(160,box388),(64,box389),(192,box390),(32,box391),(96,box392),(32,box393),(64,box394),(32,box395),(32,box396),(32,box397),(64,box398)] [] 448
private theorem checked82 : leaf82.checkCount tally 6 736281 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 31 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box399 : List (Fin 32) := [1,6,12,16,22,23,26]
private noncomputable def pos83 := box399 :: pos81
private noncomputable def neg83 := box399 :: neg70
private noncomputable def mask83 := fullMask 1 box399 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box399 ||| a) eq81
private noncomputable def box400 : List (Fin 32) := [2,8,13,18,19,23,30]
private noncomputable def box401 : List (Fin 32) := [5,9,11,14,20,21,29]
private noncomputable def box402 : List (Fin 32) := [4,7,9,13,21,25,30]
private noncomputable def box403 : List (Fin 32) := [5,8,9,14,18,24,30]
private noncomputable def box404 : List (Fin 32) := [3,9,10,17,18,25,29]
private noncomputable def box405 : List (Fin 32) := [2,5,11,18,24,25,30]
private noncomputable def box406 : List (Fin 32) := [4,5,11,15,20,25,30]
private noncomputable def box407 : List (Fin 32) := [2,8,10,17,19,26,30]
private noncomputable def box408 : List (Fin 32) := [2,11,13,18,19,25,28]
private noncomputable def box409 : List (Fin 32) := [2,4,14,19,21,27,30]
private noncomputable def box410 : List (Fin 32) := [4,8,10,14,21,25,28]
private noncomputable def box411 : List (Fin 32) := [4,7,10,15,19,25,29]
private noncomputable def box412 : List (Fin 32) := [5,7,10,14,19,24,29]
private noncomputable def box413 : List (Fin 32) := [3,7,10,18,20,24,29]
private noncomputable def box414 : List (Fin 32) := [4,7,11,17,21,25,27]
private noncomputable def leaf84 : SignCertificate.Tree 32 := .leaf [(32,box400),(640,box232),(3424,box399),(1280,box401),(672,box402),(192,box403),(320,box404),(2048,box291),(160,box405),(448,box406),(608,box407),(608,box408),(544,box409),(32,box410),(192,box411),(608,box412),(288,box413),(160,box414),(32,box394)] [] 2688
private theorem checked84 : leaf84.checkCount tally 6 736281 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 31 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box415 : List (Fin 32) := [1,5,13,14,19,25,29]
private noncomputable def pos85 := box415 :: pos83
private noncomputable def neg85 := box415 :: neg70
private noncomputable def mask85 := fullMask 1 box415 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box415 ||| a) eq83
private noncomputable def box416 : List (Fin 32) := [4,7,10,16,21,24,28]
private noncomputable def box417 : List (Fin 32) := [4,9,12,18,20,23,26]
private noncomputable def box418 : List (Fin 32) := [3,8,11,19,22,24,27]
private noncomputable def box419 : List (Fin 32) := [3,9,11,18,21,24,27]
private noncomputable def box420 : List (Fin 32) := [2,6,11,15,22,26,30]
private noncomputable def box421 : List (Fin 32) := [2,6,10,16,21,27,30]
private noncomputable def box422 : List (Fin 32) := [6,8,11,16,19,22,27]
private noncomputable def box423 : List (Fin 32) := [2,6,12,17,22,24,30]
private noncomputable def box424 : List (Fin 32) := [2,7,9,16,21,27,30]
private noncomputable def box425 : List (Fin 32) := [4,9,11,17,21,24,26]
private noncomputable def box426 : List (Fin 32) := [6,7,11,16,21,23,27]
private noncomputable def box427 : List (Fin 32) := [2,6,11,19,22,24,30]
private noncomputable def box428 : List (Fin 32) := [3,8,10,17,22,24,28]
private noncomputable def box429 : List (Fin 32) := [3,7,14,17,22,24,27]
private noncomputable def leaf86 : SignCertificate.Tree 32 := .leaf [(288,box291),(128,box416),(448,box415),(256,box417),(64,box418),(32,box419),(160,box290),(128,box420),(128,box421),(64,box422),(32,box423),(96,box424),(64,box425),(32,box426),(64,box427),(32,box428),(32,box429)] [] 448
private theorem checked86 : leaf86.checkCount tally 6 736281 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 31 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box430 : List (Fin 32) := [3,5,9,13,18,21,28]
private noncomputable def pos87 := box430 :: pos85
private noncomputable def neg87 := box430 :: neg70
private noncomputable def mask87 := fullMask 1 box430 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box430 ||| a) eq85
private noncomputable def box431 : List (Fin 32) := [2,7,12,15,22,26,29]
private noncomputable def box432 : List (Fin 32) := [1,6,15,19,22,26,30]
private noncomputable def box433 : List (Fin 32) := [2,6,11,17,23,24,30]
private noncomputable def box434 : List (Fin 32) := [2,6,11,16,22,25,30]
private noncomputable def box435 : List (Fin 32) := [6,8,11,15,17,24,27]
private noncomputable def box436 : List (Fin 32) := [1,8,14,16,22,26,30]
private noncomputable def box437 : List (Fin 32) := [2,8,15,16,25,26,27]
private noncomputable def box438 : List (Fin 32) := [4,8,11,17,20,25,26]
private noncomputable def box439 : List (Fin 32) := [1,11,15,17,22,25,29]
private noncomputable def box440 : List (Fin 32) := [2,7,15,16,20,25,29]
private noncomputable def box441 : List (Fin 32) := [1,6,15,23,24,26,29]
private noncomputable def box442 : List (Fin 32) := [1,7,11,17,24,27,30]
private noncomputable def box443 : List (Fin 32) := [4,7,11,15,23,24,27]
private noncomputable def box444 : List (Fin 32) := [2,6,13,17,22,25,29]
private noncomputable def box445 : List (Fin 32) := [4,8,12,16,18,24,27]
private noncomputable def box446 : List (Fin 32) := [2,11,14,16,23,24,27]
private noncomputable def box447 : List (Fin 32) := [2,11,14,19,20,24,27]
private noncomputable def box448 : List (Fin 32) := [2,8,13,19,23,25,27]
private noncomputable def leaf88 : SignCertificate.Tree 32 := .leaf [(96,box431),(832,box291),(8896,box430),(3296,box232),(3936,box290),(1344,box432),(1184,box433),(864,box434),(672,box435),(3680,box436),(32,box437),(1664,box438),(800,box439),(2336,box440),(1248,box441),(992,box442),(704,box443),(1920,box444),(736,box445),(416,box446),(768,box447),(448,box448)] [] 8064
private theorem checked88 : leaf88.checkCount tally 6 736281 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 31 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box449 : List (Fin 32) := [1,10,12,14,18,21,28]
private noncomputable def pos89 := box449 :: pos87
private noncomputable def neg89 := box449 :: neg70
private noncomputable def mask89 := fullMask 1 box449 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box449 ||| a) eq87
private noncomputable def box450 : List (Fin 32) := [3,5,9,17,22,25,30]
private noncomputable def box451 : List (Fin 32) := [2,6,8,18,23,26,30]
private noncomputable def box452 : List (Fin 32) := [2,6,9,16,22,26,30]
private noncomputable def box453 : List (Fin 32) := [4,7,11,16,20,24,27]
private noncomputable def box454 : List (Fin 32) := [4,8,9,19,22,24,27]
private noncomputable def box455 : List (Fin 32) := [4,6,11,18,21,25,27]
private noncomputable def box456 : List (Fin 32) := [2,6,11,18,23,25,29]
private noncomputable def box457 : List (Fin 32) := [2,5,12,19,24,25,29]
private noncomputable def box458 : List (Fin 32) := [5,7,13,15,20,24,26]
private noncomputable def box459 : List (Fin 32) := [5,7,13,19,21,23,25]
private noncomputable def leaf90 : SignCertificate.Tree 32 := .leaf [(224,box449),(160,box291),(64,box450),(32,box451),(128,box452),(96,box453),(32,box454),(32,box455),(32,box456),(32,box457),(64,box232),(64,box458),(64,box459)] [] 224
private theorem checked90 : leaf90.checkCount tally 6 736281 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 31 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box460 : List (Fin 32) := [5,8,11,13,16,22,24]
private noncomputable def pos91 := box460 :: pos89
private noncomputable def neg91 := box460 :: neg70
private noncomputable def mask91 := fullMask 1 box460 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box460 ||| a) eq89
private noncomputable def box461 : List (Fin 32) := [2,6,10,19,22,25,29]
private noncomputable def box462 : List (Fin 32) := [2,6,10,16,21,25,30]
private noncomputable def box463 : List (Fin 32) := [1,5,14,20,21,27,30]
private noncomputable def box464 : List (Fin 32) := [3,7,9,18,23,26,27]
private noncomputable def box465 : List (Fin 32) := [3,7,11,18,21,24,27]
private noncomputable def box466 : List (Fin 32) := [1,7,12,18,21,26,30]
private noncomputable def box467 : List (Fin 32) := [2,4,12,19,23,26,29]
private noncomputable def box468 : List (Fin 32) := [1,4,14,22,23,26,30]
private noncomputable def box469 : List (Fin 32) := [1,7,14,18,20,26,30]
private noncomputable def box470 : List (Fin 32) := [4,7,10,14,20,25,28]
private noncomputable def box471 : List (Fin 32) := [1,4,14,17,25,27,30]
private noncomputable def box472 : List (Fin 32) := [2,9,14,17,20,25,27]
private noncomputable def box473 : List (Fin 32) := [2,6,10,14,21,27,30]
private noncomputable def box474 : List (Fin 32) := [3,6,10,14,20,27,29]
private noncomputable def box475 : List (Fin 32) := [4,7,14,19,21,23,25]
private noncomputable def box476 : List (Fin 32) := [4,6,10,18,19,23,29]
private noncomputable def box477 : List (Fin 32) := [4,6,14,16,19,25,27]
private noncomputable def box478 : List (Fin 32) := [4,7,12,18,20,23,26]
private noncomputable def box479 : List (Fin 32) := [4,6,14,18,20,25,26]
private noncomputable def box480 : List (Fin 32) := [3,6,13,15,21,25,28]
private noncomputable def box481 : List (Fin 32) := [3,6,15,19,20,24,27]
private noncomputable def box482 : List (Fin 32) := [4,6,11,16,21,25,27]
private noncomputable def box483 : List (Fin 32) := [1,6,13,19,25,26,29]
private noncomputable def box484 : List (Fin 32) := [1,7,15,19,21,27,29]
private noncomputable def leaf92 : SignCertificate.Tree 32 := .leaf [(11616,box461),(384,box462),(5504,box463),(3808,box232),(22624,box291),(32,box464),(800,box465),(25408,box460),(11808,box466),(6880,box467),(416,box468),(2560,box469),(3072,box470),(3008,box471),(4800,box472),(2752,box473),(2016,box474),(1376,box475),(2784,box476),(416,box477),(3936,box478),(512,box479),(736,box480),(224,box481),(224,box482),(288,box483),(2848,box484)] [] 26432
private theorem checked92 : leaf92.checkCount tally 6 736281 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 31 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box485 : List (Fin 32) := [2,4,12,17,21,26,29]
private noncomputable def box486 : List (Fin 32) := [2,4,11,16,22,27,29]
private noncomputable def box487 : List (Fin 32) := [1,5,10,18,22,27,30]
private noncomputable def box488 : List (Fin 32) := [5,7,9,14,17,22,30]
private noncomputable def box489 : List (Fin 32) := [6,8,9,14,19,24,27]
private noncomputable def box490 : List (Fin 32) := [3,6,12,16,20,23,28]
private noncomputable def box491 : List (Fin 32) := [3,6,11,16,20,24,28]
private noncomputable def box492 : List (Fin 32) := [3,6,13,15,19,24,28]
private noncomputable def box493 : List (Fin 32) := [1,4,15,18,24,26,29]
private noncomputable def box494 : List (Fin 32) := [1,7,9,19,23,25,30]
private noncomputable def box495 : List (Fin 32) := [1,8,13,17,20,24,30]
private noncomputable def box496 : List (Fin 32) := [2,8,14,15,20,26,27]
private noncomputable def box497 : List (Fin 32) := [3,7,13,15,21,25,26]
private noncomputable def box498 : List (Fin 32) := [2,5,10,15,21,25,30]
private noncomputable def box499 : List (Fin 32) := [3,5,8,14,20,26,30]
private noncomputable def box500 : List (Fin 32) := [1,9,14,16,21,25,29]
private noncomputable def box501 : List (Fin 32) := [1,9,14,19,22,24,28]
private noncomputable def box502 : List (Fin 32) := [2,6,9,16,21,26,29]
private noncomputable def box503 : List (Fin 32) := [1,8,14,17,22,26,28]
private noncomputable def box504 : List (Fin 32) := [4,11,13,15,19,22,25]
private noncomputable def box505 : List (Fin 32) := [4,5,10,13,20,26,29]
private noncomputable def box506 : List (Fin 32) := [5,6,9,16,20,25,27]
private noncomputable def leaf93 : SignCertificate.Tree 32 := .leaf [(320,box485),(128,box486),(192,box487),(512,box290),(32,box488),(192,box489),(96,box490),(160,box491),(96,box492),(32,box493),(64,box494),(96,box495),(32,box496),(32,box497),(160,box498),(128,box499),(128,box500),(96,box501),(32,box502),(64,box503),(160,box291),(160,box504),(32,box505),(128,box506)] [] 672
private theorem checked93 : leaf93.checkCount tally 6 736281 mask91 pos91 neg70 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 31 6 pos91 neg70 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf93 thresholdOK eq91 checked93
private theorem ok91 : SignCertificate.Excludes 31 6 pos89 neg70 := SignCertificate.splitExcludes box460 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 31 6 pos87 neg70 := SignCertificate.splitExcludes box449 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 31 6 pos85 neg70 := SignCertificate.splitExcludes box430 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 31 6 pos83 neg70 := SignCertificate.splitExcludes box415 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 31 6 pos81 neg70 := SignCertificate.splitExcludes box399 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 31 6 pos79 neg70 := SignCertificate.splitExcludes box377 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 31 6 pos77 neg70 := SignCertificate.splitExcludes box359 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 31 6 pos75 neg70 := SignCertificate.splitExcludes box344 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 31 6 pos73 neg70 := SignCertificate.splitExcludes box329 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 31 6 pos71 neg70 := SignCertificate.splitExcludes box309 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 31 6 pos67 neg70 := SignCertificate.splitExcludes box292 (by decide) ok73 ok72
private noncomputable def box507 : List (Fin 32) := [1,8,13,16,19,21,24]
private noncomputable def pos94 := box507 :: pos70
private noncomputable def neg94 := box507 :: neg69
private noncomputable def mask94 := fullMask 1 box507 ||| mask70
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box507 ||| a) eq70
private noncomputable def box508 : List (Fin 32) := [2,6,11,17,23,25,30]
private noncomputable def box509 : List (Fin 32) := [5,7,11,15,18,26,28]
private noncomputable def box510 : List (Fin 32) := [3,6,11,15,22,26,29]
private noncomputable def box511 : List (Fin 32) := [2,6,11,18,23,27,29]
private noncomputable def box512 : List (Fin 32) := [4,6,9,15,23,26,29]
private noncomputable def box513 : List (Fin 32) := [3,5,9,14,25,28,30]
private noncomputable def box514 : List (Fin 32) := [2,5,14,17,23,28,29]
private noncomputable def box515 : List (Fin 32) := [4,7,9,15,20,26,29]
private noncomputable def box516 : List (Fin 32) := [3,6,13,17,22,25,28]
private noncomputable def box517 : List (Fin 32) := [2,5,11,17,22,27,30]
private noncomputable def box518 : List (Fin 32) := [2,7,14,17,18,26,30]
private noncomputable def leaf95 : SignCertificate.Tree 32 := .leaf [(128,box232),(256,box507),(32,box508),(32,box509),(64,box510),(32,box511),(32,box512),(96,box513),(32,box514),(96,box290),(64,box515),(64,box516),(64,box517),(32,box518)] [] 224
private theorem checked95 : leaf95.checkCount tally 6 736281 mask70 pos70 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 31 6 pos70 neg94 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf95 thresholdOK eq70 checked95
private noncomputable def box519 : List (Fin 32) := [2,4,6,11,20,25,29]
private noncomputable def pos96 := box519 :: pos94
private noncomputable def neg96 := box519 :: neg69
private noncomputable def mask96 := fullMask 1 box519 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box519 ||| a) eq94
private noncomputable def box520 : List (Fin 32) := [3,7,16,19,21,24,27]
private noncomputable def box521 : List (Fin 32) := [1,9,14,16,22,26,30]
private noncomputable def box522 : List (Fin 32) := [1,9,13,17,21,27,30]
private noncomputable def box523 : List (Fin 32) := [1,12,15,20,23,26,28]
private noncomputable def box524 : List (Fin 32) := [3,11,13,16,21,22,28]
private noncomputable def box525 : List (Fin 32) := [3,9,13,17,19,23,28]
private noncomputable def box526 : List (Fin 32) := [5,8,12,15,17,24,28]
private noncomputable def box527 : List (Fin 32) := [1,5,15,19,24,27,30]
private noncomputable def box528 : List (Fin 32) := [5,8,13,17,19,22,27]
private noncomputable def box529 : List (Fin 32) := [3,8,15,18,20,24,27]
private noncomputable def box530 : List (Fin 32) := [3,7,13,16,19,26,28]
private noncomputable def leaf97 : SignCertificate.Tree 32 := .leaf [(32,box232),(32,box520),(256,box519),(192,box290),(128,box521),(32,box522),(32,box523),(32,box524),(64,box525),(64,box526),(32,box527),(64,box528),(32,box529),(32,box530)] [] 224
private theorem checked97 : leaf97.checkCount tally 6 736281 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 31 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box531 : List (Fin 32) := [1,4,9,19,21,22,28]
private noncomputable def pos98 := box531 :: pos96
private noncomputable def neg98 := box531 :: neg69
private noncomputable def mask98 := fullMask 1 box531 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box531 ||| a) eq96
private noncomputable def box532 : List (Fin 32) := [2,5,10,16,24,27,30]
private noncomputable def box533 : List (Fin 32) := [2,5,13,17,24,27,29]
private noncomputable def box534 : List (Fin 32) := [2,11,13,15,17,26,30]
private noncomputable def box535 : List (Fin 32) := [5,8,13,16,17,25,27]
private noncomputable def box536 : List (Fin 32) := [6,8,11,14,16,25,29]
private noncomputable def box537 : List (Fin 32) := [3,6,10,14,20,26,30]
private noncomputable def box538 : List (Fin 32) := [3,8,13,16,20,26,27]
private noncomputable def box539 : List (Fin 32) := [3,8,13,17,20,25,27]
private noncomputable def box540 : List (Fin 32) := [3,6,14,16,20,24,29]
private noncomputable def leaf99 : SignCertificate.Tree 32 := .leaf [(448,box290),(448,box531),(32,box532),(160,box533),(64,box534),(64,box535),(192,box536),(192,box395),(160,box537),(32,box538),(160,box539),(96,box540)] [] 448
private theorem checked99 : leaf99.checkCount tally 6 736281 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 31 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box541 : List (Fin 32) := [3,7,11,13,16,21,22]
private noncomputable def pos100 := box541 :: pos98
private noncomputable def neg100 := box541 :: neg69
private noncomputable def mask100 : Nat := unionDigits% 32 1 1 mask61 [2,6,11,14,17,21,23] [1,5,8,17,21,24,26] [3,5,7,13,16,21,26] [0,3,8,15,17,28,31] [1,8,13,16,19,21,24] [2,4,6,11,20,25,29] [1,4,9,19,21,22,28] [3,7,11,13,16,21,22]
private theorem cached100 : fullMask 1 box541 ||| mask98 = mask100 := by decide +kernel
private theorem eq100 : fullUnion 1 pos100 = mask100 := (congrArg (fun a => fullMask 1 box541 ||| a) eq98).trans cached100
private noncomputable def box542 : List (Fin 32) := [1,6,16,19,24,28,29]
private noncomputable def box543 : List (Fin 32) := [2,6,9,17,24,26,30]
private noncomputable def box544 : List (Fin 32) := [2,5,9,19,24,27,30]
private noncomputable def box545 : List (Fin 32) := [2,9,15,18,19,26,28]
private noncomputable def box546 : List (Fin 32) := [1,8,15,18,24,26,29]
private noncomputable def box547 : List (Fin 32) := [1,6,14,15,25,29,30]
private noncomputable def leaf101 : SignCertificate.Tree 32 := .leaf [(224,box232),(352,box541),(96,box542),(96,box543),(96,box544),(32,box545),(96,box546),(32,box547)] [] 224
private theorem checked101 : leaf101.checkCount tally 6 736281 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 31 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box548 : List (Fin 32) := [2,6,11,14,17,21,27]
private noncomputable def pos102 := box548 :: pos100
private noncomputable def neg102 := box548 :: neg69
private noncomputable def mask102 := fullMask 1 box548 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box548 ||| a) eq100
private noncomputable def box549 : List (Fin 32) := [3,5,13,15,22,26,29]
private noncomputable def box550 : List (Fin 32) := [4,8,9,17,19,24,29]
private noncomputable def box551 : List (Fin 32) := [3,9,13,19,22,24,26]
private noncomputable def box552 : List (Fin 32) := [5,8,9,16,20,24,28]
private noncomputable def box553 : List (Fin 32) := [4,8,9,15,19,25,29]
private noncomputable def box554 : List (Fin 32) := [3,7,9,15,20,25,30]
private noncomputable def box555 : List (Fin 32) := [3,8,9,15,19,25,30]
private noncomputable def box556 : List (Fin 32) := [4,5,9,20,22,26,29]
private noncomputable def box557 : List (Fin 32) := [1,5,15,19,24,26,30]
private noncomputable def box558 : List (Fin 32) := [1,8,15,21,23,25,29]
private noncomputable def box559 : List (Fin 32) := [3,5,12,16,23,25,29]
private noncomputable def box560 : List (Fin 32) := [1,7,13,16,24,26,30]
private noncomputable def box561 : List (Fin 32) := [1,8,13,17,23,25,30]
private noncomputable def leaf103 : SignCertificate.Tree 32 := .leaf [(96,box290),(32,box549),(288,box548),(32,box550),(32,box551),(32,box552),(32,box553),(32,box554),(32,box555),(128,box232),(32,box556),(96,box557),(64,box558),(32,box559),(32,box560),(32,box561)] [] 224
private theorem checked103 : leaf103.checkCount tally 6 736281 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 31 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box562 : List (Fin 32) := [2,4,7,9,16,26,30]
private noncomputable def pos104 := box562 :: pos102
private noncomputable def neg104 := box562 :: neg69
private noncomputable def mask104 := fullMask 1 box562 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box562 ||| a) eq102
private noncomputable def box563 : List (Fin 32) := [3,8,12,16,20,24,28]
private noncomputable def box564 : List (Fin 32) := [1,6,13,17,22,27,30]
private noncomputable def box565 : List (Fin 32) := [4,7,14,19,20,24,26]
private noncomputable def box566 : List (Fin 32) := [5,10,13,17,19,23,25]
private noncomputable def box567 : List (Fin 32) := [1,11,15,19,23,25,28]
private noncomputable def box568 : List (Fin 32) := [1,9,14,18,23,25,29]
private noncomputable def box569 : List (Fin 32) := [1,11,14,19,21,25,29]
private noncomputable def box570 : List (Fin 32) := [3,6,16,17,20,23,29]
private noncomputable def box571 : List (Fin 32) := [5,8,13,15,18,23,27]
private noncomputable def box572 : List (Fin 32) := [2,12,15,16,20,24,28]
private noncomputable def box573 : List (Fin 32) := [2,9,13,18,21,24,28]
private noncomputable def box574 : List (Fin 32) := [6,12,14,18,20,22,24]
private noncomputable def box575 : List (Fin 32) := [5,8,14,15,19,22,27]
private noncomputable def box576 : List (Fin 32) := [3,6,13,17,22,24,28]
private noncomputable def box577 : List (Fin 32) := [3,6,15,17,21,24,28]
private noncomputable def leaf105 : SignCertificate.Tree 32 := .leaf [(128,box563),(1696,box562),(96,box564),(896,box232),(64,box565),(128,box566),(96,box567),(32,box568),(1568,box569),(192,box570),(416,box571),(896,box290),(32,box572),(64,box573),(32,box574),(384,box575),(1312,box576),(160,box577)] [] 1792
private theorem checked105 : leaf105.checkCount tally 6 736281 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 31 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box578 : List (Fin 32) := [1,2,4,21,26,27,30]
private noncomputable def pos106 := box578 :: pos104
private noncomputable def neg106 := box578 :: neg69
private noncomputable def mask106 := fullMask 1 box578 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box578 ||| a) eq104
private noncomputable def box579 : List (Fin 32) := [6,10,13,15,20,22,25]
private noncomputable def box580 : List (Fin 32) := [5,8,14,15,17,22,28]
private noncomputable def box581 : List (Fin 32) := [5,9,13,16,17,20,29]
private noncomputable def box582 : List (Fin 32) := [3,8,10,15,20,24,29]
private noncomputable def box583 : List (Fin 32) := [3,5,12,16,22,25,29]
private noncomputable def box584 : List (Fin 32) := [6,9,13,17,19,22,25]
private noncomputable def box585 : List (Fin 32) := [6,9,12,16,19,23,25]
private noncomputable def box586 : List (Fin 32) := [5,6,11,15,20,24,28]
private noncomputable def box587 : List (Fin 32) := [3,9,11,14,19,24,29]
private noncomputable def box588 : List (Fin 32) := [3,8,12,15,19,25,28]
private noncomputable def leaf107 : SignCertificate.Tree 32 := .leaf [(224,box578),(224,box290),(32,box579),(96,box580),(64,box581),(64,box582),(32,box583),(64,box584),(32,box585),(64,box586),(64,box587),(64,box588)] [] 224
private theorem checked107 : leaf107.checkCount tally 6 736281 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 31 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box589 : List (Fin 32) := [5,7,9,13,15,18,25]
private noncomputable def pos108 := box589 :: pos106
private noncomputable def neg108 := box589 :: neg69
private noncomputable def mask108 := fullMask 1 box589 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box589 ||| a) eq106
private noncomputable def box590 : List (Fin 32) := [3,6,11,16,21,24,29]
private noncomputable def box591 : List (Fin 32) := [3,5,11,19,22,24,29]
private noncomputable def box592 : List (Fin 32) := [1,9,15,19,22,26,28]
private noncomputable def box593 : List (Fin 32) := [1,10,14,19,22,24,29]
private noncomputable def box594 : List (Fin 32) := [1,8,16,21,23,24,29]
private noncomputable def box595 : List (Fin 32) := [1,8,14,19,22,25,29]
private noncomputable def box596 : List (Fin 32) := [2,4,11,17,22,28,30]
private noncomputable def box597 : List (Fin 32) := [1,8,11,18,21,26,30]
private noncomputable def box598 : List (Fin 32) := [2,8,11,16,19,24,30]
private noncomputable def box599 : List (Fin 32) := [3,7,11,19,21,23,28]
private noncomputable def box600 : List (Fin 32) := [3,8,12,17,19,23,28]
private noncomputable def box601 : List (Fin 32) := [2,6,14,17,22,26,28]
private noncomputable def box602 : List (Fin 32) := [1,3,17,20,26,29,30]
private noncomputable def box603 : List (Fin 32) := [2,3,16,21,23,27,30]
private noncomputable def box604 : List (Fin 32) := [2,8,11,17,20,23,30]
private noncomputable def box605 : List (Fin 32) := [1,8,14,17,23,24,30]
private noncomputable def box606 : List (Fin 32) := [1,7,14,20,22,24,30]
private noncomputable def box607 : List (Fin 32) := [3,7,11,17,19,23,29]
private noncomputable def box608 : List (Fin 32) := [1,6,16,19,23,26,29]
private noncomputable def leaf109 : SignCertificate.Tree 32 := .leaf [(1088,box232),(992,box589),(448,box590),(128,box591),(128,box592),(32,box593),(32,box594),(32,box290),(256,box595),(32,box596),(160,box597),(160,box598),(32,box599),(128,box600),(512,box601),(32,box602),(320,box603),(96,box604),(288,box605),(32,box606),(32,box607),(160,box608)] [] 1120
private theorem checked109 : leaf109.checkCount tally 6 736281 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 31 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box609 : List (Fin 32) := [1,5,13,19,21,24,28]
private noncomputable def pos110 := box609 :: pos108
private noncomputable def neg110 := box609 :: neg69
private noncomputable def mask110 := fullMask 1 box609 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box609 ||| a) eq108
private noncomputable def box610 : List (Fin 32) := [3,4,11,16,23,27,29]
private noncomputable def box611 : List (Fin 32) := [3,5,9,14,21,26,30]
private noncomputable def box612 : List (Fin 32) := [3,4,9,19,22,26,30]
private noncomputable def box613 : List (Fin 32) := [4,9,13,15,16,22,29]
private noncomputable def box614 : List (Fin 32) := [4,9,12,16,18,22,27]
private noncomputable def box615 : List (Fin 32) := [3,8,11,16,20,25,27]
private noncomputable def box616 : List (Fin 32) := [3,6,8,15,20,26,30]
private noncomputable def box617 : List (Fin 32) := [2,8,11,15,20,25,29]
private noncomputable def box618 : List (Fin 32) := [2,7,9,17,22,26,29]
private noncomputable def box619 : List (Fin 32) := [4,6,9,16,17,25,30]
private noncomputable def box620 : List (Fin 32) := [4,6,11,15,17,23,30]
private noncomputable def box621 : List (Fin 32) := [2,8,13,15,22,23,29]
private noncomputable def box622 : List (Fin 32) := [4,6,14,16,21,23,27]
private noncomputable def box623 : List (Fin 32) := [3,8,14,15,22,25,26]
private noncomputable def box624 : List (Fin 32) := [2,4,14,15,23,26,30]
private noncomputable def box625 : List (Fin 32) := [3,9,14,17,18,23,27]
private noncomputable def box626 : List (Fin 32) := [3,8,9,16,18,26,29]
private noncomputable def box627 : List (Fin 32) := [2,6,11,16,18,27,30]
private noncomputable def box628 : List (Fin 32) := [3,6,11,14,17,26,30]
private noncomputable def leaf111 : SignCertificate.Tree 32 := .leaf [(128,box610),(5472,box290),(128,box611),(352,box612),(8288,box609),(2816,box232),(1472,box613),(96,box614),(1536,box615),(1056,box616),(2528,box617),(2816,box618),(2400,box619),(160,box620),(992,box621),(608,box622),(1824,box623),(256,box624),(672,box625),(352,box626),(1696,box627),(2240,box628)] [] 8288
private theorem checked111 : leaf111.checkCount tally 6 736281 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 31 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box629 : List (Fin 32) := [3,5,9,15,21,25,29]
private noncomputable def pos112 := box629 :: pos110
private noncomputable def neg112 := box629 :: neg69
private noncomputable def mask112 := fullMask 1 box629 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box629 ||| a) eq110
private noncomputable def box630 : List (Fin 32) := [2,5,11,16,22,24,30]
private noncomputable def box631 : List (Fin 32) := [1,5,15,18,24,27,29]
private noncomputable def box632 : List (Fin 32) := [4,6,13,14,18,24,28]
private noncomputable def box633 : List (Fin 32) := [4,7,14,15,19,23,26]
private noncomputable def box634 : List (Fin 32) := [2,7,11,17,20,26,28]
private noncomputable def box635 : List (Fin 32) := [3,6,11,15,21,24,28]
private noncomputable def box636 : List (Fin 32) := [1,6,11,17,22,26,30]
private noncomputable def box637 : List (Fin 32) := [1,8,14,17,20,24,30]
private noncomputable def box638 : List (Fin 32) := [1,8,14,16,19,25,30]
private noncomputable def box639 : List (Fin 32) := [3,8,11,16,20,23,27]
private noncomputable def box640 : List (Fin 32) := [2,9,13,16,21,24,27]
private noncomputable def box641 : List (Fin 32) := [2,5,9,17,23,27,29]
private noncomputable def box642 : List (Fin 32) := [2,8,12,15,22,24,28]
private noncomputable def box643 : List (Fin 32) := [4,8,9,15,20,22,28]
private noncomputable def box644 : List (Fin 32) := [5,6,11,15,19,24,27]
private noncomputable def box645 : List (Fin 32) := [3,6,12,16,19,24,28]
private noncomputable def box646 : List (Fin 32) := [4,8,13,15,19,22,26]
private noncomputable def box647 : List (Fin 32) := [2,6,13,17,19,25,29]
private noncomputable def box648 : List (Fin 32) := [4,8,11,14,17,23,28]
private noncomputable def box649 : List (Fin 32) := [2,8,12,16,21,24,28]
private noncomputable def box650 : List (Fin 32) := [4,7,9,14,19,24,28]
private noncomputable def box651 : List (Fin 32) := [2,8,11,16,20,23,29]
private noncomputable def box652 : List (Fin 32) := [3,7,14,16,19,23,27]
private noncomputable def box653 : List (Fin 32) := [2,5,14,18,22,26,28]
private noncomputable def box654 : List (Fin 32) := [1,5,14,18,21,27,30]
private noncomputable def box655 : List (Fin 32) := [1,5,13,17,23,26,30]
private noncomputable def leaf113 : SignCertificate.Tree 32 := .leaf [(3712,box630),(3712,box631),(38560,box232),(12192,box632),(49920,box290),(1152,box633),(54336,box629),(12608,box634),(1184,box635),(45440,box636),(9184,box637),(17408,box638),(11584,box639),(12640,box640),(1472,box641),(7680,box642),(4320,box643),(640,box644),(12288,box645),(15456,box646),(16736,box647),(1088,box648),(9536,box649),(15712,box650),(12224,box651),(9088,box652),(11872,box653),(10784,box654),(1952,box655)] [] 88480
private theorem checked113 : leaf113.checkCount tally 6 736281 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 31 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box656 : List (Fin 32) := [1,5,6,11,24,28,29]
private noncomputable def box657 : List (Fin 32) := [1,4,17,19,22,23,28]
private noncomputable def box658 : List (Fin 32) := [0,6,7,10,19,28,31]
private noncomputable def box659 : List (Fin 32) := [0,6,7,15,24,28,29]
private noncomputable def box660 : List (Fin 32) := [7,9,11,12,14,18,23]
private noncomputable def box661 : List (Fin 32) := [2,3,13,15,17,22,30]
private noncomputable def box662 : List (Fin 32) := [2,3,15,19,20,24,27]
private noncomputable def box663 : List (Fin 32) := [1,3,11,17,25,26,27]
private noncomputable def box664 : List (Fin 32) := [2,3,13,18,22,25,26]
private noncomputable def leaf114 : SignCertificate.Tree 32 := .leaf [(832,box656),(1152,box657),(2816,box658),(768,box659),(2080,box660),(4352,box661),(1984,box662),(1600,box663),(800,box664)] [] 3584
private theorem checked114 : leaf114.checkCount tally 6 736281 mask112 pos112 neg69 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 31 6 pos112 neg69 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf114 thresholdOK eq112 checked114
private theorem ok112 : SignCertificate.Excludes 31 6 pos110 neg69 := SignCertificate.splitExcludes box629 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 31 6 pos108 neg69 := SignCertificate.splitExcludes box609 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 31 6 pos106 neg69 := SignCertificate.splitExcludes box589 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 31 6 pos104 neg69 := SignCertificate.splitExcludes box578 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 31 6 pos102 neg69 := SignCertificate.splitExcludes box562 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 31 6 pos100 neg69 := SignCertificate.splitExcludes box548 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 31 6 pos98 neg69 := SignCertificate.splitExcludes box541 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 31 6 pos96 neg69 := SignCertificate.splitExcludes box531 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 31 6 pos94 neg69 := SignCertificate.splitExcludes box519 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 31 6 pos70 neg69 := SignCertificate.splitExcludes box507 (by decide) ok96 ok95
private theorem ok70 : SignCertificate.Excludes 31 6 pos67 neg69 := SignCertificate.splitExcludes box291 (by decide) ok94 ok71
private noncomputable def box665 : List (Fin 32) := [1,3,6,9,18,28,30]
private noncomputable def pos115 := box665 :: pos69
private noncomputable def neg115 := box665 :: neg56
private noncomputable def mask115 := fullMask 1 box665 ||| mask69
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box665 ||| a) eq69
private noncomputable def box666 : List (Fin 32) := [2,10,12,19,22,23,29]
private noncomputable def box667 : List (Fin 32) := [7,10,13,17,21,22,25]
private noncomputable def box668 : List (Fin 32) := [6,13,15,16,20,22,25]
private noncomputable def box669 : List (Fin 32) := [7,8,13,17,21,22,26]
private noncomputable def box670 : List (Fin 32) := [5,10,13,15,19,24,26]
private noncomputable def box671 : List (Fin 32) := [5,11,14,15,19,23,26]
private noncomputable def box672 : List (Fin 32) := [5,8,16,18,22,24,25]
private noncomputable def box673 : List (Fin 32) := [2,11,15,16,19,24,29]
private noncomputable def box674 : List (Fin 32) := [2,7,14,17,23,24,29]
private noncomputable def box675 : List (Fin 32) := [2,8,13,17,22,24,29]
private noncomputable def box676 : List (Fin 32) := [5,8,14,16,21,23,26]
private noncomputable def box677 : List (Fin 32) := [2,8,11,19,21,25,29]
private noncomputable def leaf116 : SignCertificate.Tree 32 := .leaf [(32,box666),(896,box665),(896,box232),(160,box667),(192,box668),(160,box669),(256,box670),(160,box671),(160,box672),(224,box673),(384,box674),(192,box675),(320,box676),(64,box677)] [] 896
private theorem checked116 : leaf116.checkCount tally 6 736281 mask69 pos69 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 31 6 pos69 neg115 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf116 thresholdOK eq69 checked116
private noncomputable def box678 : List (Fin 32) := [1,8,11,14,17,23,26]
private noncomputable def pos117 := box678 :: pos115
private noncomputable def neg117 := box678 :: neg56
private noncomputable def mask117 := fullMask 1 box678 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box678 ||| a) eq115
private noncomputable def box679 : List (Fin 32) := [5,6,7,19,23,27,30]
private noncomputable def box680 : List (Fin 32) := [3,5,12,18,21,24,30]
private noncomputable def box681 : List (Fin 32) := [2,5,13,18,22,25,30]
private noncomputable def box682 : List (Fin 32) := [5,6,9,18,22,24,29]
private noncomputable def box683 : List (Fin 32) := [5,7,12,15,19,22,29]
private noncomputable def box684 : List (Fin 32) := [3,7,9,16,22,24,30]
private noncomputable def box685 : List (Fin 32) := [6,7,14,15,19,22,28]
private noncomputable def box686 : List (Fin 32) := [3,7,13,15,21,25,28]
private noncomputable def box687 : List (Fin 32) := [4,7,9,16,21,27,28]
private noncomputable def box688 : List (Fin 32) := [3,5,14,17,19,25,30]
private noncomputable def box689 : List (Fin 32) := [3,5,9,19,21,27,30]
private noncomputable def box690 : List (Fin 32) := [2,5,14,16,24,28,29]
private noncomputable def box691 : List (Fin 32) := [5,7,13,16,18,23,28]
private noncomputable def box692 : List (Fin 32) := [3,6,9,16,21,26,30]
private noncomputable def box693 : List (Fin 32) := [3,6,9,17,22,27,29]
private noncomputable def leaf118 : SignCertificate.Tree 32 := .leaf [(608,box679),(10752,box232),(12896,box678),(928,box680),(2176,box681),(6304,box367),(672,box682),(2080,box683),(4064,box684),(192,box685),(1216,box686),(384,box687),(1056,box688),(512,box689),(128,box690),(2208,box691),(1408,box692),(1568,box693)] [] 10752
private theorem checked118 : leaf118.checkCount tally 6 736281 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 31 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box694 : List (Fin 32) := [3,7,9,13,15,19,26]
private noncomputable def pos119 := box694 :: pos117
private noncomputable def neg119 := box694 :: neg56
private noncomputable def mask119 := fullMask 1 box694 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box694 ||| a) eq117
private noncomputable def box695 : List (Fin 32) := [1,6,16,21,24,27,29]
private noncomputable def box696 : List (Fin 32) := [2,5,13,17,22,25,30]
private noncomputable def box697 : List (Fin 32) := [2,6,11,19,23,24,30]
private noncomputable def box698 : List (Fin 32) := [1,8,17,18,22,25,30]
private noncomputable def box699 : List (Fin 32) := [2,7,11,18,22,25,29]
private noncomputable def box700 : List (Fin 32) := [2,6,16,18,23,24,29]
private noncomputable def box701 : List (Fin 32) := [1,5,14,19,23,28,30]
private noncomputable def box702 : List (Fin 32) := [1,10,14,20,23,25,29]
private noncomputable def box703 : List (Fin 32) := [5,6,11,15,22,24,28]
private noncomputable def leaf120 : SignCertificate.Tree 32 := .leaf [(64,box695),(224,box232),(320,box694),(64,box696),(32,box697),(96,box698),(32,box699),(96,box700),(32,box701),(32,box702),(32,box703)] [] 224
private theorem checked120 : leaf120.checkCount tally 6 736281 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 31 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box704 : List (Fin 32) := [2,6,9,13,16,22,28]
private noncomputable def pos121 := box704 :: pos119
private noncomputable def neg121 := box704 :: neg56
private noncomputable def mask121 : Nat := unionDigits% 32 1 1 mask61 [2,6,11,14,17,21,23] [1,5,8,17,21,24,26] [3,5,7,13,16,21,26] [0,7,10,12,18,23,31] [1,3,6,9,18,28,30] [1,8,11,14,17,23,26] [3,7,9,13,15,19,26] [2,6,9,13,16,22,28]
private theorem cached121 : fullMask 1 box704 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box704 ||| a) eq119).trans cached121
private noncomputable def box705 : List (Fin 32) := [3,7,8,18,24,26,29]
private noncomputable def box706 : List (Fin 32) := [1,6,18,20,23,25,30]
private noncomputable def box707 : List (Fin 32) := [3,5,15,17,19,24,30]
private noncomputable def box708 : List (Fin 32) := [5,8,14,16,19,24,26]
private noncomputable def box709 : List (Fin 32) := [5,8,15,20,21,23,25]
private noncomputable def box710 : List (Fin 32) := [5,8,11,18,21,24,26]
private noncomputable def box711 : List (Fin 32) := [1,7,15,20,23,26,29]
private noncomputable def box712 : List (Fin 32) := [1,11,14,19,21,26,29]
private noncomputable def box713 : List (Fin 32) := [1,8,14,17,24,25,30]
private noncomputable def leaf122 : SignCertificate.Tree 32 := .leaf [(32,box705),(128,box706),(672,box232),(1024,box704),(288,box707),(160,box708),(32,box709),(192,box710),(160,box711),(128,box712),(256,box713)] [] 672
private theorem checked122 : leaf122.checkCount tally 6 736281 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 31 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box714 : List (Fin 32) := [1,3,11,15,22,24,28]
private noncomputable def pos123 := box714 :: pos121
private noncomputable def neg123 := box714 :: neg56
private noncomputable def mask123 := fullMask 1 box714 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box714 ||| a) eq121
private noncomputable def box715 : List (Fin 32) := [2,8,13,16,18,25,30]
private noncomputable def box716 : List (Fin 32) := [5,9,14,15,19,23,26]
private noncomputable def box717 : List (Fin 32) := [4,8,13,17,18,21,29]
private noncomputable def box718 : List (Fin 32) := [5,6,8,17,21,26,29]
private noncomputable def box719 : List (Fin 32) := [6,7,9,14,19,25,29]
private noncomputable def box720 : List (Fin 32) := [2,9,13,17,21,23,29]
private noncomputable def box721 : List (Fin 32) := [4,7,9,17,19,23,30]
private noncomputable def box722 : List (Fin 32) := [6,7,12,18,21,23,26]
private noncomputable def box723 : List (Fin 32) := [5,7,14,18,20,23,26]
private noncomputable def box724 : List (Fin 32) := [6,7,14,16,19,25,26]
private noncomputable def box725 : List (Fin 32) := [2,6,14,16,21,26,29]
private noncomputable def leaf124 : SignCertificate.Tree 32 := .leaf [(128,box715),(224,box232),(32,box716),(224,box714),(32,box717),(32,box718),(64,box719),(32,box720),(96,box721),(32,box722),(32,box723),(32,box724),(64,box725)] [] 224
private theorem checked124 : leaf124.checkCount tally 6 736281 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 31 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box726 : List (Fin 32) := [3,5,8,14,18,23,26]
private noncomputable def pos125 := box726 :: pos123
private noncomputable def neg125 := box726 :: neg56
private noncomputable def mask125 := fullMask 1 box726 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box726 ||| a) eq123
private noncomputable def box727 : List (Fin 32) := [2,8,15,16,20,24,29]
private noncomputable def box728 : List (Fin 32) := [1,6,14,18,21,28,30]
private noncomputable def box729 : List (Fin 32) := [1,9,11,17,22,27,30]
private noncomputable def box730 : List (Fin 32) := [2,6,14,17,19,25,30]
private noncomputable def box731 : List (Fin 32) := [2,7,14,16,19,24,30]
private noncomputable def box732 : List (Fin 32) := [2,7,11,15,21,25,30]
private noncomputable def box733 : List (Fin 32) := [2,7,11,17,22,25,29]
private noncomputable def box734 : List (Fin 32) := [1,11,13,19,22,25,29]
private noncomputable def box735 : List (Fin 32) := [7,9,13,15,17,21,28]
private noncomputable def box736 : List (Fin 32) := [1,7,12,16,22,28,30]
private noncomputable def box737 : List (Fin 32) := [2,9,13,16,20,24,29]
private noncomputable def box738 : List (Fin 32) := [1,13,14,17,21,24,30]
private noncomputable def box739 : List (Fin 32) := [1,9,12,17,23,25,30]
private noncomputable def leaf126 : SignCertificate.Tree 32 := .leaf [(192,box727),(128,box728),(896,box232),(1248,box726),(96,box729),(64,box730),(64,box731),(160,box732),(352,box733),(288,box734),(160,box735),(160,box736),(64,box737),(192,box738),(32,box739)] [] 896
private theorem checked126 : leaf126.checkCount tally 6 736281 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 31 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box740 : List (Fin 32) := [3,5,8,11,15,19,30]
private noncomputable def pos127 := box740 :: pos125
private noncomputable def neg127 := box740 :: neg56
private noncomputable def mask127 := fullMask 1 box740 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box740 ||| a) eq125
private noncomputable def box741 : List (Fin 32) := [1,13,18,21,22,24,28]
private noncomputable def box742 : List (Fin 32) := [1,6,15,21,23,26,29]
private noncomputable def box743 : List (Fin 32) := [1,7,16,17,24,26,29]
private noncomputable def box744 : List (Fin 32) := [1,7,13,18,25,26,29]
private noncomputable def box745 : List (Fin 32) := [2,9,13,16,23,24,28]
private noncomputable def box746 : List (Fin 32) := [2,7,14,17,22,25,28]
private noncomputable def box747 : List (Fin 32) := [2,6,14,18,24,25,28]
private noncomputable def box748 : List (Fin 32) := [1,9,14,18,21,26,29]
private noncomputable def box749 : List (Fin 32) := [6,12,13,16,18,22,25]
private noncomputable def box750 : List (Fin 32) := [6,9,12,16,18,23,26]
private noncomputable def box751 : List (Fin 32) := [6,7,14,17,22,24,25]
private noncomputable def box752 : List (Fin 32) := [1,9,16,21,22,24,29]
private noncomputable def box753 : List (Fin 32) := [7,9,13,17,18,23,25]
private noncomputable def box754 : List (Fin 32) := [5,7,13,18,20,23,26]
private noncomputable def box755 : List (Fin 32) := [2,7,12,17,22,24,29]
private noncomputable def leaf128 : SignCertificate.Tree 32 := .leaf [(672,box232),(32,box741),(672,box740),(224,box742),(64,box743),(32,box744),(192,box745),(320,box746),(128,box747),(160,box748),(64,box749),(96,box750),(64,box751),(160,box752),(64,box753),(96,box754),(32,box755)] [] 672
private theorem checked128 : leaf128.checkCount tally 6 736281 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 31 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box756 : List (Fin 32) := [2,6,11,15,19,23,25]
private noncomputable def pos129 := box756 :: pos127
private noncomputable def neg129 := box756 :: neg56
private noncomputable def mask129 := fullMask 1 box756 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box756 ||| a) eq127
private noncomputable def box757 : List (Fin 32) := [5,8,13,15,18,21,28]
private noncomputable def box758 : List (Fin 32) := [3,5,9,17,22,28,29]
private noncomputable def box759 : List (Fin 32) := [3,8,9,16,18,26,30]
private noncomputable def box760 : List (Fin 32) := [5,8,9,16,18,26,28]
private noncomputable def box761 : List (Fin 32) := [1,7,9,17,24,29,30]
private noncomputable def box762 : List (Fin 32) := [1,5,12,17,23,28,30]
private noncomputable def box763 : List (Fin 32) := [1,7,14,17,22,25,30]
private noncomputable def box764 : List (Fin 32) := [1,9,13,17,22,24,30]
private noncomputable def box765 : List (Fin 32) := [5,8,13,14,18,22,28]
private noncomputable def box766 : List (Fin 32) := [4,8,9,14,21,24,29]
private noncomputable def box767 : List (Fin 32) := [1,6,14,16,21,28,30]
private noncomputable def box768 : List (Fin 32) := [3,8,14,16,21,22,28]
private noncomputable def box769 : List (Fin 32) := [1,8,13,18,21,28,29]
private noncomputable def leaf130 : SignCertificate.Tree 32 := .leaf [(256,box757),(1120,box232),(1632,box756),(352,box758),(224,box759),(64,box760),(256,box761),(128,box762),(320,box763),(160,box764),(256,box765),(64,box766),(32,box767),(32,box768),(224,box769)] [] 1120
private theorem checked130 : leaf130.checkCount tally 6 736281 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 31 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box770 : List (Fin 32) := [1,9,13,16,19,22,25]
private noncomputable def pos131 := box770 :: pos129
private noncomputable def neg131 := box770 :: neg56
private noncomputable def mask131 := fullMask 1 box770 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box770 ||| a) eq129
private noncomputable def box771 : List (Fin 32) := [5,7,11,14,17,24,29]
private noncomputable def box772 : List (Fin 32) := [5,7,13,14,18,23,28]
private noncomputable def box773 : List (Fin 32) := [3,6,8,18,23,26,29]
private noncomputable def box774 : List (Fin 32) := [3,6,8,15,22,26,30]
private noncomputable def box775 : List (Fin 32) := [3,8,11,15,18,25,29]
private noncomputable def box776 : List (Fin 32) := [2,5,15,18,20,26,29]
private noncomputable def box777 : List (Fin 32) := [2,6,8,17,21,28,30]
private noncomputable def box778 : List (Fin 32) := [3,5,12,17,23,24,29]
private noncomputable def box779 : List (Fin 32) := [3,6,14,18,20,24,28]
private noncomputable def box780 : List (Fin 32) := [3,6,12,15,22,24,29]
private noncomputable def box781 : List (Fin 32) := [2,7,11,18,24,25,28]
private noncomputable def box782 : List (Fin 32) := [2,7,14,17,23,24,28]
private noncomputable def box783 : List (Fin 32) := [3,8,11,14,20,24,29]
private noncomputable def box784 : List (Fin 32) := [4,7,11,15,21,23,28]
private noncomputable def box785 : List (Fin 32) := [2,5,13,18,23,27,28]
private noncomputable def box786 : List (Fin 32) := [3,5,10,18,21,26,29]
private noncomputable def box787 : List (Fin 32) := [3,7,11,15,18,24,30]
private noncomputable def leaf132 : SignCertificate.Tree 32 := .leaf [(6592,box770),(6272,box232),(2272,box771),(704,box772),(736,box773),(2272,box774),(192,box775),(1568,box776),(2688,box777),(352,box778),(256,box779),(320,box780),(736,box781),(640,box782),(384,box783),(608,box784),(320,box785),(448,box786),(1312,box787)] [] 6272
private theorem checked132 : leaf132.checkCount tally 6 736281 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 31 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box788 : List (Fin 32) := [5,7,11,14,16,19,24]
private noncomputable def pos133 := box788 :: pos131
private noncomputable def neg133 := box788 :: neg56
private noncomputable def mask133 := fullMask 1 box788 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box788 ||| a) eq131
private noncomputable def box789 : List (Fin 32) := [1,6,13,18,22,25,30]
private noncomputable def box790 : List (Fin 32) := [1,9,14,17,23,26,28]
private noncomputable def box791 : List (Fin 32) := [1,6,15,18,20,26,30]
private noncomputable def box792 : List (Fin 32) := [2,8,9,17,23,25,29]
private noncomputable def box793 : List (Fin 32) := [2,8,17,18,21,23,28]
private noncomputable def box794 : List (Fin 32) := [1,3,12,21,26,28,30]
private noncomputable def box795 : List (Fin 32) := [3,8,9,15,22,26,28]
private noncomputable def box796 : List (Fin 32) := [2,3,13,21,22,27,30]
private noncomputable def box797 : List (Fin 32) := [2,3,14,17,22,29,30]
private noncomputable def box798 : List (Fin 32) := [2,6,15,18,21,25,28]
private noncomputable def box799 : List (Fin 32) := [3,6,9,14,23,26,29]
private noncomputable def box800 : List (Fin 32) := [3,8,13,16,21,22,28]
private noncomputable def box801 : List (Fin 32) := [1,8,13,18,21,26,29]
private noncomputable def leaf134 : SignCertificate.Tree 32 := .leaf [(224,box232),(96,box789),(32,box790),(32,box791),(224,box788),(96,box792),(32,box793),(32,box794),(32,box795),(32,box796),(32,box797),(32,box798),(64,box799),(32,box800),(32,box801)] [] 224
private theorem checked134 : leaf134.checkCount tally 6 736281 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 31 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box802 : List (Fin 32) := [3,6,14,18,20,21,24]
private noncomputable def pos135 := box802 :: pos133
private noncomputable def neg135 := box802 :: neg56
private noncomputable def mask135 := fullMask 1 box802 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box802 ||| a) eq133
private noncomputable def box803 : List (Fin 32) := [2,5,9,15,23,28,29]
private noncomputable def box804 : List (Fin 32) := [1,5,13,15,22,27,30]
private noncomputable def box805 : List (Fin 32) := [3,8,9,16,19,26,28]
private noncomputable def box806 : List (Fin 32) := [2,8,12,15,19,24,29]
private noncomputable def box807 : List (Fin 32) := [5,7,11,16,17,23,28]
private noncomputable def box808 : List (Fin 32) := [1,8,11,15,22,25,30]
private noncomputable def box809 : List (Fin 32) := [1,8,11,17,23,25,29]
private noncomputable def box810 : List (Fin 32) := [1,6,11,16,22,26,30]
private noncomputable def box811 : List (Fin 32) := [5,7,9,15,19,24,28]
private noncomputable def box812 : List (Fin 32) := [2,9,13,15,17,23,30]
private noncomputable def box813 : List (Fin 32) := [5,7,9,13,17,25,29]
private noncomputable def box814 : List (Fin 32) := [1,8,12,16,23,25,29]
private noncomputable def box815 : List (Fin 32) := [1,7,14,16,23,25,29]
private noncomputable def box816 : List (Fin 32) := [1,7,12,17,22,26,29]
private noncomputable def box817 : List (Fin 32) := [1,7,12,19,23,26,28]
private noncomputable def box818 : List (Fin 32) := [2,5,10,16,19,26,30]
private noncomputable def box819 : List (Fin 32) := [2,7,13,17,19,25,28]
private noncomputable def box820 : List (Fin 32) := [2,8,9,15,18,26,30]
private noncomputable def box821 : List (Fin 32) := [1,5,11,18,23,28,29]
private noncomputable def box822 : List (Fin 32) := [3,8,9,15,19,23,30]
private noncomputable def box823 : List (Fin 32) := [5,8,10,15,17,23,28]
private noncomputable def leaf136 : SignCertificate.Tree 32 := .leaf [(160,box803),(96,box804),(1792,box232),(384,box805),(288,box806),(1376,box802),(128,box807),(256,box808),(224,box809),(416,box810),(128,box811),(256,box812),(512,box813),(32,box814),(416,box815),(64,box816),(192,box817),(416,box818),(352,box819),(320,box820),(96,box821),(32,box822),(256,box823)] [] 1792
private theorem checked136 : leaf136.checkCount tally 6 736281 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 31 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box824 : List (Fin 32) := [4,6,8,16,19,26,28]
private noncomputable def box825 : List (Fin 32) := [1,6,15,19,24,26,27]
private noncomputable def box826 : List (Fin 32) := [1,6,14,18,22,26,28]
private noncomputable def box827 : List (Fin 32) := [3,8,11,14,17,25,28]
private noncomputable def box828 : List (Fin 32) := [3,5,11,15,18,26,29]
private noncomputable def box829 : List (Fin 32) := [0,3,14,17,24,28,31]
private noncomputable def box830 : List (Fin 32) := [3,7,10,14,16,24,30]
private noncomputable def box831 : List (Fin 32) := [3,6,9,15,21,24,29]
private noncomputable def box832 : List (Fin 32) := [3,5,14,16,20,24,28]
private noncomputable def box833 : List (Fin 32) := [2,6,13,16,22,24,28]
private noncomputable def box834 : List (Fin 32) := [2,6,8,16,19,26,30]
private noncomputable def box835 : List (Fin 32) := [2,7,9,17,20,23,30]
private noncomputable def box836 : List (Fin 32) := [2,8,9,17,19,23,30]
private noncomputable def box837 : List (Fin 32) := [1,5,13,19,22,25,29]
private noncomputable def box838 : List (Fin 32) := [1,6,11,15,23,25,30]
private noncomputable def box839 : List (Fin 32) := [6,8,11,15,18,22,26]
private noncomputable def box840 : List (Fin 32) := [5,7,12,16,18,24,26]
private noncomputable def box841 : List (Fin 32) := [5,9,11,16,18,22,26]
private noncomputable def box842 : List (Fin 32) := [2,7,13,17,19,21,30]
private noncomputable def box843 : List (Fin 32) := [3,7,13,15,17,21,30]
private noncomputable def box844 : List (Fin 32) := [1,6,14,16,21,24,30]
private noncomputable def box845 : List (Fin 32) := [2,7,14,15,18,24,29]
private noncomputable def leaf137 : SignCertificate.Tree 32 := .leaf [(32,box824),(32,box825),(1664,box826),(2144,box827),(64,box828),(32,box829),(6240,box232),(32,box830),(1920,box831),(1024,box832),(1376,box833),(896,box834),(1056,box835),(1472,box836),(3328,box837),(512,box838),(1728,box839),(32,box840),(1824,box841),(512,box842),(1056,box843),(736,box844),(960,box845)] [] 6272
private theorem checked137 : leaf137.checkCount tally 6 736281 mask135 pos135 neg56 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 31 6 pos135 neg56 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf137 thresholdOK eq135 checked137
private theorem ok135 : SignCertificate.Excludes 31 6 pos133 neg56 := SignCertificate.splitExcludes box802 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 31 6 pos131 neg56 := SignCertificate.splitExcludes box788 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 31 6 pos129 neg56 := SignCertificate.splitExcludes box770 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 31 6 pos127 neg56 := SignCertificate.splitExcludes box756 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 31 6 pos125 neg56 := SignCertificate.splitExcludes box740 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 31 6 pos123 neg56 := SignCertificate.splitExcludes box726 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 31 6 pos121 neg56 := SignCertificate.splitExcludes box714 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 31 6 pos119 neg56 := SignCertificate.splitExcludes box704 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 31 6 pos117 neg56 := SignCertificate.splitExcludes box694 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 31 6 pos115 neg56 := SignCertificate.splitExcludes box678 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 31 6 pos69 neg56 := SignCertificate.splitExcludes box665 (by decide) ok117 ok116
private theorem ok69 : SignCertificate.Excludes 31 6 pos67 neg56 := SignCertificate.splitExcludes box290 (by decide) ok115 ok70
private theorem ok67 : SignCertificate.Excludes 31 6 pos65 neg56 := SignCertificate.splitExcludes box283 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 31 6 pos63 neg56 := SignCertificate.splitExcludes box273 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 31 6 pos61 neg56 := SignCertificate.splitExcludes box263 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 31 6 pos59 neg56 := SignCertificate.splitExcludes box250 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 31 6 pos57 neg56 := SignCertificate.splitExcludes box244 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 31 6 pos50 neg56 := SignCertificate.splitExcludes box233 (by decide) ok59 ok58
private noncomputable def box846 : List (Fin 32) := [0,8,13,18,21,26,30]
private noncomputable def pos138 := box846 :: pos56
private noncomputable def neg138 := box846 :: seedNeg
private noncomputable def mask138 := fullMask 1 box846 ||| mask56
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box846 ||| a) eq56
private noncomputable def box847 : List (Fin 32) := [3,4,6,9,14,19,28]
private noncomputable def pos139 := box847 :: pos56
private noncomputable def neg139 := box847 :: neg138
private noncomputable def mask139 := fullMask 1 box847 ||| mask56
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box847 ||| a) eq56
private noncomputable def box848 : List (Fin 32) := [1,12,16,21,24,25,29]
private noncomputable def box849 : List (Fin 32) := [1,12,14,17,23,24,31]
private noncomputable def box850 : List (Fin 32) := [1,9,12,17,21,27,31]
private noncomputable def box851 : List (Fin 32) := [1,9,11,21,24,25,31]
private noncomputable def box852 : List (Fin 32) := [2,11,16,20,22,25,27]
private noncomputable def box853 : List (Fin 32) := [2,8,10,16,24,27,29]
private noncomputable def box854 : List (Fin 32) := [2,7,12,17,21,23,31]
private noncomputable def box855 : List (Fin 32) := [2,7,13,16,24,25,29]
private noncomputable def leaf140 : SignCertificate.Tree 32 := .leaf [(224,box846),(352,box847),(32,box848),(96,box849),(64,box850),(32,box851),(128,box852),(32,box853),(32,box854),(32,box855)] [] 224
private theorem checked140 : leaf140.checkCount tally 6 736281 mask56 pos56 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 31 6 pos56 neg139 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf140 thresholdOK eq56 checked140
private noncomputable def box856 : List (Fin 32) := [3,6,7,10,14,20,22]
private noncomputable def pos141 := box856 :: pos139
private noncomputable def neg141 := box856 :: neg138
private noncomputable def mask141 : Nat := unionDigits% 32 1 1 seedMask [0,6,11,15,20,27,29] [0,3,9,20,22,25,30] [0,8,16,18,21,23,27] [1,4,8,11,15,21,25] [2,4,8,13,17,19,24] [0,4,10,12,20,27,31] [3,4,6,9,14,19,28] [3,6,7,10,14,20,22]
private theorem cached141 : fullMask 1 box856 ||| mask139 = mask141 := by decide +kernel
private theorem eq141 : fullUnion 1 pos141 = mask141 := (congrArg (fun a => fullMask 1 box856 ||| a) eq139).trans cached141
private noncomputable def box857 : List (Fin 32) := [2,5,15,17,24,28,29]
private noncomputable def box858 : List (Fin 32) := [1,5,13,17,25,28,31]
private noncomputable def box859 : List (Fin 32) := [2,4,11,18,25,27,31]
private noncomputable def box860 : List (Fin 32) := [1,12,14,18,25,26,29]
private noncomputable def box861 : List (Fin 32) := [1,5,12,18,25,28,31]
private noncomputable def box862 : List (Fin 32) := [1,11,15,17,24,27,29]
private noncomputable def box863 : List (Fin 32) := [2,5,13,16,19,28,31]
private noncomputable def leaf142 : SignCertificate.Tree 32 := .leaf [(224,box846),(352,box856),(96,box857),(32,box858),(96,box859),(32,box860),(64,box861),(96,box862),(32,box863)] [] 224
private theorem checked142 : leaf142.checkCount tally 6 736281 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 31 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box864 : List (Fin 32) := [1,5,9,12,17,22,28]
private noncomputable def pos143 := box864 :: pos141
private noncomputable def neg143 := box864 :: neg138
private noncomputable def mask143 := fullMask 1 box864 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box864 ||| a) eq141
private noncomputable def box865 : List (Fin 32) := [3,4,11,19,22,26,31]
private noncomputable def box866 : List (Fin 32) := [3,4,11,16,23,27,31]
private noncomputable def box867 : List (Fin 32) := [4,7,13,16,21,25,27]
private noncomputable def box868 : List (Fin 32) := [4,11,13,19,20,22,27]
private noncomputable def leaf144 : SignCertificate.Tree 32 := .leaf [(32,box865),(64,box866),(224,box846),(576,box864),(96,box867),(32,box868)] [] 224
private theorem checked144 : leaf144.checkCount tally 6 736281 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 31 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf144 thresholdOK eq141 checked144
private theorem ok143 : SignCertificate.Excludes 31 6 pos141 neg138 := SignCertificate.splitExcludes box864 (by decide) region9 ok144
private theorem ok141 : SignCertificate.Excludes 31 6 pos139 neg138 := SignCertificate.splitExcludes box856 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 31 6 pos56 neg138 := SignCertificate.splitExcludes box847 (by decide) ok141 ok140
private theorem ok138 : SignCertificate.Excludes 31 6 pos56 seedNeg := SignCertificate.splitExcludes box846 (by decide) region10 ok139
private theorem ok56 : SignCertificate.Excludes 31 6 pos50 seedNeg := SignCertificate.splitExcludes box232 (by decide) ok138 ok57
private theorem ok50 : SignCertificate.Excludes 31 6 pos48 seedNeg := SignCertificate.splitExcludes box207 (by decide) ok56 ok51
private theorem ok48 : SignCertificate.Excludes 31 6 pos44 seedNeg := SignCertificate.splitExcludes box202 (by decide) ok50 ok49
private theorem ok44 : SignCertificate.Excludes 31 6 pos34 seedNeg := SignCertificate.splitExcludes box195 (by decide) ok48 ok45
private theorem ok34 : SignCertificate.Excludes 31 6 pos0 seedNeg := SignCertificate.splitExcludes box148 (by decide) ok44 ok35
private theorem ok0 : SignCertificate.Excludes 31 6 seedPos seedNeg := SignCertificate.splitExcludes box5 (by decide) ok34 ok1

theorem region11 : SignCertificate.Excludes 31 6 [[0,6,12,17,21,23,28],[0,6,10,14,18,21,25],[1,4,8,11,15,18,22],[0,4,9,12,20,24,27],[0,4,8,13,17,22,29]] [] := ok0

end MMSConjecture.N32K7
