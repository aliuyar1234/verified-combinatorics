import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,3,8,15,16,24,28]
private noncomputable def box1 : List (Fin 29) := [2,3,10,11,16,21,23]
private noncomputable def box2 : List (Fin 29) := [3,6,7,11,17,19,22]
private noncomputable def box3 : List (Fin 29) := [5,6,8,9,13,17,22]
private noncomputable def box4 : List (Fin 29) := [1,5,8,10,15,18,27]
private noncomputable def box5 : List (Fin 29) := [1,5,11,13,16,18,22]
private noncomputable def box6 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box7 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box8 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box9 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box10 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box11 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box12 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box13 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 29) := [0,9,12,16,20,21,25]
private noncomputable def box15 : List (Fin 29) := [0,5,9,13,18,24,27]
private noncomputable def box16 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box17 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box14,box15,box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22] [3,6,7,11,17,19,22] [2,3,10,11,16,21,23] [0,3,8,15,16,24,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box18 : List (Fin 29) := [0,7,12,14,16,23,26]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [1,4,8,12,19,21,25]
private noncomputable def pos1 := box19 :: seedPos
private noncomputable def neg1 := box19 :: neg0
private noncomputable def mask1 := fullMask 1 box19 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [3,7,9,14,16,24,28]
private noncomputable def box21 : List (Fin 29) := [2,7,11,15,17,22,28]
private noncomputable def box22 : List (Fin 29) := [3,6,11,14,17,23,27]
private noncomputable def box23 : List (Fin 29) := [3,7,10,11,20,23,28]
private noncomputable def box24 : List (Fin 29) := [3,10,11,17,18,19,28]
private noncomputable def box25 : List (Fin 29) := [3,8,11,16,18,20,27]
private noncomputable def box26 : List (Fin 29) := [3,6,10,14,18,23,27]
private noncomputable def box27 : List (Fin 29) := [3,7,10,12,17,23,28]
private noncomputable def box28 : List (Fin 29) := [6,10,13,16,18,20,24]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box18),(1015,box19),(116,box20),(203,box21),(290,box22),(29,box23),(406,box15),(58,box24),(29,box25),(29,box26),(58,box27),(87,box28)] [] 609
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box29 : List (Fin 29) := [3,7,10,11,15,19,21]
private noncomputable def pos3 := box29 :: pos1
private noncomputable def neg3 := box29 :: neg0
private noncomputable def mask3 := fullMask 1 box29 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box29 ||| a) eq1
private noncomputable def box30 : List (Fin 29) := [2,8,13,15,17,22,27]
private noncomputable def box31 : List (Fin 29) := [1,6,12,17,20,23,28]
private noncomputable def box32 : List (Fin 29) := [1,6,16,17,22,23,27]
private noncomputable def box33 : List (Fin 29) := [1,5,14,17,21,23,28]
private noncomputable def box34 : List (Fin 29) := [2,6,9,16,21,22,28]
private noncomputable def box35 : List (Fin 29) := [2,6,8,16,22,23,28]
private noncomputable def box36 : List (Fin 29) := [3,6,9,14,17,23,28]
private noncomputable def box37 : List (Fin 29) := [2,6,12,14,16,25,28]
private noncomputable def box38 : List (Fin 29) := [2,6,13,16,20,23,26]
private noncomputable def box39 : List (Fin 29) := [2,6,15,18,20,22,26]
private noncomputable def box40 : List (Fin 29) := [2,10,15,17,18,23,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(174,box30),(7685,box29),(5916,box16),(6583,box15),(29,box31),(145,box32),(319,box33),(116,box34),(5133,box35),(203,box36),(1102,box37),(58,box38),(116,box39),(203,box40),(812,box18)] [] 6902
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box41 : List (Fin 29) := [3,4,6,8,14,20,28]
private noncomputable def pos5 := box41 :: pos3
private noncomputable def neg5 := box41 :: neg0
private noncomputable def mask5 := fullMask 1 box41 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box41 ||| a) eq3
private noncomputable def box42 : List (Fin 29) := [2,7,11,17,19,23,26]
private noncomputable def box43 : List (Fin 29) := [2,9,11,14,18,22,27]
private noncomputable def box44 : List (Fin 29) := [5,9,11,15,19,22,24]
private noncomputable def box45 : List (Fin 29) := [2,10,15,16,19,22,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box41),(116,box42),(174,box15),(145,box14),(87,box18),(29,box43),(29,box44),(58,box45)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box46 : List (Fin 29) := [1,5,8,12,16,22,25]
private noncomputable def pos7 := box46 :: pos5
private noncomputable def neg7 := box46 :: neg0
private noncomputable def mask7 := fullMask 1 box46 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box46 ||| a) eq5
private noncomputable def box47 : List (Fin 29) := [3,9,10,16,19,20,27]
private noncomputable def box48 : List (Fin 29) := [4,7,12,14,18,19,28]
private noncomputable def box49 : List (Fin 29) := [4,11,15,17,18,20,24]
private noncomputable def box50 : List (Fin 29) := [3,7,11,15,17,20,28]
private noncomputable def box51 : List (Fin 29) := [3,6,11,15,19,20,28]
private noncomputable def box52 : List (Fin 29) := [2,7,10,16,19,21,28]
private noncomputable def box53 : List (Fin 29) := [2,9,11,16,18,21,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(348,box17),(754,box46),(29,box47),(58,box48),(58,box49),(29,box50),(290,box51),(29,box52),(29,box53),(58,box18)] [] 406
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box54 : List (Fin 29) := [0,3,8,16,22,25,26]
private noncomputable def pos9 := box54 :: pos7
private noncomputable def neg9 := box54 :: neg0
private noncomputable def mask9 := fullMask 1 box54 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box54 ||| a) eq7
private noncomputable def box55 : List (Fin 29) := [4,7,10,12,14,17,23]
private noncomputable def pos10 := box55 :: pos7
private noncomputable def neg10 := box55 :: neg9
private noncomputable def mask10 := fullMask 1 box55 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box55 ||| a) eq7
private noncomputable def box56 : List (Fin 29) := [2,7,13,15,17,21,28]
private noncomputable def box57 : List (Fin 29) := [1,6,14,19,21,24,26]
private noncomputable def box58 : List (Fin 29) := [2,6,13,16,20,21,27]
private noncomputable def box59 : List (Fin 29) := [2,8,10,18,21,22,26]
private noncomputable def box60 : List (Fin 29) := [2,6,11,16,19,21,28]
private noncomputable def box61 : List (Fin 29) := [3,5,9,16,19,22,28]
private noncomputable def box62 : List (Fin 29) := [3,6,11,16,18,20,28]
private noncomputable def box63 : List (Fin 29) := [2,6,11,15,20,21,28]
private noncomputable def box64 : List (Fin 29) := [2,6,12,15,19,21,28]
private noncomputable def box65 : List (Fin 29) := [2,6,15,18,19,20,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(29,box56),(870,box54),(1015,box55),(29,box57),(986,box15),(29,box58),(116,box59),(87,box60),(29,box61),(116,box62),(145,box14),(551,box63),(29,box64),(174,box65)] [] 1015
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box66 : List (Fin 29) := [2,6,10,14,15,20,23]
private noncomputable def pos12 := box66 :: pos10
private noncomputable def neg12 := box66 :: neg9
private noncomputable def mask12 := fullMask 1 box66 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box66 ||| a) eq10
private noncomputable def box67 : List (Fin 29) := [2,8,12,13,18,21,28]
private noncomputable def box68 : List (Fin 29) := [4,10,11,13,17,19,28]
private noncomputable def box69 : List (Fin 29) := [4,6,11,12,19,21,28]
private noncomputable def box70 : List (Fin 29) := [1,7,12,16,19,22,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(174,box54),(261,box66),(29,box67),(29,box68),(203,box15),(116,box69),(29,box70)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box71 : List (Fin 29) := [2,5,7,11,15,17,28]
private noncomputable def pos14 := box71 :: pos12
private noncomputable def neg14 := box71 :: neg9
private noncomputable def mask14 := fullMask 1 box71 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box71 ||| a) eq12
private noncomputable def box72 : List (Fin 29) := [6,8,13,16,19,22,23]
private noncomputable def box73 : List (Fin 29) := [4,8,13,16,19,21,24]
private noncomputable def box74 : List (Fin 29) := [4,9,13,17,20,22,23]
private noncomputable def box75 : List (Fin 29) := [4,9,16,19,20,21,23]
private noncomputable def box76 : List (Fin 29) := [4,10,14,16,19,22,23]
private noncomputable def box77 : List (Fin 29) := [4,8,10,17,20,23,24]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(29,box72),(261,box54),(551,box71),(29,box73),(232,box15),(87,box16),(174,box17),(87,box74),(58,box75),(145,box14),(87,box76),(58,box18),(29,box77)] [(145,box0)] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box78 : List (Fin 29) := [2,4,11,15,18,20,22]
private noncomputable def pos16 := box78 :: pos14
private noncomputable def neg16 := box78 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [1,4,8,12,19,21,25] [3,7,10,11,15,19,21] [3,4,6,8,14,20,28] [1,5,8,12,16,22,25] [4,7,10,12,14,17,23] [2,6,10,14,15,20,23] [2,5,7,11,15,17,28] [2,4,11,15,18,20,22]
private theorem cached16 : fullMask 1 box78 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box78 ||| a) eq14).trans cached16
private noncomputable def box79 : List (Fin 29) := [5,8,9,12,17,21,28]
private noncomputable def box80 : List (Fin 29) := [6,7,9,10,17,25,28]
private noncomputable def box81 : List (Fin 29) := [6,7,10,15,17,19,28]
private noncomputable def box82 : List (Fin 29) := [5,7,8,13,19,21,28]
private noncomputable def box83 : List (Fin 29) := [3,7,8,14,17,23,28]
private noncomputable def box84 : List (Fin 29) := [5,6,8,12,17,24,28]
private noncomputable def box85 : List (Fin 29) := [6,8,10,13,17,21,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(174,box54),(58,box79),(696,box78),(290,box17),(435,box15),(319,box18),(145,box80),(29,box81),(58,box82),(58,box83),(145,box84),(116,box85)] [] 609
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box86 : List (Fin 29) := [0,6,10,14,17,19,28]
private noncomputable def pos18 := box86 :: pos16
private noncomputable def neg18 := box86 :: neg9
private noncomputable def mask18 := fullMask 1 box86 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box86 ||| a) eq16
private noncomputable def box87 : List (Fin 29) := [3,5,8,9,13,20,27]
private noncomputable def pos19 := box87 :: pos16
private noncomputable def neg19 := box87 :: neg18
private noncomputable def mask19 := fullMask 1 box87 ||| mask16
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box87 ||| a) eq16
private noncomputable def box88 : List (Fin 29) := [2,7,11,17,21,23,25]
private noncomputable def box89 : List (Fin 29) := [4,7,12,16,18,21,25]
private noncomputable def box90 : List (Fin 29) := [2,10,14,16,21,22,24]
private noncomputable def box91 : List (Fin 29) := [2,8,13,16,18,23,25]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(203,box87),(29,box18),(203,box86),(174,box16),(145,box88),(29,box89),(29,box90),(29,box91)] [] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask16 pos16 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos16 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq16 checked20
private noncomputable def box92 : List (Fin 29) := [1,3,7,15,20,22,26]
private noncomputable def pos21 := box92 :: pos19
private noncomputable def neg21 := box92 :: neg18
private noncomputable def mask21 := fullMask 1 box92 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box92 ||| a) eq19
private noncomputable def box93 : List (Fin 29) := [4,10,11,12,19,23,25]
private noncomputable def box94 : List (Fin 29) := [4,8,11,12,16,21,28]
private noncomputable def box95 : List (Fin 29) := [4,6,10,12,16,23,28]
private noncomputable def box96 : List (Fin 29) := [5,8,11,12,19,23,25]
private noncomputable def box97 : List (Fin 29) := [6,8,12,14,16,21,25]
private noncomputable def box98 : List (Fin 29) := [2,7,11,16,21,23,25]
private noncomputable def box99 : List (Fin 29) := [4,8,12,14,18,21,25]
private noncomputable def box100 : List (Fin 29) := [4,9,11,13,17,23,25]
private noncomputable def box101 : List (Fin 29) := [4,11,12,16,17,21,24]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(232,box92),(145,box86),(174,box15),(29,box93),(29,box94),(29,box95),(29,box96),(29,box97),(58,box98),(29,box99),(29,box100),(29,box101)] [] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box102 : List (Fin 29) := [4,5,8,11,15,22,24]
private noncomputable def pos23 := box102 :: pos21
private noncomputable def neg23 := box102 :: neg18
private noncomputable def mask23 := fullMask 1 box102 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box102 ||| a) eq21
private noncomputable def box103 : List (Fin 29) := [2,9,12,13,19,20,28]
private noncomputable def box104 : List (Fin 29) := [2,7,12,17,19,21,26]
private noncomputable def box105 : List (Fin 29) := [2,7,13,16,17,21,27]
private noncomputable def box106 : List (Fin 29) := [2,7,11,13,19,21,28]
private noncomputable def box107 : List (Fin 29) := [3,6,13,15,18,20,27]
private noncomputable def box108 : List (Fin 29) := [3,7,10,13,19,21,27]
private noncomputable def box109 : List (Fin 29) := [2,4,12,16,20,23,27]
private noncomputable def box110 : List (Fin 29) := [2,6,12,13,18,23,27]
private noncomputable def box111 : List (Fin 29) := [2,7,9,13,20,23,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(406,box54),(551,box102),(29,box103),(551,box86),(203,box104),(87,box105),(29,box106),(58,box17),(58,box107),(87,box108),(145,box14),(58,box15),(58,box109),(174,box110),(29,box111)] [] 609
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box112 : List (Fin 29) := [2,4,11,12,17,22,25]
private noncomputable def pos25 := box112 :: pos23
private noncomputable def neg25 := box112 :: neg18
private noncomputable def mask25 := fullMask 1 box112 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box112 ||| a) eq23
private noncomputable def box113 : List (Fin 29) := [5,8,9,15,21,23,24]
private noncomputable def box114 : List (Fin 29) := [4,7,9,15,19,21,26]
private noncomputable def box115 : List (Fin 29) := [3,5,7,15,21,23,28]
private noncomputable def box116 : List (Fin 29) := [3,7,8,16,20,23,26]
private noncomputable def box117 : List (Fin 29) := [3,6,8,13,21,23,27]
private noncomputable def box118 : List (Fin 29) := [3,6,8,16,20,21,28]
private noncomputable def box119 : List (Fin 29) := [7,8,13,15,16,21,24]
private noncomputable def box120 : List (Fin 29) := [3,8,9,14,18,21,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(261,box15),(87,box17),(406,box112),(319,box86),(29,box113),(87,box114),(29,box115),(174,box116),(29,box117),(58,box118),(29,box119),(145,box18),(29,box120)] [] 406
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box121 : List (Fin 29) := [2,4,6,10,19,21,28]
private noncomputable def pos27 := box121 :: pos25
private noncomputable def neg27 := box121 :: neg18
private noncomputable def mask27 := fullMask 1 box121 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box121 ||| a) eq25
private noncomputable def box122 : List (Fin 29) := [3,8,11,14,17,20,27]
private noncomputable def box123 : List (Fin 29) := [3,8,12,14,17,23,25]
private noncomputable def box124 : List (Fin 29) := [3,10,13,14,17,21,25]
private noncomputable def box125 : List (Fin 29) := [3,8,11,16,18,21,25]
private noncomputable def box126 : List (Fin 29) := [3,8,13,17,20,22,23]
private noncomputable def box127 : List (Fin 29) := [7,8,11,15,18,22,23]
private noncomputable def box128 : List (Fin 29) := [3,9,12,14,19,22,24]
private noncomputable def box129 : List (Fin 29) := [3,9,11,15,19,22,24]
private noncomputable def box130 : List (Fin 29) := [4,8,11,14,17,22,25]
private noncomputable def box131 : List (Fin 29) := [6,7,11,15,18,20,25]
private noncomputable def box132 : List (Fin 29) := [3,7,14,17,19,20,25]
private noncomputable def box133 : List (Fin 29) := [2,8,13,15,19,22,25]
private noncomputable def box134 : List (Fin 29) := [5,8,10,15,18,20,25]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(812,box54),(4495,box121),(3741,box15),(4060,box18),(928,box122),(232,box123),(348,box124),(435,box125),(406,box126),(551,box14),(377,box86),(174,box127),(203,box17),(29,box128),(899,box129),(1015,box130),(29,box131),(580,box132),(377,box133),(493,box134)] [] 4872
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box135 : List (Fin 29) := [4,8,11,12,17,19,20]
private noncomputable def pos29 := box135 :: pos27
private noncomputable def neg29 := box135 :: neg18
private noncomputable def mask29 := fullMask 1 box135 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box135 ||| a) eq27
private noncomputable def box136 : List (Fin 29) := [2,5,7,15,21,25,27]
private noncomputable def box137 : List (Fin 29) := [2,6,7,15,21,23,28]
private noncomputable def box138 : List (Fin 29) := [2,6,12,15,21,23,25]
private noncomputable def box139 : List (Fin 29) := [2,5,14,16,21,23,25]
private noncomputable def box140 : List (Fin 29) := [2,4,7,14,21,25,28]
private noncomputable def box141 : List (Fin 29) := [3,7,11,14,18,23,25]
private noncomputable def box142 : List (Fin 29) := [3,6,9,15,16,22,28]
private noncomputable def box143 : List (Fin 29) := [3,6,10,13,15,23,28]
private noncomputable def box144 : List (Fin 29) := [2,5,10,15,21,24,26]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(58,box136),(377,box135),(232,box54),(174,box137),(87,box17),(145,box86),(261,box15),(116,box18),(29,box138),(29,box139),(29,box140),(29,box141),(29,box142),(29,box143),(58,box144)] [] 406
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box145 : List (Fin 29) := [3,4,8,12,20,22,26]
private noncomputable def pos31 := box145 :: pos29
private noncomputable def neg31 := box145 :: neg18
private noncomputable def mask31 := fullMask 1 box145 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box145 ||| a) eq29
private noncomputable def box146 : List (Fin 29) := [1,5,11,16,20,23,27]
private noncomputable def box147 : List (Fin 29) := [2,7,10,15,21,23,25]
private noncomputable def box148 : List (Fin 29) := [2,7,11,15,19,23,25]
private noncomputable def box149 : List (Fin 29) := [2,6,11,15,21,23,25]
private noncomputable def box150 : List (Fin 29) := [2,7,11,17,18,23,25]
private noncomputable def box151 : List (Fin 29) := [3,8,11,15,16,23,25]
private noncomputable def box152 : List (Fin 29) := [2,7,13,16,21,22,24]
private noncomputable def box153 : List (Fin 29) := [2,5,11,15,16,23,28]
private noncomputable def box154 : List (Fin 29) := [2,8,11,13,16,21,28]
private noncomputable def box155 : List (Fin 29) := [2,9,11,16,19,21,25]
private noncomputable def box156 : List (Fin 29) := [4,7,11,15,17,21,25]
private noncomputable def box157 : List (Fin 29) := [3,7,11,16,18,21,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(29,box146),(522,box145),(493,box86),(29,box14),(522,box15),(116,box147),(87,box148),(116,box149),(29,box150),(29,box151),(145,box18),(87,box152),(58,box153),(58,box154),(58,box155),(87,box156),(58,box157)] [] 609
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box158 : List (Fin 29) := [1,3,6,9,20,25,28]
private noncomputable def pos33 := box158 :: pos31
private noncomputable def neg33 := box158 :: neg18
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask16 [3,5,8,9,13,20,27] [1,3,7,15,20,22,26] [4,5,8,11,15,22,24] [2,4,11,12,17,22,25] [2,4,6,10,19,21,28] [4,8,11,12,17,19,20] [3,4,8,12,20,22,26] [1,3,6,9,20,25,28]
private theorem cached33 : fullMask 1 box158 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box158 ||| a) eq31).trans cached33
private noncomputable def box159 : List (Fin 29) := [4,7,11,14,17,21,25]
private noncomputable def box160 : List (Fin 29) := [4,9,14,15,19,21,22]
private noncomputable def box161 : List (Fin 29) := [2,5,11,15,19,22,27]
private noncomputable def box162 : List (Fin 29) := [2,5,11,16,19,21,27]
private noncomputable def box163 : List (Fin 29) := [2,8,13,15,20,21,24]
private noncomputable def box164 : List (Fin 29) := [2,8,11,17,19,22,24]
private noncomputable def box165 : List (Fin 29) := [4,8,12,16,17,22,23]
private noncomputable def box166 : List (Fin 29) := [4,7,13,15,18,22,23]
private noncomputable def box167 : List (Fin 29) := [4,8,13,16,17,21,23]
private noncomputable def box168 : List (Fin 29) := [3,8,11,13,17,19,27]
private noncomputable def box169 : List (Fin 29) := [2,7,12,15,17,21,26]
private noncomputable def box170 : List (Fin 29) := [4,8,11,13,15,22,26]
private noncomputable def box171 : List (Fin 29) := [4,7,12,13,19,22,24]
private noncomputable def box172 : List (Fin 29) := [4,8,10,14,18,22,24]
private noncomputable def box173 : List (Fin 29) := [2,8,12,15,18,21,25]
private noncomputable def box174 : List (Fin 29) := [4,8,11,13,18,19,26]
private noncomputable def box175 : List (Fin 29) := [4,8,12,14,16,20,25]
private noncomputable def box176 : List (Fin 29) := [3,7,11,15,16,21,26]
private noncomputable def box177 : List (Fin 29) := [5,11,12,15,17,21,22]
private noncomputable def box178 : List (Fin 29) := [5,8,11,15,17,22,23]
private noncomputable def box179 : List (Fin 29) := [4,10,11,14,18,22,23]
private noncomputable def box180 : List (Fin 29) := [4,9,11,15,19,21,23]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(4872,box18),(5278,box15),(812,box86),(58,box159),(9338,box158),(609,box160),(2088,box161),(2146,box162),(116,box163),(1798,box164),(406,box165),(957,box166),(1856,box167),(638,box168),(3944,box169),(406,box170),(145,box171),(2813,box172),(58,box173),(754,box174),(696,box175),(174,box176),(29,box177),(609,box178),(290,box179),(1160,box180)] [] 10150
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box181 : List (Fin 29) := [4,7,9,11,13,20,28]
private noncomputable def pos35 := box181 :: pos33
private noncomputable def neg35 := box181 :: neg18
private noncomputable def mask35 := fullMask 1 box181 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box181 ||| a) eq33
private noncomputable def box182 : List (Fin 29) := [2,8,11,16,17,21,25]
private noncomputable def box183 : List (Fin 29) := [2,7,12,16,17,21,25]
private noncomputable def box184 : List (Fin 29) := [2,8,12,14,17,21,25]
private noncomputable def box185 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box186 : List (Fin 29) := [3,6,10,15,19,21,25]
private noncomputable def box187 : List (Fin 29) := [2,4,9,16,20,23,27]
private noncomputable def box188 : List (Fin 29) := [4,8,12,14,18,20,23]
private noncomputable def box189 : List (Fin 29) := [4,6,12,15,19,22,23]
private noncomputable def box190 : List (Fin 29) := [2,5,8,12,18,24,28]
private noncomputable def box191 : List (Fin 29) := [3,7,11,15,18,21,24]
private noncomputable def box192 : List (Fin 29) := [2,5,11,15,20,22,26]
private noncomputable def box193 : List (Fin 29) := [2,5,7,12,21,24,28]
private noncomputable def box194 : List (Fin 29) := [2,6,10,12,17,23,27]
private noncomputable def box195 : List (Fin 29) := [5,8,11,15,16,21,23]
private noncomputable def box196 : List (Fin 29) := [1,6,10,12,21,23,27]
private noncomputable def box197 : List (Fin 29) := [4,7,12,15,19,20,23]
private noncomputable def box198 : List (Fin 29) := [1,4,12,14,21,23,27]
private noncomputable def box199 : List (Fin 29) := [2,4,11,15,21,23,26]
private noncomputable def box200 : List (Fin 29) := [2,6,9,14,19,21,27]
private noncomputable def box201 : List (Fin 29) := [2,7,13,16,20,22,23]
private noncomputable def box202 : List (Fin 29) := [2,7,8,16,21,23,25]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(15080,box15),(174,box182),(5220,box183),(1073,box184),(8613,box181),(14935,box54),(348,box185),(1885,box186),(14268,box86),(290,box187),(4234,box188),(2871,box189),(1305,box190),(3944,box191),(5887,box192),(377,box193),(3828,box194),(1914,box195),(783,box196),(4611,box197),(3799,box17),(203,box198),(3683,box199),(58,box16),(580,box200),(870,box201),(928,box202)] [] 24563
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box203 : List (Fin 29) := [1,7,8,16,19,24,25]
private noncomputable def box204 : List (Fin 29) := [1,7,8,15,18,23,26]
private noncomputable def box205 : List (Fin 29) := [1,7,8,13,16,24,27]
private noncomputable def box206 : List (Fin 29) := [1,7,8,11,17,25,27]
private noncomputable def box207 : List (Fin 29) := [1,9,13,15,18,20,23]
private noncomputable def box208 : List (Fin 29) := [2,7,8,16,19,23,24]
private noncomputable def box209 : List (Fin 29) := [2,3,5,15,19,27,28]
private noncomputable def box210 : List (Fin 29) := [1,3,6,16,21,26,27]
private noncomputable def box211 : List (Fin 29) := [4,6,10,18,19,21,22]
private noncomputable def box212 : List (Fin 29) := [5,6,11,16,17,21,22]
private noncomputable def box213 : List (Fin 29) := [4,6,11,12,20,21,24]
private noncomputable def box214 : List (Fin 29) := [5,9,11,12,17,21,22]
private noncomputable def box215 : List (Fin 29) := [3,6,10,14,16,22,25]
private noncomputable def box216 : List (Fin 29) := [3,9,10,13,16,21,24]
private noncomputable def box217 : List (Fin 29) := [3,6,10,13,17,22,25]
private noncomputable def box218 : List (Fin 29) := [3,5,7,10,22,25,26]
private noncomputable def box219 : List (Fin 29) := [2,4,9,13,18,22,28]
private noncomputable def box220 : List (Fin 29) := [2,8,9,12,21,22,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(145,box203),(2059,box204),(1160,box205),(6554,box206),(4843,box207),(899,box208),(5075,box209),(580,box210),(551,box211),(5597,box212),(348,box213),(1102,box214),(8410,box16),(4234,box86),(957,box18),(1624,box215),(2639,box216),(667,box217),(1827,box218),(4292,box219),(2784,box220)] [] 13601
private theorem checked37 : leaf37.checkCount tally 6 376740 mask35 pos35 neg18 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq35 checked37
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg18 := SignCertificate.splitExcludes box181 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg18 := SignCertificate.splitExcludes box158 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg18 := SignCertificate.splitExcludes box145 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg18 := SignCertificate.splitExcludes box135 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg18 := SignCertificate.splitExcludes box121 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg18 := SignCertificate.splitExcludes box112 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg18 := SignCertificate.splitExcludes box102 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg18 := SignCertificate.splitExcludes box92 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.splitExcludes box87 (by decide) ok21 ok20
private noncomputable def box221 : List (Fin 29) := [6,7,9,11,15,19,20]
private noncomputable def pos38 := box221 :: pos18
private noncomputable def neg38 := box221 :: neg9
private noncomputable def mask38 := fullMask 1 box221 ||| mask18
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box221 ||| a) eq18
private noncomputable def box222 : List (Fin 29) := [2,5,11,17,20,21,28]
private noncomputable def box223 : List (Fin 29) := [2,4,12,16,18,23,28]
private noncomputable def box224 : List (Fin 29) := [2,4,11,13,20,24,28]
private noncomputable def box225 : List (Fin 29) := [3,5,13,17,21,22,25]
private noncomputable def box226 : List (Fin 29) := [2,5,13,14,17,25,27]
private noncomputable def box227 : List (Fin 29) := [1,4,14,17,20,23,28]
private noncomputable def box228 : List (Fin 29) := [2,5,10,13,20,23,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(870,box54),(58,box222),(1334,box221),(116,box18),(609,box15),(609,box223),(58,box224),(58,box225),(290,box226),(290,box17),(261,box16),(290,box227),(203,box228)] [] 1218
private theorem checked39 : leaf39.checkCount tally 6 376740 mask18 pos18 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos18 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq18 checked39
private noncomputable def box229 : List (Fin 29) := [2,3,6,11,17,22,28]
private noncomputable def pos40 := box229 :: pos38
private noncomputable def neg40 := box229 :: neg9
private noncomputable def mask40 := fullMask 1 box229 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box229 ||| a) eq38
private noncomputable def box230 : List (Fin 29) := [2,6,9,13,19,25,27]
private noncomputable def box231 : List (Fin 29) := [3,5,13,18,19,21,26]
private noncomputable def box232 : List (Fin 29) := [2,5,11,16,20,22,27]
private noncomputable def box233 : List (Fin 29) := [4,8,9,10,19,23,28]
private noncomputable def box234 : List (Fin 29) := [3,7,10,11,19,22,28]
private noncomputable def box235 : List (Fin 29) := [6,9,10,15,16,20,26]
private noncomputable def box236 : List (Fin 29) := [6,8,10,13,16,20,27]
private noncomputable def box237 : List (Fin 29) := [5,9,10,16,18,20,25]
private noncomputable def box238 : List (Fin 29) := [7,8,14,18,19,20,23]
private noncomputable def box239 : List (Fin 29) := [4,10,12,18,19,21,23]
private noncomputable def box240 : List (Fin 29) := [4,7,8,16,19,21,27]
private noncomputable def box241 : List (Fin 29) := [4,8,10,15,19,21,25]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(145,box230),(493,box231),(232,box232),(232,box233),(145,box234),(6728,box229),(29,box235),(377,box236),(5191,box18),(1392,box16),(1392,box14),(145,box237),(6235,box15),(1479,box238),(203,box239),(116,box240),(4901,box241)] [] 7105
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box242 : List (Fin 29) := [3,4,7,11,17,22,24]
private noncomputable def pos42 := box242 :: pos40
private noncomputable def neg42 := box242 :: neg9
private noncomputable def mask42 := fullMask 1 box242 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box242 ||| a) eq40
private noncomputable def box243 : List (Fin 29) := [2,5,11,16,20,21,28]
private noncomputable def box244 : List (Fin 29) := [1,6,9,16,19,24,28]
private noncomputable def box245 : List (Fin 29) := [2,8,12,15,18,21,26]
private noncomputable def box246 : List (Fin 29) := [1,8,10,16,19,23,27]
private noncomputable def box247 : List (Fin 29) := [2,5,8,16,20,23,28]
private noncomputable def box248 : List (Fin 29) := [1,6,10,18,20,23,27]
private noncomputable def box249 : List (Fin 29) := [2,6,14,15,19,20,28]
private noncomputable def box250 : List (Fin 29) := [2,9,10,15,19,20,28]
private noncomputable def box251 : List (Fin 29) := [1,6,8,15,19,26,28]
private noncomputable def box252 : List (Fin 29) := [5,6,8,13,19,21,28]
private noncomputable def box253 : List (Fin 29) := [4,6,10,15,18,21,26]
private noncomputable def box254 : List (Fin 29) := [1,6,10,14,21,23,28]
private noncomputable def box255 : List (Fin 29) := [2,6,13,16,20,21,26]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(58,box243),(29,box244),(1218,box242),(319,box245),(203,box14),(638,box18),(986,box15),(116,box246),(29,box247),(116,box248),(377,box249),(290,box250),(29,box251),(87,box252),(87,box253),(319,box254),(145,box255)] [] 1218
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box256 : List (Fin 29) := [2,6,8,12,14,19,26]
private noncomputable def pos44 := box256 :: pos42
private noncomputable def neg44 := box256 :: neg9
private noncomputable def mask44 := fullMask 1 box256 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box256 ||| a) eq42
private noncomputable def box257 : List (Fin 29) := [1,4,11,17,21,23,28]
private noncomputable def box258 : List (Fin 29) := [4,7,10,16,20,22,24]
private noncomputable def box259 : List (Fin 29) := [1,7,10,16,20,22,28]
private noncomputable def box260 : List (Fin 29) := [5,7,10,15,17,22,25]
private noncomputable def box261 : List (Fin 29) := [1,10,14,16,20,22,25]
private noncomputable def box262 : List (Fin 29) := [3,5,14,17,18,23,25]
private noncomputable def box263 : List (Fin 29) := [4,5,10,16,20,23,25]
private noncomputable def box264 : List (Fin 29) := [3,7,11,15,18,22,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(261,box256),(116,box15),(58,box17),(145,box257),(29,box258),(29,box259),(29,box260),(29,box14),(29,box261),(29,box262),(29,box263),(58,box264)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box265 : List (Fin 29) := [1,2,6,10,15,26,28]
private noncomputable def pos46 := box265 :: pos44
private noncomputable def neg46 := box265 :: neg9
private noncomputable def mask46 := fullMask 1 box265 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box265 ||| a) eq44
private noncomputable def box266 : List (Fin 29) := [4,8,12,14,17,19,26]
private noncomputable def box267 : List (Fin 29) := [4,8,11,16,20,22,23]
private noncomputable def box268 : List (Fin 29) := [3,8,12,13,18,22,25]
private noncomputable def box269 : List (Fin 29) := [4,7,13,14,17,21,25]
private noncomputable def box270 : List (Fin 29) := [3,7,12,14,17,23,25]
private noncomputable def box271 : List (Fin 29) := [3,7,10,14,17,21,27]
private noncomputable def box272 : List (Fin 29) := [3,5,11,16,18,21,27]
private noncomputable def box273 : List (Fin 29) := [5,8,13,16,19,20,23]
private noncomputable def box274 : List (Fin 29) := [3,7,11,14,19,22,25]
private noncomputable def box275 : List (Fin 29) := [3,7,12,17,20,21,24]
private noncomputable def box276 : List (Fin 29) := [4,9,12,17,18,21,23]
private noncomputable def box277 : List (Fin 29) := [4,8,13,16,19,21,23]
private noncomputable def box278 : List (Fin 29) := [3,5,12,17,20,22,25]
private noncomputable def box279 : List (Fin 29) := [5,8,12,15,17,20,24]
private noncomputable def box280 : List (Fin 29) := [4,8,12,16,18,19,25]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(29,box266),(1015,box265),(174,box14),(725,box15),(377,box267),(29,box268),(58,box269),(29,box270),(116,box18),(116,box271),(29,box272),(58,box273),(493,box274),(203,box275),(116,box276),(319,box277),(116,box278),(87,box279),(116,box280)] [] 1015
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box281 : List (Fin 29) := [4,6,11,13,17,20,21]
private noncomputable def pos48 := box281 :: pos46
private noncomputable def neg48 := box281 :: neg9
private noncomputable def mask48 := fullMask 1 box281 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box281 ||| a) eq46
private noncomputable def box282 : List (Fin 29) := [2,8,9,14,15,25,28]
private noncomputable def box283 : List (Fin 29) := [2,7,10,12,19,23,27]
private noncomputable def box284 : List (Fin 29) := [3,8,10,15,17,19,28]
private noncomputable def box285 : List (Fin 29) := [2,5,10,14,19,22,28]
private noncomputable def box286 : List (Fin 29) := [2,7,12,15,18,23,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(145,box54),(203,box281),(29,box17),(29,box282),(174,box15),(116,box283),(58,box18),(29,box284),(29,box285),(29,box286)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box287 : List (Fin 29) := [2,7,11,12,16,21,23]
private noncomputable def pos50 := box287 :: pos48
private noncomputable def neg50 := box287 :: neg9
private noncomputable def mask50 : Nat := unionDigits% 29 1 1 mask16 [0,6,10,14,17,19,28] [6,7,9,11,15,19,20] [2,3,6,11,17,22,28] [3,4,7,11,17,22,24] [2,6,8,12,14,19,26] [1,2,6,10,15,26,28] [4,6,11,13,17,20,21] [2,7,11,12,16,21,23]
private theorem cached50 : fullMask 1 box287 ||| mask48 = mask50 := by decide +kernel
private theorem eq50 : fullUnion 1 pos50 = mask50 := (congrArg (fun a => fullMask 1 box287 ||| a) eq48).trans cached50
private noncomputable def box288 : List (Fin 29) := [4,6,10,15,18,19,28]
private noncomputable def box289 : List (Fin 29) := [3,7,10,15,16,20,28]
private noncomputable def box290 : List (Fin 29) := [4,6,9,15,19,20,27]
private noncomputable def box291 : List (Fin 29) := [1,5,8,14,20,25,28]
private noncomputable def box292 : List (Fin 29) := [1,6,10,15,20,22,28]
private noncomputable def box293 : List (Fin 29) := [3,6,10,13,16,22,28]
private noncomputable def box294 : List (Fin 29) := [3,6,10,14,18,22,26]
private noncomputable def box295 : List (Fin 29) := [4,7,13,15,17,20,25]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(116,box54),(203,box287),(87,box288),(29,box289),(29,box290),(174,box15),(58,box16),(29,box291),(29,box292),(29,box293),(29,box294),(29,box295)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box296 : List (Fin 29) := [2,4,9,15,17,21,25]
private noncomputable def pos52 := box296 :: pos50
private noncomputable def neg52 := box296 :: neg9
private noncomputable def mask52 := fullMask 1 box296 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box296 ||| a) eq50
private noncomputable def box297 : List (Fin 29) := [1,5,10,16,20,23,27]
private noncomputable def box298 : List (Fin 29) := [1,5,11,13,20,23,28]
private noncomputable def box299 : List (Fin 29) := [1,5,11,14,19,24,27]
private noncomputable def box300 : List (Fin 29) := [3,6,8,14,19,21,28]
private noncomputable def box301 : List (Fin 29) := [3,7,8,12,18,22,28]
private noncomputable def box302 : List (Fin 29) := [5,8,11,14,19,20,24]
private noncomputable def box303 : List (Fin 29) := [3,8,11,12,19,20,27]
private noncomputable def box304 : List (Fin 29) := [3,7,11,13,18,20,27]
private noncomputable def box305 : List (Fin 29) := [5,7,10,11,18,20,28]
private noncomputable def box306 : List (Fin 29) := [5,6,8,11,19,22,28]
private noncomputable def box307 : List (Fin 29) := [1,6,11,16,20,21,28]
private noncomputable def box308 : List (Fin 29) := [3,6,8,13,18,22,28]
private noncomputable def box309 : List (Fin 29) := [3,6,7,11,20,24,28]
private noncomputable def box310 : List (Fin 29) := [1,6,10,19,20,23,26]
private noncomputable def box311 : List (Fin 29) := [3,8,11,14,19,22,24]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(29,box297),(29,box298),(29,box299),(406,box15),(406,box18),(29,box54),(58,box300),(87,box301),(609,box296),(29,box302),(116,box303),(29,box304),(29,box305),(58,box306),(145,box307),(145,box308),(58,box309),(145,box310),(87,box311)] [] 609
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box312 : List (Fin 29) := [1,6,11,15,18,20,24]
private noncomputable def pos54 := box312 :: pos52
private noncomputable def neg54 := box312 :: neg9
private noncomputable def mask54 := fullMask 1 box312 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box312 ||| a) eq52
private noncomputable def box313 : List (Fin 29) := [3,5,9,13,19,21,28]
private noncomputable def box314 : List (Fin 29) := [3,5,7,13,19,23,28]
private noncomputable def box315 : List (Fin 29) := [2,7,9,14,17,23,27]
private noncomputable def box316 : List (Fin 29) := [4,8,10,12,17,21,26]
private noncomputable def box317 : List (Fin 29) := [4,7,10,13,17,21,26]
private noncomputable def box318 : List (Fin 29) := [2,5,8,16,19,22,28]
private noncomputable def box319 : List (Fin 29) := [2,4,10,12,21,23,28]
private noncomputable def box320 : List (Fin 29) := [2,5,8,13,17,25,28]
private noncomputable def box321 : List (Fin 29) := [3,8,12,13,16,23,25]
private noncomputable def box322 : List (Fin 29) := [3,5,10,13,17,23,27]
private noncomputable def box323 : List (Fin 29) := [3,8,10,14,16,19,28]
private noncomputable def box324 : List (Fin 29) := [3,4,10,12,19,25,27]
private noncomputable def box325 : List (Fin 29) := [2,4,12,14,19,22,28]
private noncomputable def box326 : List (Fin 29) := [2,7,10,13,18,22,27]
private noncomputable def box327 : List (Fin 29) := [2,7,8,14,21,22,27]
private noncomputable def box328 : List (Fin 29) := [4,8,10,14,17,21,25]
private noncomputable def box329 : List (Fin 29) := [3,7,9,14,16,22,27]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(5452,box15),(12992,box312),(1682,box313),(754,box314),(2262,box315),(2436,box316),(3016,box317),(2900,box318),(3016,box18),(4843,box319),(1015,box320),(4524,box54),(928,box321),(1189,box322),(174,box323),(145,box324),(1624,box325),(261,box326),(87,box327),(928,box328),(3596,box329)] [] 12992
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box330 : List (Fin 29) := [1,3,10,15,19,22,26]
private noncomputable def pos56 := box330 :: pos54
private noncomputable def neg56 := box330 :: neg9
private noncomputable def mask56 := fullMask 1 box330 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box330 ||| a) eq54
private noncomputable def box331 : List (Fin 29) := [4,6,7,14,18,21,28]
private noncomputable def box332 : List (Fin 29) := [2,6,9,12,17,23,28]
private noncomputable def box333 : List (Fin 29) := [4,8,11,15,16,20,25]
private noncomputable def box334 : List (Fin 29) := [5,8,11,14,17,20,24]
private noncomputable def box335 : List (Fin 29) := [6,7,10,15,17,20,25]
private noncomputable def box336 : List (Fin 29) := [4,8,11,14,16,21,25]
private noncomputable def box337 : List (Fin 29) := [2,6,8,12,21,23,27]
private noncomputable def box338 : List (Fin 29) := [2,4,8,14,20,23,28]
private noncomputable def box339 : List (Fin 29) := [2,8,12,14,20,21,25]
private noncomputable def box340 : List (Fin 29) := [5,7,11,13,17,21,25]
private noncomputable def box341 : List (Fin 29) := [2,7,8,13,17,23,28]
private noncomputable def box342 : List (Fin 29) := [1,6,8,13,18,25,28]
private noncomputable def box343 : List (Fin 29) := [3,6,8,11,17,23,28]
private noncomputable def box344 : List (Fin 29) := [4,6,11,15,17,22,25]
private noncomputable def box345 : List (Fin 29) := [6,7,11,12,18,21,25]
private noncomputable def box346 : List (Fin 29) := [2,5,7,11,21,24,28]
private noncomputable def box347 : List (Fin 29) := [4,8,11,16,17,19,25]
private noncomputable def box348 : List (Fin 29) := [4,6,11,17,20,21,24]
private noncomputable def box349 : List (Fin 29) := [2,6,7,12,18,25,28]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(145,box331),(551,box15),(261,box332),(783,box330),(232,box333),(29,box334),(29,box335),(29,box336),(29,box337),(174,box338),(174,box339),(174,box340),(58,box341),(261,box18),(29,box342),(29,box343),(29,box344),(29,box345),(58,box346),(29,box347),(174,box348),(58,box349)] [] 812
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box350 : List (Fin 29) := [2,6,7,12,17,20,28]
private noncomputable def pos58 := box350 :: pos56
private noncomputable def neg58 := box350 :: neg9
private noncomputable def mask58 := fullMask 1 box350 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box350 ||| a) eq56
private noncomputable def box351 : List (Fin 29) := [2,8,12,16,17,23,24]
private noncomputable def box352 : List (Fin 29) := [1,5,10,16,20,24,26]
private noncomputable def box353 : List (Fin 29) := [1,4,10,17,22,24,26]
private noncomputable def box354 : List (Fin 29) := [4,5,11,14,18,21,26]
private noncomputable def box355 : List (Fin 29) := [5,10,11,13,15,19,25]
private noncomputable def box356 : List (Fin 29) := [1,4,11,15,19,23,28]
private noncomputable def box357 : List (Fin 29) := [4,8,10,14,15,22,25]
private noncomputable def box358 : List (Fin 29) := [4,9,10,14,15,21,25]
private noncomputable def box359 : List (Fin 29) := [1,6,11,16,19,23,26]
private noncomputable def box360 : List (Fin 29) := [1,5,11,16,18,23,27]
private noncomputable def box361 : List (Fin 29) := [3,8,13,16,19,20,23]
private noncomputable def box362 : List (Fin 29) := [3,8,10,11,19,23,25]
private noncomputable def box363 : List (Fin 29) := [3,9,11,15,18,22,23]
private noncomputable def box364 : List (Fin 29) := [3,5,8,14,19,23,26]
private noncomputable def box365 : List (Fin 29) := [3,9,11,14,19,22,23]
private noncomputable def box366 : List (Fin 29) := [4,10,13,17,18,19,22]
private noncomputable def box367 : List (Fin 29) := [2,4,10,15,19,23,27]
private noncomputable def box368 : List (Fin 29) := [2,8,11,13,19,21,26]
private noncomputable def box369 : List (Fin 29) := [1,4,10,16,21,23,27]
private noncomputable def box370 : List (Fin 29) := [4,8,11,15,16,21,24]
private noncomputable def box371 : List (Fin 29) := [1,8,13,15,19,22,25]
private noncomputable def box372 : List (Fin 29) := [3,10,13,15,19,21,22]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(3480,box351),(188355,box350),(45994,box17),(22765,box18),(19140,box352),(4640,box353),(72413,box54),(46922,box354),(4959,box355),(22765,box356),(5858,box357),(50402,box358),(22765,box359),(12934,box360),(112085,box15),(3625,box361),(18966,box362),(24534,box363),(15080,box364),(24099,box365),(14645,box366),(11890,box367),(7395,box368),(28217,box369),(25781,box370),(58522,box371),(6409,box372)] [] 211120
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box373 : List (Fin 29) := [3,8,12,14,18,20,22]
private noncomputable def pos60 := box373 :: pos58
private noncomputable def neg60 := box373 :: neg9
private noncomputable def mask60 := fullMask 1 box373 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box373 ||| a) eq58
private noncomputable def box374 : List (Fin 29) := [1,6,11,15,19,23,26]
private noncomputable def box375 : List (Fin 29) := [4,7,9,14,17,21,25]
private noncomputable def box376 : List (Fin 29) := [2,7,10,14,17,20,28]
private noncomputable def box377 : List (Fin 29) := [2,4,7,13,19,25,27]
private noncomputable def box378 : List (Fin 29) := [2,4,7,10,20,25,28]
private noncomputable def box379 : List (Fin 29) := [2,5,6,11,21,24,28]
private noncomputable def box380 : List (Fin 29) := [2,6,12,16,19,22,24]
private noncomputable def box381 : List (Fin 29) := [2,6,11,15,17,21,27]
private noncomputable def box382 : List (Fin 29) := [2,6,9,16,17,22,27]
private noncomputable def box383 : List (Fin 29) := [3,8,10,16,17,21,24]
private noncomputable def box384 : List (Fin 29) := [4,7,10,11,17,21,26]
private noncomputable def box385 : List (Fin 29) := [2,4,9,15,21,23,26]
private noncomputable def box386 : List (Fin 29) := [1,5,11,16,19,21,28]
private noncomputable def box387 : List (Fin 29) := [2,8,12,16,17,20,25]
private noncomputable def box388 : List (Fin 29) := [2,5,9,13,16,23,28]
private noncomputable def box389 : List (Fin 29) := [5,8,10,12,17,19,25]
private noncomputable def box390 : List (Fin 29) := [1,4,10,11,19,25,28]
private noncomputable def box391 : List (Fin 29) := [1,8,11,14,16,22,27]
private noncomputable def box392 : List (Fin 29) := [1,4,7,13,21,24,28]
private noncomputable def box393 : List (Fin 29) := [3,9,10,15,17,19,25]
private noncomputable def box394 : List (Fin 29) := [4,6,10,15,17,21,25]
private noncomputable def box395 : List (Fin 29) := [2,5,10,13,17,23,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(42601,box373),(36859,box15),(11629,box54),(30943,box374),(18908,box18),(3944,box375),(1044,box376),(29,box377),(19604,box378),(5771,box379),(493,box380),(8816,box381),(9947,box382),(5046,box383),(4640,box384),(1276,box385),(7250,box386),(4147,box387),(7250,box388),(1247,box389),(7250,box390),(2726,box391),(19227,box392),(8120,box393),(11426,box394),(9019,box395)] [] 67396
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box396 : List (Fin 29) := [1,5,8,11,19,23,27]
private noncomputable def box397 : List (Fin 29) := [1,5,7,14,17,25,26]
private noncomputable def box398 : List (Fin 29) := [1,4,10,17,21,23,24]
private noncomputable def box399 : List (Fin 29) := [0,5,12,16,18,21,28]
private noncomputable def box400 : List (Fin 29) := [0,5,13,14,19,21,28]
private noncomputable def box401 : List (Fin 29) := [0,5,13,16,21,22,25]
private noncomputable def box402 : List (Fin 29) := [0,5,11,14,17,24,27]
private noncomputable def box403 : List (Fin 29) := [2,3,12,15,16,24,26]
private noncomputable def box404 : List (Fin 29) := [2,3,14,16,18,22,25]
private noncomputable def box405 : List (Fin 29) := [2,3,13,16,19,22,25]
private noncomputable def box406 : List (Fin 29) := [4,8,9,12,15,17,26]
private noncomputable def box407 : List (Fin 29) := [4,7,9,10,15,20,26]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(174,box396),(58,box397),(87,box398),(58,box399),(87,box400),(29,box401),(29,box402),(29,box403),(29,box404),(87,box405),(116,box406),(58,box407)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask60 pos60 neg9 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg9 := SignCertificate.splitExcludes box373 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg9 := SignCertificate.splitExcludes box350 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg9 := SignCertificate.splitExcludes box330 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg9 := SignCertificate.splitExcludes box312 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg9 := SignCertificate.splitExcludes box296 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg9 := SignCertificate.splitExcludes box287 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg9 := SignCertificate.splitExcludes box281 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg9 := SignCertificate.splitExcludes box265 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg9 := SignCertificate.splitExcludes box256 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg9 := SignCertificate.splitExcludes box242 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg9 := SignCertificate.splitExcludes box229 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box221 (by decide) ok40 ok39
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box86 (by decide) ok38 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box78 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box71 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box66 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box55 (by decide) ok12 ok11
private noncomputable def box408 : List (Fin 29) := [0,4,12,15,19,20,27]
private noncomputable def pos63 := box408 :: pos9
private noncomputable def neg63 := box408 :: neg0
private noncomputable def mask63 := fullMask 1 box408 ||| mask9
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box408 ||| a) eq9
private noncomputable def box409 : List (Fin 29) := [2,3,6,10,18,23,26]
private noncomputable def pos64 := box409 :: pos9
private noncomputable def neg64 := box409 :: neg63
private noncomputable def mask64 := fullMask 1 box409 ||| mask9
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box409 ||| a) eq9
private noncomputable def box410 : List (Fin 29) := [2,7,10,14,16,24,28]
private noncomputable def box411 : List (Fin 29) := [5,8,12,15,17,20,25]
private noncomputable def box412 : List (Fin 29) := [6,9,11,15,17,21,24]
private noncomputable def box413 : List (Fin 29) := [4,7,8,14,17,22,28]
private noncomputable def box414 : List (Fin 29) := [6,7,8,15,16,22,28]
private noncomputable def box415 : List (Fin 29) := [6,8,11,14,16,22,25]
private noncomputable def box416 : List (Fin 29) := [6,8,10,14,17,22,25]
private noncomputable def box417 : List (Fin 29) := [1,8,11,16,17,24,28]
private noncomputable def box418 : List (Fin 29) := [6,8,12,14,17,22,24]
private noncomputable def box419 : List (Fin 29) := [3,5,11,14,17,22,28]
private noncomputable def box420 : List (Fin 29) := [4,7,14,16,17,21,25]
private noncomputable def box421 : List (Fin 29) := [5,9,11,13,17,22,25]
private noncomputable def box422 : List (Fin 29) := [5,9,11,15,17,22,24]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(145,box410),(4118,box409),(29,box411),(1044,box14),(3828,box408),(116,box412),(377,box413),(232,box414),(1305,box415),(957,box416),(928,box417),(435,box418),(2581,box15),(145,box18),(435,box419),(464,box420),(464,box421),(58,box422)] [] 4263
private theorem checked65 : leaf65.checkCount tally 6 376740 mask9 pos9 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos9 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq9 checked65
private noncomputable def box423 : List (Fin 29) := [2,5,7,11,16,23,26]
private noncomputable def pos66 := box423 :: pos64
private noncomputable def neg66 := box423 :: neg63
private noncomputable def mask66 := fullMask 1 box423 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box423 ||| a) eq64
private noncomputable def box424 : List (Fin 29) := [3,6,9,14,17,22,28]
private noncomputable def box425 : List (Fin 29) := [6,8,10,13,18,22,25]
private noncomputable def box426 : List (Fin 29) := [3,8,13,15,17,22,25]
private noncomputable def box427 : List (Fin 29) := [4,7,10,16,18,22,25]
private noncomputable def box428 : List (Fin 29) := [5,8,10,14,18,21,25]
private noncomputable def box429 : List (Fin 29) := [3,8,14,17,19,21,24]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(87,box17),(174,box408),(58,box424),(203,box423),(58,box14),(87,box15),(58,box425),(29,box426),(29,box427),(29,box428),(29,box429)] [] 203
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box430 : List (Fin 29) := [1,3,7,12,16,22,28]
private noncomputable def pos68 := box430 :: pos66
private noncomputable def neg68 := box430 :: neg63
private noncomputable def mask68 : Nat := unionDigits% 29 1 1 seedMask [1,4,8,12,19,21,25] [3,7,10,11,15,19,21] [3,4,6,8,14,20,28] [1,5,8,12,16,22,25] [0,3,8,16,22,25,26] [2,3,6,10,18,23,26] [2,5,7,11,16,23,26] [1,3,7,12,16,22,28]
private theorem cached68 : fullMask 1 box430 ||| mask66 = mask68 := by decide +kernel
private theorem eq68 : fullUnion 1 pos68 = mask68 := (congrArg (fun a => fullMask 1 box430 ||| a) eq66).trans cached68
private noncomputable def box431 : List (Fin 29) := [2,6,10,16,20,24,26]
private noncomputable def box432 : List (Fin 29) := [6,8,10,14,17,21,25]
private noncomputable def box433 : List (Fin 29) := [2,8,11,15,21,23,25]
private noncomputable def box434 : List (Fin 29) := [4,9,11,15,18,21,24]
private noncomputable def box435 : List (Fin 29) := [2,8,11,16,20,21,26]
private noncomputable def box436 : List (Fin 29) := [4,6,10,17,18,21,26]
private noncomputable def box437 : List (Fin 29) := [5,6,11,15,17,23,25]
private noncomputable def box438 : List (Fin 29) := [4,6,11,14,19,23,25]
private noncomputable def box439 : List (Fin 29) := [5,8,10,15,19,20,25]
private noncomputable def box440 : List (Fin 29) := [2,8,10,15,19,23,26]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(232,box430),(29,box431),(145,box15),(58,box432),(29,box433),(29,box434),(58,box435),(29,box436),(29,box437),(58,box408),(58,box438),(29,box16),(29,box439),(58,box440)] [(29,box0)] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box441 : List (Fin 29) := [2,5,6,10,17,21,28]
private noncomputable def pos70 := box441 :: pos68
private noncomputable def neg70 := box441 :: neg63
private noncomputable def mask70 := fullMask 1 box441 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box441 ||| a) eq68
private noncomputable def box442 : List (Fin 29) := [3,9,11,16,19,20,25]
private noncomputable def box443 : List (Fin 29) := [3,7,11,14,19,23,25]
private noncomputable def box444 : List (Fin 29) := [4,8,11,18,19,22,23]
private noncomputable def box445 : List (Fin 29) := [4,8,9,15,18,23,25]
private noncomputable def box446 : List (Fin 29) := [3,7,9,13,19,22,27]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(29,box17),(203,box441),(116,box18),(29,box14),(87,box16),(29,box442),(29,box443),(87,box264),(29,box444),(87,box15),(29,box445),(29,box446),(58,box408)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box447 : List (Fin 29) := [2,3,8,15,19,21,25]
private noncomputable def pos72 := box447 :: pos70
private noncomputable def neg72 := box447 :: neg63
private noncomputable def mask72 := fullMask 1 box447 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box447 ||| a) eq70
private noncomputable def box448 : List (Fin 29) := [4,8,11,15,20,22,23]
private noncomputable def box449 : List (Fin 29) := [6,8,10,11,17,22,27]
private noncomputable def box450 : List (Fin 29) := [4,7,10,11,18,22,28]
private noncomputable def box451 : List (Fin 29) := [4,6,11,14,16,20,28]
private noncomputable def box452 : List (Fin 29) := [5,6,10,12,16,22,28]
private noncomputable def box453 : List (Fin 29) := [4,6,10,15,17,22,26]
private noncomputable def box454 : List (Fin 29) := [4,6,11,15,17,21,26]
private noncomputable def box455 : List (Fin 29) := [1,6,11,14,20,23,28]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(29,box448),(203,box447),(145,box18),(203,box15),(29,box449),(58,box450),(29,box451),(29,box452),(29,box453),(29,box454),(29,box408),(29,box455)] [] 203
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box456 : List (Fin 29) := [2,7,8,11,17,22,25]
private noncomputable def pos74 := box456 :: pos72
private noncomputable def neg74 := box456 :: neg63
private noncomputable def mask74 := fullMask 1 box456 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box456 ||| a) eq72
private noncomputable def box457 : List (Fin 29) := [2,6,8,18,21,22,28]
private noncomputable def box458 : List (Fin 29) := [3,6,10,14,16,22,28]
private noncomputable def box459 : List (Fin 29) := [5,8,12,15,17,21,23]
private noncomputable def box460 : List (Fin 29) := [4,6,8,15,16,23,28]
private noncomputable def box461 : List (Fin 29) := [3,5,9,16,20,24,26]
private noncomputable def box462 : List (Fin 29) := [1,6,13,16,22,23,26]
private noncomputable def box463 : List (Fin 29) := [5,6,14,17,19,22,23]
private noncomputable def box464 : List (Fin 29) := [5,6,9,13,18,23,26]
private noncomputable def box465 : List (Fin 29) := [4,6,10,18,21,22,24]
private noncomputable def box466 : List (Fin 29) := [3,6,12,15,18,21,26]
private noncomputable def box467 : List (Fin 29) := [3,5,13,16,19,21,26]
private noncomputable def box468 : List (Fin 29) := [3,6,10,16,20,21,26]
private noncomputable def box469 : List (Fin 29) := [5,6,10,15,17,21,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(116,box457),(1943,box458),(2523,box17),(58,box459),(5307,box408),(1914,box18),(6902,box456),(145,box460),(203,box461),(290,box462),(522,box463),(696,box464),(406,box465),(3770,box15),(754,box466),(1015,box467),(1392,box468),(638,box469)] [] 6902
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box470 : List (Fin 29) := [3,6,8,11,17,22,25]
private noncomputable def pos76 := box470 :: pos74
private noncomputable def neg76 := box470 :: neg63
private noncomputable def mask76 := fullMask 1 box470 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box470 ||| a) eq74
private noncomputable def box471 : List (Fin 29) := [4,5,9,15,20,23,26]
private noncomputable def box472 : List (Fin 29) := [2,5,10,18,22,23,26]
private noncomputable def box473 : List (Fin 29) := [2,9,10,15,19,22,26]
private noncomputable def box474 : List (Fin 29) := [2,8,10,14,19,23,26]
private noncomputable def box475 : List (Fin 29) := [5,7,10,16,18,21,24]
private noncomputable def box476 : List (Fin 29) := [2,6,10,16,18,21,28]
private noncomputable def box477 : List (Fin 29) := [2,7,11,16,20,21,26]
private noncomputable def box478 : List (Fin 29) := [2,5,10,16,20,25,26]
private noncomputable def box479 : List (Fin 29) := [2,8,10,16,21,23,25]
private noncomputable def box480 : List (Fin 29) := [2,5,10,14,21,23,27]
private noncomputable def box481 : List (Fin 29) := [2,4,9,17,21,23,28]
private noncomputable def box482 : List (Fin 29) := [2,7,9,15,20,21,28]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(203,box17),(29,box471),(1131,box470),(986,box408),(783,box15),(667,box18),(58,box472),(29,box473),(290,box474),(232,box475),(145,box476),(87,box477),(58,box478),(29,box479),(58,box480),(87,box481),(174,box482)] [] 1218
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box483 : List (Fin 29) := [4,7,9,12,15,18,22]
private noncomputable def pos78 := box483 :: pos76
private noncomputable def neg78 := box483 :: neg63
private noncomputable def mask78 := fullMask 1 box483 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box483 ||| a) eq76
private noncomputable def box484 : List (Fin 29) := [2,5,11,16,19,23,26]
private noncomputable def box485 : List (Fin 29) := [2,8,11,13,20,24,25]
private noncomputable def box486 : List (Fin 29) := [1,6,8,16,20,24,28]
private noncomputable def box487 : List (Fin 29) := [2,6,12,16,17,23,26]
private noncomputable def box488 : List (Fin 29) := [1,6,8,13,20,26,28]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(116,box484),(203,box17),(232,box483),(29,box485),(116,box486),(29,box15),(58,box487),(29,box408),(29,box488)] [] 203
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box489 : List (Fin 29) := [1,4,11,14,16,22,25]
private noncomputable def pos80 := box489 :: pos78
private noncomputable def neg80 := box489 :: neg63
private noncomputable def mask80 := fullMask 1 box489 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box489 ||| a) eq78
private noncomputable def box490 : List (Fin 29) := [1,5,13,15,20,24,26]
private noncomputable def box491 : List (Fin 29) := [2,6,9,16,20,23,26]
private noncomputable def box492 : List (Fin 29) := [2,7,8,14,18,23,28]
private noncomputable def box493 : List (Fin 29) := [2,8,10,14,19,22,26]
private noncomputable def box494 : List (Fin 29) := [3,7,10,12,17,21,28]
private noncomputable def box495 : List (Fin 29) := [2,5,10,18,19,23,26]
private noncomputable def box496 : List (Fin 29) := [2,7,8,12,19,24,28]
private noncomputable def box497 : List (Fin 29) := [2,6,8,13,19,24,28]
private noncomputable def box498 : List (Fin 29) := [3,6,8,15,19,21,28]
private noncomputable def box499 : List (Fin 29) := [5,8,10,15,19,21,23]
private noncomputable def box500 : List (Fin 29) := [2,8,12,13,19,21,26]
private noncomputable def box501 : List (Fin 29) := [3,7,10,17,18,20,26]
private noncomputable def box502 : List (Fin 29) := [3,7,8,15,20,23,26]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(232,box490),(1682,box491),(899,box408),(2958,box15),(377,box492),(58,box493),(3886,box489),(1943,box494),(319,box495),(493,box496),(174,box497),(870,box498),(551,box499),(493,box500),(203,box501),(841,box502)] [] 3857
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box503 : List (Fin 29) := [1,3,7,10,17,26,28]
private noncomputable def pos82 := box503 :: pos80
private noncomputable def neg82 := box503 :: neg63
private noncomputable def mask82 := fullMask 1 box503 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box503 ||| a) eq80
private noncomputable def box504 : List (Fin 29) := [2,6,13,17,18,22,25]
private noncomputable def box505 : List (Fin 29) := [6,8,9,15,20,22,23]
private noncomputable def box506 : List (Fin 29) := [4,8,9,14,19,23,24]
private noncomputable def box507 : List (Fin 29) := [4,8,9,13,18,23,25]
private noncomputable def box508 : List (Fin 29) := [5,6,12,14,18,21,24]
private noncomputable def box509 : List (Fin 29) := [2,8,11,14,18,23,25]
private noncomputable def box510 : List (Fin 29) := [4,6,11,14,19,21,25]
private noncomputable def box511 : List (Fin 29) := [6,8,11,15,16,21,23]
private noncomputable def box512 : List (Fin 29) := [4,8,11,14,19,21,23]
private noncomputable def box513 : List (Fin 29) := [5,8,11,14,16,20,24]
private noncomputable def box514 : List (Fin 29) := [2,5,13,16,21,22,25]
private noncomputable def box515 : List (Fin 29) := [2,6,13,15,18,23,25]
private noncomputable def box516 : List (Fin 29) := [2,6,12,16,19,22,25]
private noncomputable def box517 : List (Fin 29) := [2,9,12,14,19,22,24]
private noncomputable def box518 : List (Fin 29) := [2,9,12,16,20,22,23]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(1015,box408),(145,box504),(2030,box503),(116,box505),(174,box506),(145,box507),(174,box508),(319,box509),(435,box510),(812,box511),(261,box512),(203,box513),(638,box514),(87,box515),(1015,box15),(261,box516),(464,box517),(116,box518)] [] 2030
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box519 : List (Fin 29) := [1,4,11,16,20,21,25]
private noncomputable def pos84 := box519 :: pos82
private noncomputable def neg84 := box519 :: neg63
private noncomputable def mask84 : Nat := unionDigits% 29 1 1 mask68 [2,5,6,10,17,21,28] [2,3,8,15,19,21,25] [2,7,8,11,17,22,25] [3,6,8,11,17,22,25] [4,7,9,12,15,18,22] [1,4,11,14,16,22,25] [1,3,7,10,17,26,28] [1,4,11,16,20,21,25]
private theorem cached84 : fullMask 1 box519 ||| mask82 = mask84 := by decide +kernel
private theorem eq84 : fullUnion 1 pos84 = mask84 := (congrArg (fun a => fullMask 1 box519 ||| a) eq82).trans cached84
private noncomputable def box520 : List (Fin 29) := [3,8,10,14,18,19,26]
private noncomputable def box521 : List (Fin 29) := [3,7,10,15,17,23,25]
private noncomputable def box522 : List (Fin 29) := [3,6,7,15,17,23,28]
private noncomputable def box523 : List (Fin 29) := [3,6,8,12,19,22,28]
private noncomputable def box524 : List (Fin 29) := [3,6,8,15,17,21,28]
private noncomputable def box525 : List (Fin 29) := [2,6,10,12,17,23,28]
private noncomputable def box526 : List (Fin 29) := [2,6,9,14,15,24,28]
private noncomputable def box527 : List (Fin 29) := [2,7,10,13,19,22,26]
private noncomputable def box528 : List (Fin 29) := [3,5,8,15,18,23,27]
private noncomputable def box529 : List (Fin 29) := [3,7,8,15,17,22,27]
private noncomputable def box530 : List (Fin 29) := [2,7,9,15,18,23,26]
private noncomputable def box531 : List (Fin 29) := [5,8,10,14,15,23,24]
private noncomputable def box532 : List (Fin 29) := [5,8,11,15,17,19,23]
private noncomputable def box533 : List (Fin 29) := [3,7,8,12,17,23,28]
private noncomputable def box534 : List (Fin 29) := [3,6,10,14,17,22,26]
private noncomputable def box535 : List (Fin 29) := [2,8,10,15,16,23,26]
private noncomputable def box536 : List (Fin 29) := [2,8,12,14,15,19,28]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(464,box15),(145,box18),(29,box520),(29,box521),(29,box408),(580,box519),(58,box522),(203,box523),(29,box524),(116,box525),(87,box526),(232,box527),(58,box528),(58,box529),(58,box530),(58,box531),(29,box532),(29,box533),(116,box534),(29,box535),(87,box536)] [] 609
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box537 : List (Fin 29) := [5,8,9,11,15,21,24]
private noncomputable def pos86 := box537 :: pos84
private noncomputable def neg86 := box537 :: neg63
private noncomputable def mask86 := fullMask 1 box537 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box537 ||| a) eq84
private noncomputable def box538 : List (Fin 29) := [2,6,10,17,19,22,25]
private noncomputable def box539 : List (Fin 29) := [2,6,10,16,17,22,26]
private noncomputable def box540 : List (Fin 29) := [2,6,11,14,17,22,26]
private noncomputable def box541 : List (Fin 29) := [1,4,8,16,19,25,28]
private noncomputable def box542 : List (Fin 29) := [3,7,11,15,17,20,25]
private noncomputable def box543 : List (Fin 29) := [3,7,11,17,18,21,23]
private noncomputable def box544 : List (Fin 29) := [2,4,7,13,20,25,28]
private noncomputable def box545 : List (Fin 29) := [2,6,10,14,20,23,25]
private noncomputable def box546 : List (Fin 29) := [2,5,8,13,20,22,28]
private noncomputable def box547 : List (Fin 29) := [3,6,9,13,18,22,26]
private noncomputable def box548 : List (Fin 29) := [1,6,10,12,18,23,28]
private noncomputable def box549 : List (Fin 29) := [2,5,10,13,17,22,28]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(87,box537),(58,box15),(87,box18),(58,box17),(87,box408),(29,box538),(29,box539),(29,box540),(87,box541),(29,box542),(58,box543),(29,box544),(29,box545),(29,box546),(58,box547),(29,box548),(29,box549)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box550 : List (Fin 29) := [1,7,13,14,18,22,25]
private noncomputable def box551 : List (Fin 29) := [1,7,12,17,21,22,23]
private noncomputable def box552 : List (Fin 29) := [1,7,12,14,16,22,26]
private noncomputable def box553 : List (Fin 29) := [2,7,10,12,15,24,26]
private noncomputable def box554 : List (Fin 29) := [2,7,10,12,18,24,25]
private noncomputable def box555 : List (Fin 29) := [1,5,6,11,22,26,28]
private noncomputable def box556 : List (Fin 29) := [1,5,6,16,21,23,28]
private noncomputable def box557 : List (Fin 29) := [6,9,11,14,17,18,21]
private noncomputable def box558 : List (Fin 29) := [0,6,10,18,21,24,26]
private noncomputable def box559 : List (Fin 29) := [0,6,11,14,20,23,27]
private noncomputable def box560 : List (Fin 29) := [0,5,15,20,21,23,25]
private noncomputable def box561 : List (Fin 29) := [2,3,9,15,20,22,28]
private noncomputable def box562 : List (Fin 29) := [2,3,9,13,20,23,28]
private noncomputable def box563 : List (Fin 29) := [1,3,10,17,20,23,27]
private noncomputable def box564 : List (Fin 29) := [2,3,11,16,17,22,28]
private noncomputable def box565 : List (Fin 29) := [4,5,8,16,17,21,26]
private noncomputable def box566 : List (Fin 29) := [4,5,10,13,19,21,25]
private noncomputable def box567 : List (Fin 29) := [1,4,7,11,22,25,28]
private noncomputable def box568 : List (Fin 29) := [3,8,10,15,16,22,23]
private noncomputable def box569 : List (Fin 29) := [2,7,8,11,16,23,28]
private noncomputable def box570 : List (Fin 29) := [3,8,11,14,15,19,25]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(1392,box550),(58,box551),(203,box552),(1363,box553),(928,box554),(812,box555),(870,box556),(1073,box557),(435,box558),(290,box559),(87,box560),(261,box561),(1392,box562),(522,box563),(203,box564),(1653,box565),(290,box566),(1740,box15),(1914,box408),(609,box567),(928,box568),(319,box569),(1160,box570)] [] 4466
private theorem checked88 : leaf88.checkCount tally 6 376740 mask86 pos86 neg63 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq86 checked88
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg63 := SignCertificate.splitExcludes box537 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg63 := SignCertificate.splitExcludes box519 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg63 := SignCertificate.splitExcludes box503 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg63 := SignCertificate.splitExcludes box489 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg63 := SignCertificate.splitExcludes box483 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg63 := SignCertificate.splitExcludes box470 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg63 := SignCertificate.splitExcludes box456 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg63 := SignCertificate.splitExcludes box447 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg63 := SignCertificate.splitExcludes box441 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg63 := SignCertificate.splitExcludes box430 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg63 := SignCertificate.splitExcludes box423 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos9 neg63 := SignCertificate.splitExcludes box409 (by decide) ok66 ok65
private noncomputable def box571 : List (Fin 29) := [2,6,8,15,16,20,23]
private noncomputable def pos89 := box571 :: pos63
private noncomputable def neg89 := box571 :: neg0
private noncomputable def mask89 := fullMask 1 box571 ||| mask63
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box571 ||| a) eq63
private noncomputable def box572 : List (Fin 29) := [3,7,10,12,19,21,28]
private noncomputable def box573 : List (Fin 29) := [3,8,10,11,19,22,28]
private noncomputable def box574 : List (Fin 29) := [3,6,11,14,19,22,26]
private noncomputable def box575 : List (Fin 29) := [3,4,11,16,19,22,28]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(29,box17),(87,box16),(232,box571),(203,box15),(29,box572),(58,box450),(29,box14),(29,box573),(58,box18),(29,box574),(58,box575)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask63 pos63 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos63 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq63 checked90
private noncomputable def box576 : List (Fin 29) := [3,6,8,11,15,18,25]
private noncomputable def pos91 := box576 :: pos89
private noncomputable def neg91 := box576 :: neg0
private noncomputable def mask91 : Nat := unionDigits% 29 1 1 seedMask [1,4,8,12,19,21,25] [3,7,10,11,15,19,21] [3,4,6,8,14,20,28] [1,5,8,12,16,22,25] [0,3,8,16,22,25,26] [0,4,12,15,19,20,27] [2,6,8,15,16,20,23] [3,6,8,11,15,18,25]
private theorem cached91 : fullMask 1 box576 ||| mask89 = mask91 := by decide +kernel
private theorem eq91 : fullUnion 1 pos91 = mask91 := (congrArg (fun a => fullMask 1 box576 ||| a) eq89).trans cached91
private noncomputable def box577 : List (Fin 29) := [1,5,13,17,19,23,28]
private noncomputable def box578 : List (Fin 29) := [2,5,9,16,21,22,28]
private noncomputable def box579 : List (Fin 29) := [2,5,10,16,19,22,28]
private noncomputable def box580 : List (Fin 29) := [2,7,10,18,20,22,26]
private noncomputable def box581 : List (Fin 29) := [1,7,13,17,20,22,27]
private noncomputable def box582 : List (Fin 29) := [2,4,10,16,20,23,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(58,box17),(58,box16),(87,box18),(232,box576),(29,box577),(87,box15),(58,box578),(29,box579),(58,box14),(29,box580),(58,box581),(87,box582)] [(29,box54)] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box583 : List (Fin 29) := [2,7,10,15,16,19,22]
private noncomputable def pos93 := box583 :: pos91
private noncomputable def neg93 := box583 :: neg0
private noncomputable def mask93 := fullMask 1 box583 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box583 ||| a) eq91
private noncomputable def box584 : List (Fin 29) := [2,6,8,11,21,26,28]
private noncomputable def box585 : List (Fin 29) := [4,6,8,12,18,23,28]
private noncomputable def box586 : List (Fin 29) := [4,6,9,12,16,23,28]
private noncomputable def box587 : List (Fin 29) := [5,6,8,16,19,23,26]
private noncomputable def box588 : List (Fin 29) := [3,6,11,13,19,23,26]
private noncomputable def box589 : List (Fin 29) := [1,6,8,17,20,25,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(29,box584),(87,box17),(261,box583),(174,box15),(116,box16),(58,box585),(29,box586),(29,box587),(29,box588),(29,box589)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box590 : List (Fin 29) := [4,6,7,11,16,20,23]
private noncomputable def pos95 := box590 :: pos93
private noncomputable def neg95 := box590 :: neg0
private noncomputable def mask95 := fullMask 1 box590 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box590 ||| a) eq93
private noncomputable def box591 : List (Fin 29) := [2,9,12,16,18,19,28]
private noncomputable def box592 : List (Fin 29) := [2,9,13,15,19,22,25]
private noncomputable def box593 : List (Fin 29) := [2,8,10,16,19,22,26]
private noncomputable def box594 : List (Fin 29) := [2,5,12,14,18,22,28]
private noncomputable def box595 : List (Fin 29) := [3,5,15,17,19,21,26]
private noncomputable def box596 : List (Fin 29) := [2,8,11,15,18,22,26]
private noncomputable def box597 : List (Fin 29) := [1,8,13,16,17,22,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(174,box17),(203,box590),(29,box591),(145,box15),(29,box592),(29,box593),(29,box594),(29,box595),(87,box596),(29,box597),(58,box18)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box598 : List (Fin 29) := [2,4,6,10,17,21,28]
private noncomputable def pos97 := box598 :: pos95
private noncomputable def neg97 := box598 :: neg0
private noncomputable def mask97 := fullMask 1 box598 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box598 ||| a) eq95
private noncomputable def box599 : List (Fin 29) := [2,6,8,17,20,23,27]
private noncomputable def box600 : List (Fin 29) := [1,5,13,16,20,22,28]
private noncomputable def box601 : List (Fin 29) := [1,8,13,15,19,22,27]
private noncomputable def box602 : List (Fin 29) := [2,8,12,15,19,20,27]
private noncomputable def box603 : List (Fin 29) := [3,8,13,15,17,20,26]
private noncomputable def box604 : List (Fin 29) := [3,8,13,16,19,20,25]
private noncomputable def box605 : List (Fin 29) := [6,8,11,15,19,20,24]
private noncomputable def box606 : List (Fin 29) := [1,8,11,13,20,24,27]
private noncomputable def box607 : List (Fin 29) := [3,5,10,17,20,22,26]
private noncomputable def box608 : List (Fin 29) := [3,5,10,15,20,23,26]
private noncomputable def box609 : List (Fin 29) := [1,8,15,18,20,23,25]
private noncomputable def box610 : List (Fin 29) := [3,8,11,15,18,22,25]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(58,box599),(87,box600),(174,box601),(87,box16),(783,box18),(1131,box598),(29,box602),(116,box603),(29,box604),(174,box605),(58,box606),(899,box15),(319,box14),(174,box607),(58,box608),(29,box609),(551,box610),(290,box443)] [] 1218
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box611 : List (Fin 29) := [2,5,8,11,13,19,28]
private noncomputable def pos99 := box611 :: pos97
private noncomputable def neg99 := box611 :: neg0
private noncomputable def mask99 := fullMask 1 box611 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box611 ||| a) eq97
private noncomputable def box612 : List (Fin 29) := [4,7,14,18,20,21,23]
private noncomputable def box613 : List (Fin 29) := [4,10,14,17,18,20,23]
private noncomputable def box614 : List (Fin 29) := [3,7,9,16,17,23,26]
private noncomputable def box615 : List (Fin 29) := [4,7,9,15,17,22,26]
private noncomputable def box616 : List (Fin 29) := [1,6,12,17,20,22,27]
private noncomputable def box617 : List (Fin 29) := [4,6,11,15,18,22,25]
private noncomputable def box618 : List (Fin 29) := [3,6,10,18,20,22,25]
private noncomputable def box619 : List (Fin 29) := [4,6,9,17,20,22,25]
private noncomputable def box620 : List (Fin 29) := [1,9,15,17,20,22,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(493,box17),(609,box611),(29,box612),(58,box613),(58,box614),(58,box615),(29,box616),(464,box18),(145,box617),(87,box15),(58,box618),(29,box16),(290,box619),(87,box14),(29,box620)] [] 609
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box621 : List (Fin 29) := [3,6,7,10,19,21,23]
private noncomputable def pos101 := box621 :: pos99
private noncomputable def neg101 := box621 :: neg0
private noncomputable def mask101 := fullMask 1 box621 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box621 ||| a) eq99
private noncomputable def box622 : List (Fin 29) := [2,5,11,13,16,25,28]
private noncomputable def box623 : List (Fin 29) := [4,8,11,14,16,20,26]
private noncomputable def box624 : List (Fin 29) := [2,8,12,15,17,24,25]
private noncomputable def box625 : List (Fin 29) := [2,8,14,16,17,19,28]
private noncomputable def box626 : List (Fin 29) := [1,10,14,15,16,22,28]
private noncomputable def box627 : List (Fin 29) := [2,8,11,15,17,21,27]
private noncomputable def box628 : List (Fin 29) := [2,8,12,14,16,22,27]
private noncomputable def box629 : List (Fin 29) := [2,8,14,15,17,20,27]
private noncomputable def box630 : List (Fin 29) := [1,8,11,16,17,22,28]
private noncomputable def box631 : List (Fin 29) := [1,9,14,15,17,22,27]
private noncomputable def box632 : List (Fin 29) := [2,5,14,15,20,22,26]
private noncomputable def box633 : List (Fin 29) := [2,4,11,14,18,24,28]
private noncomputable def box634 : List (Fin 29) := [2,8,13,15,18,22,25]
private noncomputable def box635 : List (Fin 29) := [4,5,12,15,17,22,26]
private noncomputable def box636 : List (Fin 29) := [2,9,12,15,17,21,26]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(232,box622),(145,box623),(1218,box621),(87,box624),(899,box15),(812,box16),(145,box625),(29,box626),(29,box627),(116,box628),(58,box629),(551,box630),(145,box631),(58,box632),(232,box633),(87,box634),(29,box635),(174,box636)] [] 1218
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box637 : List (Fin 29) := [1,3,6,15,19,23,26]
private noncomputable def pos103 := box637 :: pos101
private noncomputable def neg103 := box637 :: neg0
private noncomputable def mask103 := fullMask 1 box637 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box637 ||| a) eq101
private noncomputable def box638 : List (Fin 29) := [2,5,11,14,21,22,27]
private noncomputable def box639 : List (Fin 29) := [4,8,9,12,18,20,28]
private noncomputable def box640 : List (Fin 29) := [4,5,7,11,21,25,28]
private noncomputable def box641 : List (Fin 29) := [4,7,8,14,17,21,28]
private noncomputable def box642 : List (Fin 29) := [4,8,11,14,17,22,24]
private noncomputable def box643 : List (Fin 29) := [4,10,12,13,17,20,25]
private noncomputable def box644 : List (Fin 29) := [7,8,10,12,17,22,25]
private noncomputable def box645 : List (Fin 29) := [4,7,10,12,16,22,27]
private noncomputable def box646 : List (Fin 29) := [4,7,11,12,17,22,26]
private noncomputable def box647 : List (Fin 29) := [2,7,10,16,17,21,28]
private noncomputable def box648 : List (Fin 29) := [2,8,11,14,16,21,28]
private noncomputable def box649 : List (Fin 29) := [2,6,10,14,17,22,28]
private noncomputable def box650 : List (Fin 29) := [2,8,11,12,17,22,28]
private noncomputable def box651 : List (Fin 29) := [4,8,11,12,19,22,25]
private noncomputable def box652 : List (Fin 29) := [5,7,10,13,18,22,25]
private noncomputable def box653 : List (Fin 29) := [2,7,11,16,20,22,25]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(174,box638),(29,box17),(3161,box637),(232,box639),(2552,box15),(609,box14),(58,box640),(464,box641),(348,box642),(754,box643),(174,box644),(290,box645),(29,box646),(696,box647),(1015,box648),(493,box649),(87,box650),(870,box651),(261,box652),(464,box653)] [(145,box54)] 3045
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box654 : List (Fin 29) := [1,2,11,14,16,23,26]
private noncomputable def pos105 := box654 :: pos103
private noncomputable def neg105 := box654 :: neg0
private noncomputable def mask105 := fullMask 1 box654 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box654 ||| a) eq103
private noncomputable def box655 : List (Fin 29) := [4,7,10,12,19,20,27]
private noncomputable def box656 : List (Fin 29) := [4,6,8,16,19,20,28]
private noncomputable def box657 : List (Fin 29) := [3,7,9,12,18,21,28]
private noncomputable def box658 : List (Fin 29) := [3,6,10,15,20,22,25]
private noncomputable def box659 : List (Fin 29) := [4,5,8,13,19,22,28]
private noncomputable def box660 : List (Fin 29) := [3,6,10,12,17,22,28]
private noncomputable def box661 : List (Fin 29) := [4,8,10,12,19,22,25]
private noncomputable def box662 : List (Fin 29) := [3,8,11,15,17,21,25]
private noncomputable def box663 : List (Fin 29) := [4,7,12,15,18,21,24]
private noncomputable def box664 : List (Fin 29) := [4,7,8,13,18,21,28]
private noncomputable def box665 : List (Fin 29) := [6,7,8,17,19,22,25]
private noncomputable def box666 : List (Fin 29) := [5,7,8,12,18,21,28]
private noncomputable def box667 : List (Fin 29) := [7,8,12,15,20,21,22]
private noncomputable def box668 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box669 : List (Fin 29) := [4,7,8,14,19,20,28]
private noncomputable def box670 : List (Fin 29) := [4,7,9,12,16,21,28]
private noncomputable def box671 : List (Fin 29) := [4,7,10,17,19,20,25]
private noncomputable def box672 : List (Fin 29) := [4,7,10,15,18,21,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(203,box17),(1218,box654),(116,box655),(290,box656),(899,box15),(58,box657),(493,box658),(203,box659),(232,box660),(29,box661),(145,box662),(116,box663),(116,box664),(203,box665),(116,box666),(58,box667),(116,box14),(87,box668),(58,box669),(145,box670),(87,box671),(58,box672)] [] 1218
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box673 : List (Fin 29) := [2,4,6,11,19,22,28]
private noncomputable def pos107 := box673 :: pos105
private noncomputable def neg107 := box673 :: neg0
private noncomputable def mask107 : Nat := unionDigits% 29 1 1 mask91 [2,7,10,15,16,19,22] [4,6,7,11,16,20,23] [2,4,6,10,17,21,28] [2,5,8,11,13,19,28] [3,6,7,10,19,21,23] [1,3,6,15,19,23,26] [1,2,11,14,16,23,26] [2,4,6,11,19,22,28]
private theorem cached107 : fullMask 1 box673 ||| mask105 = mask107 := by decide +kernel
private theorem eq107 : fullUnion 1 pos107 = mask107 := (congrArg (fun a => fullMask 1 box673 ||| a) eq105).trans cached107
private noncomputable def box674 : List (Fin 29) := [1,5,14,18,20,23,26]
private noncomputable def box675 : List (Fin 29) := [4,7,9,13,19,21,26]
private noncomputable def box676 : List (Fin 29) := [2,8,11,17,19,21,25]
private noncomputable def box677 : List (Fin 29) := [1,7,10,14,20,22,28]
private noncomputable def box678 : List (Fin 29) := [1,7,10,17,20,22,27]
private noncomputable def box679 : List (Fin 29) := [3,8,9,15,18,20,27]
private noncomputable def box680 : List (Fin 29) := [3,8,10,14,18,22,25]
private noncomputable def box681 : List (Fin 29) := [3,9,10,17,19,20,25]
private noncomputable def box682 : List (Fin 29) := [5,8,10,14,17,21,24]
private noncomputable def box683 : List (Fin 29) := [3,8,13,15,17,20,25]
private noncomputable def box684 : List (Fin 29) := [3,8,10,16,18,21,25]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(58,box674),(203,box17),(58,box675),(783,box673),(29,box676),(116,box14),(696,box18),(29,box677),(29,box678),(87,box679),(493,box15),(29,box680),(87,box681),(116,box682),(145,box328),(261,box683),(145,box684)] [] 812
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box685 : List (Fin 29) := [1,3,4,10,20,26,28]
private noncomputable def pos109 := box685 :: pos107
private noncomputable def neg109 := box685 :: neg0
private noncomputable def mask109 := fullMask 1 box685 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box685 ||| a) eq107
private noncomputable def box686 : List (Fin 29) := [6,9,13,15,18,19,22]
private noncomputable def box687 : List (Fin 29) := [2,7,12,16,19,21,25]
private noncomputable def box688 : List (Fin 29) := [6,8,12,14,16,18,25]
private noncomputable def box689 : List (Fin 29) := [6,9,11,12,16,20,25]
private noncomputable def box690 : List (Fin 29) := [5,8,12,14,17,20,23]
private noncomputable def box691 : List (Fin 29) := [5,8,11,16,19,21,22]
private noncomputable def box692 : List (Fin 29) := [4,8,9,14,17,22,25]
private noncomputable def box693 : List (Fin 29) := [2,8,14,15,19,20,25]
private noncomputable def box694 : List (Fin 29) := [2,8,12,14,18,22,25]
private noncomputable def box695 : List (Fin 29) := [2,8,13,16,17,21,25]
private noncomputable def box696 : List (Fin 29) := [2,8,11,15,17,23,25]
private noncomputable def box697 : List (Fin 29) := [2,8,12,15,17,22,25]
private noncomputable def box698 : List (Fin 29) := [3,6,11,16,19,22,24]
private noncomputable def box699 : List (Fin 29) := [6,7,11,15,17,22,23]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(812,box685),(29,box686),(696,box15),(174,box687),(29,box688),(29,box689),(87,box690),(174,box691),(290,box18),(58,box692),(232,box693),(87,box694),(116,box695),(87,box696),(116,box697),(174,box698),(348,box699)] [(174,box54)] 812
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box700 : List (Fin 29) := [4,6,8,10,13,22,25]
private noncomputable def pos111 := box700 :: pos109
private noncomputable def neg111 := box700 :: neg0
private noncomputable def mask111 := fullMask 1 box700 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box700 ||| a) eq109
private noncomputable def box701 : List (Fin 29) := [2,8,12,16,18,20,25]
private noncomputable def box702 : List (Fin 29) := [2,7,11,16,19,21,25]
private noncomputable def box703 : List (Fin 29) := [2,8,11,14,18,20,26]
private noncomputable def box704 : List (Fin 29) := [3,7,9,14,17,20,27]
private noncomputable def box705 : List (Fin 29) := [3,7,8,16,17,20,28]
private noncomputable def box706 : List (Fin 29) := [1,7,12,15,19,20,28]
private noncomputable def box707 : List (Fin 29) := [2,4,9,17,18,23,28]
private noncomputable def box708 : List (Fin 29) := [3,5,9,16,18,20,28]
private noncomputable def box709 : List (Fin 29) := [2,5,11,17,19,23,25]
private noncomputable def box710 : List (Fin 29) := [2,6,11,14,18,22,26]
private noncomputable def box711 : List (Fin 29) := [2,7,13,16,17,20,26]
private noncomputable def box712 : List (Fin 29) := [2,3,15,17,19,22,28]
private noncomputable def box713 : List (Fin 29) := [2,5,11,16,17,22,27]
private noncomputable def box714 : List (Fin 29) := [3,8,12,16,19,20,23]
private noncomputable def box715 : List (Fin 29) := [2,6,9,16,20,22,26]
private noncomputable def box716 : List (Fin 29) := [2,5,9,15,20,21,28]
private noncomputable def box717 : List (Fin 29) := [1,7,11,17,19,22,26]
private noncomputable def box718 : List (Fin 29) := [2,4,11,17,19,21,28]
private noncomputable def box719 : List (Fin 29) := [1,6,11,15,19,21,28]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(377,box16),(2291,box15),(2407,box17),(3480,box700),(377,box701),(377,box702),(348,box703),(232,box704),(145,box705),(580,box706),(3016,box18),(493,box707),(1218,box708),(841,box709),(348,box710),(232,box711),(348,box712),(145,box713),(725,box714),(261,box715),(580,box716),(493,box717),(725,box718),(986,box719)] [] 5075
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box720 : List (Fin 29) := [1,4,8,12,20,23,28]
private noncomputable def pos113 := box720 :: pos111
private noncomputable def neg113 := box720 :: neg0
private noncomputable def mask113 := fullMask 1 box720 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box720 ||| a) eq111
private noncomputable def box721 : List (Fin 29) := [2,7,9,13,17,21,28]
private noncomputable def box722 : List (Fin 29) := [2,6,9,14,21,22,26]
private noncomputable def box723 : List (Fin 29) := [2,7,8,15,17,22,28]
private noncomputable def box724 : List (Fin 29) := [3,6,11,15,16,21,26]
private noncomputable def box725 : List (Fin 29) := [3,6,12,15,18,19,26]
private noncomputable def box726 : List (Fin 29) := [3,7,10,15,19,20,25]
private noncomputable def box727 : List (Fin 29) := [3,6,11,16,18,19,26]
private noncomputable def box728 : List (Fin 29) := [3,6,11,13,17,21,26]
private noncomputable def box729 : List (Fin 29) := [2,6,11,15,18,23,25]
private noncomputable def box730 : List (Fin 29) := [2,6,11,17,18,22,25]
private noncomputable def box731 : List (Fin 29) := [2,7,13,16,17,21,25]
private noncomputable def box732 : List (Fin 29) := [1,6,10,16,19,22,27]
private noncomputable def box733 : List (Fin 29) := [4,8,11,14,16,19,25]
private noncomputable def box734 : List (Fin 29) := [4,8,10,13,16,19,26]
private noncomputable def box735 : List (Fin 29) := [2,8,10,14,16,21,27]
private noncomputable def box736 : List (Fin 29) := [4,6,10,15,19,21,24]
private noncomputable def box737 : List (Fin 29) := [2,5,13,15,19,21,26]
private noncomputable def box738 : List (Fin 29) := [2,5,10,14,19,23,26]
private noncomputable def box739 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box740 : List (Fin 29) := [6,9,11,15,17,19,22]
private noncomputable def box741 : List (Fin 29) := [1,6,9,14,17,24,28]
private noncomputable def box742 : List (Fin 29) := [3,7,10,14,17,22,25]
private noncomputable def box743 : List (Fin 29) := [4,7,10,15,16,21,25]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(3016,box15),(754,box17),(3683,box720),(232,box721),(319,box722),(87,box723),(725,box724),(87,box725),(1044,box726),(580,box727),(319,box728),(29,box729),(957,box730),(812,box731),(319,box732),(232,box733),(87,box734),(580,box735),(232,box736),(203,box737),(58,box738),(1392,box739),(435,box740),(899,box18),(667,box741),(1160,box742),(435,box743)] [] 4669
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box744 : List (Fin 29) := [1,4,7,16,21,25,28]
private noncomputable def box745 : List (Fin 29) := [4,5,10,13,14,22,28]
private noncomputable def box746 : List (Fin 29) := [3,5,9,13,15,22,28]
private noncomputable def box747 : List (Fin 29) := [2,8,10,12,17,20,27]
private noncomputable def box748 : List (Fin 29) := [2,8,11,12,18,20,26]
private noncomputable def box749 : List (Fin 29) := [2,6,10,12,17,22,27]
private noncomputable def box750 : List (Fin 29) := [5,8,10,13,17,19,23]
private noncomputable def box751 : List (Fin 29) := [4,6,8,13,17,19,28]
private noncomputable def box752 : List (Fin 29) := [3,7,10,16,19,21,23]
private noncomputable def box753 : List (Fin 29) := [4,8,11,14,17,19,23]
private noncomputable def box754 : List (Fin 29) := [4,8,10,15,18,19,23]
private noncomputable def box755 : List (Fin 29) := [3,5,11,15,18,20,25]
private noncomputable def box756 : List (Fin 29) := [1,6,11,15,19,22,26]
private noncomputable def box757 : List (Fin 29) := [2,5,10,15,19,23,25]
private noncomputable def box758 : List (Fin 29) := [2,6,9,15,20,22,25]
private noncomputable def box759 : List (Fin 29) := [2,7,11,15,18,20,25]
private noncomputable def box760 : List (Fin 29) := [2,6,11,15,17,22,25]
private noncomputable def box761 : List (Fin 29) := [3,5,8,15,19,22,26]
private noncomputable def box762 : List (Fin 29) := [2,5,11,16,20,22,24]
private noncomputable def box763 : List (Fin 29) := [2,4,11,13,17,23,28]
private noncomputable def box764 : List (Fin 29) := [3,6,10,12,17,21,26]
private noncomputable def box765 : List (Fin 29) := [1,7,9,13,17,23,28]
private noncomputable def box766 : List (Fin 29) := [3,6,8,12,17,21,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(1247,box744),(145,box745),(493,box746),(319,box747),(580,box748),(406,box749),(1595,box15),(638,box16),(1334,box17),(928,box18),(319,box750),(319,box751),(290,box752),(609,box753),(464,box754),(377,box755),(1015,box756),(261,box757),(1015,box758),(638,box759),(116,box760),(377,box761),(87,box762),(232,box763),(116,box764),(551,box765),(667,box766)] [] 3654
private theorem checked115 : leaf115.checkCount tally 6 376740 mask113 pos113 neg0 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg0 := SignCertificate.splitExcludes box720 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg0 := SignCertificate.splitExcludes box700 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg0 := SignCertificate.splitExcludes box685 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.splitExcludes box673 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box654 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box637 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box621 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box611 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box598 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box590 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box583 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box576 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box571 (by decide) ok91 ok90
private theorem ok63 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box408 (by decide) ok89 ok64
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box54 (by decide) ok63 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box46 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box41 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box29 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box19 (by decide) ok3 ok2
private noncomputable def box767 : List (Fin 29) := [1,4,6,14,18,21,25]
private noncomputable def pos116 := box767 :: pos0
private noncomputable def neg116 := box767 :: seedNeg
private noncomputable def mask116 := fullMask 1 box767 ||| mask0
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box767 ||| a) eq0
private noncomputable def box768 : List (Fin 29) := [2,8,11,15,17,23,27]
private noncomputable def box769 : List (Fin 29) := [3,8,12,13,16,21,28]
private noncomputable def box770 : List (Fin 29) := [3,9,10,11,17,24,28]
private noncomputable def box771 : List (Fin 29) := [3,8,9,12,17,23,28]
private noncomputable def box772 : List (Fin 29) := [3,10,11,13,17,20,28]
private noncomputable def box773 : List (Fin 29) := [3,9,10,12,16,23,28]
private noncomputable def box774 : List (Fin 29) := [7,10,14,16,17,20,24]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(58,box768),(348,box767),(29,box769),(58,box14),(145,box15),(29,box770),(58,box771),(29,box772),(58,box773),(29,box774)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask0 pos0 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos0 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq0 checked117
private noncomputable def box775 : List (Fin 29) := [2,5,7,11,15,19,26]
private noncomputable def pos118 := box775 :: pos116
private noncomputable def neg118 := box775 :: seedNeg
private noncomputable def mask118 := fullMask 1 box775 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box775 ||| a) eq116
private noncomputable def box776 : List (Fin 29) := [4,5,7,16,21,23,28]
private noncomputable def box777 : List (Fin 29) := [4,9,13,16,17,23,24]
private noncomputable def box778 : List (Fin 29) := [4,6,12,16,18,23,25]
private noncomputable def box779 : List (Fin 29) := [4,9,10,15,18,22,25]
private noncomputable def box780 : List (Fin 29) := [6,9,13,17,18,22,23]
private noncomputable def box781 : List (Fin 29) := [1,9,14,17,18,22,28]
private noncomputable def box782 : List (Fin 29) := [1,8,12,17,18,23,28]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(29,box776),(377,box17),(667,box775),(29,box777),(87,box778),(29,box779),(29,box780),(290,box14),(29,box781),(116,box782)] [] 406
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box783 : List (Fin 29) := [2,4,7,11,16,22,25]
private noncomputable def pos120 := box783 :: pos118
private noncomputable def neg120 := box783 :: seedNeg
private noncomputable def mask120 := fullMask 1 box783 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box783 ||| a) eq118
private noncomputable def box784 : List (Fin 29) := [4,8,13,14,15,20,28]
private noncomputable def box785 : List (Fin 29) := [1,8,13,15,18,23,28]
private noncomputable def box786 : List (Fin 29) := [6,10,15,16,19,20,23]
private noncomputable def box787 : List (Fin 29) := [3,6,10,14,18,21,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box17),(290,box783),(174,box15),(116,box14),(29,box51),(29,box784),(87,box785),(29,box786),(58,box787)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box788 : List (Fin 29) := [4,6,8,11,16,17,23]
private noncomputable def pos122 := box788 :: pos120
private noncomputable def neg122 := box788 :: seedNeg
private noncomputable def mask122 := fullMask 1 box788 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box788 ||| a) eq120
private noncomputable def box789 : List (Fin 29) := [2,7,13,15,19,20,28]
private noncomputable def box790 : List (Fin 29) := [2,7,11,13,19,22,28]
private noncomputable def box791 : List (Fin 29) := [2,6,9,17,19,22,28]
private noncomputable def box792 : List (Fin 29) := [2,8,13,15,19,22,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(29,box789),(203,box17),(232,box788),(145,box16),(29,box15),(29,box14),(58,box790),(87,box791),(29,box792)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box793 : List (Fin 29) := [2,7,10,13,16,17,22]
private noncomputable def pos124 := box793 :: pos122
private noncomputable def neg124 := box793 :: seedNeg
private noncomputable def mask124 := fullMask 1 box793 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box793 ||| a) eq122
private noncomputable def box794 : List (Fin 29) := [3,6,8,12,19,24,28]
private noncomputable def box795 : List (Fin 29) := [3,6,8,11,19,26,28]
private noncomputable def box796 : List (Fin 29) := [1,6,10,17,21,23,28]
private noncomputable def box797 : List (Fin 29) := [4,6,8,18,21,23,26]
private noncomputable def box798 : List (Fin 29) := [4,5,9,12,20,23,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(58,box17),(261,box793),(174,box15),(58,box794),(29,box795),(116,box16),(58,box796),(58,box797),(29,box798)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box799 : List (Fin 29) := [1,3,6,12,16,21,28]
private noncomputable def pos126 := box799 :: pos124
private noncomputable def neg126 := box799 :: seedNeg
private noncomputable def mask126 := fullMask 1 box799 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box799 ||| a) eq124
private noncomputable def box800 : List (Fin 29) := [2,7,10,15,18,23,27]
private noncomputable def box801 : List (Fin 29) := [6,9,14,15,16,20,25]
private noncomputable def box802 : List (Fin 29) := [4,9,12,13,19,20,26]
private noncomputable def box803 : List (Fin 29) := [2,8,11,17,19,22,26]
private noncomputable def box804 : List (Fin 29) := [2,8,10,15,20,23,26]
private noncomputable def box805 : List (Fin 29) := [5,8,12,15,17,23,24]
private noncomputable def box806 : List (Fin 29) := [4,8,11,15,17,22,25]
private noncomputable def box807 : List (Fin 29) := [5,8,11,15,19,21,24]
private noncomputable def box808 : List (Fin 29) := [4,8,11,15,19,22,24]
private noncomputable def box809 : List (Fin 29) := [6,10,11,14,17,20,25]
private noncomputable def box810 : List (Fin 29) := [5,9,11,15,18,20,25]
private noncomputable def box811 : List (Fin 29) := [5,7,10,16,19,20,26]
private noncomputable def box812 : List (Fin 29) := [6,8,11,14,19,20,25]
private noncomputable def box813 : List (Fin 29) := [4,7,10,14,19,23,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(3857,box800),(18589,box799),(812,box801),(2494,box14),(232,box802),(12789,box15),(4756,box803),(5974,box804),(3422,box16),(174,box805),(5249,box806),(1102,box807),(1102,box808),(899,box809),(319,box810),(2262,box811),(232,box812),(6641,box813)] [(1943,box0)] 16646
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box814 : List (Fin 29) := [1,6,10,12,15,20,25]
private noncomputable def pos128 := box814 :: pos126
private noncomputable def neg128 := box814 :: seedNeg
private noncomputable def mask128 : Nat := unionDigits% 29 1 1 seedMask [0,7,12,14,16,23,26] [1,4,6,14,18,21,25] [2,5,7,11,15,19,26] [2,4,7,11,16,22,25] [4,6,8,11,16,17,23] [2,7,10,13,16,17,22] [1,3,6,12,16,21,28] [1,6,10,12,15,20,25]
private theorem cached128 : fullMask 1 box814 ||| mask126 = mask128 := by decide +kernel
private theorem eq128 : fullUnion 1 pos128 = mask128 := (congrArg (fun a => fullMask 1 box814 ||| a) eq126).trans cached128
private noncomputable def box815 : List (Fin 29) := [2,4,14,17,18,23,28]
private noncomputable def box816 : List (Fin 29) := [3,5,8,17,18,23,28]
private noncomputable def box817 : List (Fin 29) := [4,7,8,16,19,23,26]
private noncomputable def box818 : List (Fin 29) := [4,8,14,17,19,22,23]
private noncomputable def box819 : List (Fin 29) := [4,5,8,16,19,22,28]
private noncomputable def box820 : List (Fin 29) := [3,7,9,17,19,22,26]
private noncomputable def box821 : List (Fin 29) := [2,5,9,17,21,22,28]
private noncomputable def box822 : List (Fin 29) := [2,8,9,13,18,23,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(116,box17),(290,box814),(58,box815),(29,box816),(58,box817),(87,box15),(29,box818),(58,box819),(58,box820),(29,box821),(29,box822)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box823 : List (Fin 29) := [1,5,8,11,18,22,25]
private noncomputable def pos130 := box823 :: pos128
private noncomputable def neg130 := box823 :: seedNeg
private noncomputable def mask130 := fullMask 1 box823 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box823 ||| a) eq128
private noncomputable def box824 : List (Fin 29) := [4,7,9,13,16,22,28]
private noncomputable def box825 : List (Fin 29) := [4,7,11,14,16,20,28]
private noncomputable def box826 : List (Fin 29) := [3,7,10,15,17,20,28]
private noncomputable def box827 : List (Fin 29) := [4,6,13,15,17,19,28]
private noncomputable def box828 : List (Fin 29) := [2,7,12,14,16,23,28]
private noncomputable def box829 : List (Fin 29) := [2,6,13,16,17,23,27]
private noncomputable def box830 : List (Fin 29) := [4,7,9,15,17,23,26]
private noncomputable def box831 : List (Fin 29) := [4,7,13,16,17,19,27]
private noncomputable def box832 : List (Fin 29) := [4,7,13,16,19,21,24]
private noncomputable def box833 : List (Fin 29) := [2,9,13,15,16,21,28]
private noncomputable def box834 : List (Fin 29) := [7,9,13,16,17,21,23]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(493,box17),(87,box14),(29,box824),(1305,box823),(174,box825),(319,box826),(145,box827),(29,box828),(174,box829),(58,box830),(232,box16),(87,box831),(87,box832),(116,box833),(29,box834)] [] 812
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box835 : List (Fin 29) := [0,4,7,17,22,23,27]
private noncomputable def pos132 := box835 :: pos130
private noncomputable def neg132 := box835 :: seedNeg
private noncomputable def mask132 := fullMask 1 box835 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box835 ||| a) eq130
private noncomputable def box836 : List (Fin 29) := [2,5,8,10,15,18,28]
private noncomputable def pos133 := box836 :: pos130
private noncomputable def neg133 := box836 :: neg132
private noncomputable def mask133 := fullMask 1 box836 ||| mask130
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box836 ||| a) eq130
private noncomputable def box837 : List (Fin 29) := [6,11,14,16,17,20,23]
private noncomputable def box838 : List (Fin 29) := [3,6,11,16,19,23,25]
private noncomputable def box839 : List (Fin 29) := [3,7,13,17,19,22,24]
private noncomputable def box840 : List (Fin 29) := [3,7,11,14,18,22,26]
private noncomputable def box841 : List (Fin 29) := [3,9,11,13,17,23,26]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(87,box17),(58,box837),(957,box836),(493,box835),(435,box16),(522,box14),(261,box838),(232,box15),(87,box839),(232,box840),(145,box841)] [(145,box7)] 812
private theorem checked134 : leaf134.checkCount tally 6 376740 mask130 pos130 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos130 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq130 checked134
private noncomputable def box842 : List (Fin 29) := [1,3,7,11,15,23,28]
private noncomputable def pos135 := box842 :: pos133
private noncomputable def neg135 := box842 :: neg132
private noncomputable def mask135 := fullMask 1 box842 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box842 ||| a) eq133
private noncomputable def box843 : List (Fin 29) := [4,8,12,15,18,21,24]
private noncomputable def box844 : List (Fin 29) := [5,8,12,14,17,22,24]
private noncomputable def box845 : List (Fin 29) := [4,6,10,15,19,21,26]
private noncomputable def box846 : List (Fin 29) := [4,6,10,15,17,21,27]
private noncomputable def box847 : List (Fin 29) := [2,6,13,17,19,22,26]
private noncomputable def box848 : List (Fin 29) := [4,8,10,14,17,21,26]
private noncomputable def box849 : List (Fin 29) := [4,6,10,16,20,22,25]
private noncomputable def box850 : List (Fin 29) := [5,8,10,16,18,20,25]
private noncomputable def box851 : List (Fin 29) := [2,7,12,16,19,22,26]
private noncomputable def box852 : List (Fin 29) := [2,8,12,16,19,20,27]
private noncomputable def box853 : List (Fin 29) := [4,8,10,17,20,21,24]
private noncomputable def box854 : List (Fin 29) := [4,8,13,16,17,21,24]
private noncomputable def box855 : List (Fin 29) := [4,8,10,14,19,21,25]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(58,box843),(58,box844),(1537,box842),(493,box14),(986,box15),(58,box845),(58,box846),(812,box847),(232,box848),(290,box849),(174,box850),(58,box851),(174,box852),(29,box853),(29,box854),(58,box16),(261,box855)] [(174,box0),(145,box7)] 1218
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box856 : List (Fin 29) := [1,2,7,10,20,22,28]
private noncomputable def pos137 := box856 :: pos135
private noncomputable def neg137 := box856 :: neg132
private noncomputable def mask137 := fullMask 1 box856 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box856 ||| a) eq135
private noncomputable def box857 : List (Fin 29) := [3,8,12,15,18,21,25]
private noncomputable def box858 : List (Fin 29) := [6,8,10,14,16,22,25]
private noncomputable def box859 : List (Fin 29) := [6,11,12,13,16,19,26]
private noncomputable def box860 : List (Fin 29) := [3,11,13,16,17,19,26]
private noncomputable def box861 : List (Fin 29) := [4,6,12,13,17,23,26]
private noncomputable def box862 : List (Fin 29) := [4,6,12,15,17,23,25]
private noncomputable def box863 : List (Fin 29) := [3,6,13,14,19,23,25]
private noncomputable def box864 : List (Fin 29) := [4,8,11,14,17,21,25]
private noncomputable def box865 : List (Fin 29) := [3,8,14,15,16,21,26]
private noncomputable def box866 : List (Fin 29) := [4,8,11,16,17,22,24]
private noncomputable def box867 : List (Fin 29) := [4,9,11,16,19,22,23]
private noncomputable def box868 : List (Fin 29) := [5,8,12,15,19,21,23]
private noncomputable def box869 : List (Fin 29) := [3,5,11,15,19,23,26]
private noncomputable def box870 : List (Fin 29) := [3,6,11,15,19,21,26]
private noncomputable def box871 : List (Fin 29) := [4,8,12,15,17,19,26]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(5887,box856),(319,box17),(1305,box857),(406,box858),(5365,box15),(203,box835),(841,box859),(522,box860),(464,box861),(2320,box862),(522,box863),(1334,box864),(1479,box865),(203,box866),(522,box867),(116,box868),(406,box869),(1334,box870),(841,box871)] [] 5887
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box872 : List (Fin 29) := [3,6,8,10,12,19,26]
private noncomputable def pos139 := box872 :: pos137
private noncomputable def neg139 := box872 :: neg132
private noncomputable def mask139 := fullMask 1 box872 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box872 ||| a) eq137
private noncomputable def box873 : List (Fin 29) := [2,7,10,15,17,22,28]
private noncomputable def box874 : List (Fin 29) := [4,10,11,15,17,21,24]
private noncomputable def box875 : List (Fin 29) := [2,12,14,15,17,23,25]
private noncomputable def box876 : List (Fin 29) := [2,4,12,15,19,23,28]
private noncomputable def box877 : List (Fin 29) := [2,7,13,16,20,22,25]
private noncomputable def box878 : List (Fin 29) := [2,4,11,14,21,23,28]
private noncomputable def box879 : List (Fin 29) := [2,5,14,16,18,21,28]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(116,box835),(203,box872),(116,box14),(29,box873),(29,box874),(174,box15),(29,box875),(29,box876),(58,box877),(29,box878),(29,box879)] [] 203
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box880 : List (Fin 29) := [2,8,11,15,16,19,21]
private noncomputable def pos141 := box880 :: pos139
private noncomputable def neg141 := box880 :: neg132
private noncomputable def mask141 := fullMask 1 box880 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box880 ||| a) eq139
private noncomputable def box881 : List (Fin 29) := [5,6,12,14,17,23,25]
private noncomputable def box882 : List (Fin 29) := [4,7,10,14,18,22,25]
private noncomputable def box883 : List (Fin 29) := [3,6,10,13,20,23,26]
private noncomputable def box884 : List (Fin 29) := [3,6,10,14,17,25,26]
private noncomputable def box885 : List (Fin 29) := [3,6,9,12,20,22,28]
private noncomputable def box886 : List (Fin 29) := [1,6,10,12,22,25,28]
private noncomputable def box887 : List (Fin 29) := [3,7,10,12,17,22,28]
private noncomputable def box888 : List (Fin 29) := [3,7,9,12,20,25,26]
private noncomputable def box889 : List (Fin 29) := [3,6,7,12,20,25,28]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(406,box880),(232,box835),(29,box881),(145,box16),(377,box15),(29,box882),(145,box883),(87,box884),(29,box885),(58,box886),(58,box887),(29,box888),(58,box889)] [] 406
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box890 : List (Fin 29) := [1,4,7,10,19,23,26]
private noncomputable def pos143 := box890 :: pos141
private noncomputable def neg143 := box890 :: neg132
private noncomputable def mask143 := fullMask 1 box890 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box890 ||| a) eq141
private noncomputable def box891 : List (Fin 29) := [2,5,13,15,17,22,28]
private noncomputable def box892 : List (Fin 29) := [3,8,9,14,16,21,28]
private noncomputable def box893 : List (Fin 29) := [6,9,11,14,16,20,25]
private noncomputable def box894 : List (Fin 29) := [5,8,12,15,16,20,25]
private noncomputable def box895 : List (Fin 29) := [2,6,9,13,21,22,28]
private noncomputable def box896 : List (Fin 29) := [3,6,10,15,17,20,28]
private noncomputable def box897 : List (Fin 29) := [2,6,12,14,18,22,27]
private noncomputable def box898 : List (Fin 29) := [5,8,10,14,17,21,25]
private noncomputable def box899 : List (Fin 29) := [3,8,13,15,18,20,25]
private noncomputable def box900 : List (Fin 29) := [3,8,11,15,17,22,25]
private noncomputable def box901 : List (Fin 29) := [3,8,12,16,17,21,25]
private noncomputable def box902 : List (Fin 29) := [3,11,14,15,17,21,24]
private noncomputable def box903 : List (Fin 29) := [6,8,11,15,16,22,24]
private noncomputable def box904 : List (Fin 29) := [6,8,11,14,18,20,24]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(638,box891),(290,box17),(1653,box890),(203,box892),(174,box893),(116,box894),(58,box895),(435,box14),(696,box15),(232,box896),(493,box897),(29,box898),(174,box899),(116,box900),(377,box901),(29,box902),(116,box903),(58,box904)] [] 1421
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box905 : List (Fin 29) := [1,2,6,11,15,26,28]
private noncomputable def pos145 := box905 :: pos143
private noncomputable def neg145 := box905 :: neg132
private noncomputable def mask145 : Nat := unionDigits% 29 1 1 mask128 [1,5,8,11,18,22,25] [2,5,8,10,15,18,28] [1,3,7,11,15,23,28] [1,2,7,10,20,22,28] [3,6,8,10,12,19,26] [2,8,11,15,16,19,21] [1,4,7,10,19,23,26] [1,2,6,11,15,26,28]
private theorem cached145 : fullMask 1 box905 ||| mask143 = mask145 := by decide +kernel
private theorem eq145 : fullUnion 1 pos145 = mask145 := (congrArg (fun a => fullMask 1 box905 ||| a) eq143).trans cached145
private noncomputable def box906 : List (Fin 29) := [4,8,11,14,18,21,24]
private noncomputable def box907 : List (Fin 29) := [5,8,12,14,19,21,23]
private noncomputable def box908 : List (Fin 29) := [3,9,12,14,17,21,25]
private noncomputable def box909 : List (Fin 29) := [3,9,13,16,20,21,23]
private noncomputable def box910 : List (Fin 29) := [3,8,10,14,19,22,25]
private noncomputable def box911 : List (Fin 29) := [3,7,10,15,19,22,25]
private noncomputable def box912 : List (Fin 29) := [5,8,10,17,18,20,24]
private noncomputable def box913 : List (Fin 29) := [4,7,10,13,17,20,27]
private noncomputable def box914 : List (Fin 29) := [4,8,13,16,17,20,24]
private noncomputable def box915 : List (Fin 29) := [5,10,12,14,19,20,23]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(87,box835),(203,box905),(29,box906),(58,box907),(58,box908),(29,box14),(29,box909),(87,box15),(29,box910),(87,box911),(29,box912),(29,box913),(58,box914),(29,box915)] [] 203
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box916 : List (Fin 29) := [2,4,8,15,19,21,22]
private noncomputable def pos147 := box916 :: pos145
private noncomputable def neg147 := box916 :: neg132
private noncomputable def mask147 := fullMask 1 box916 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box916 ||| a) eq145
private noncomputable def box917 : List (Fin 29) := [3,9,11,13,17,23,25]
private noncomputable def box918 : List (Fin 29) := [3,7,11,12,17,25,26]
private noncomputable def box919 : List (Fin 29) := [1,7,12,14,16,26,28]
private noncomputable def box920 : List (Fin 29) := [1,6,10,16,17,25,28]
private noncomputable def box921 : List (Fin 29) := [6,9,11,12,16,20,26]
private noncomputable def box922 : List (Fin 29) := [1,6,11,14,19,23,28]
private noncomputable def box923 : List (Fin 29) := [3,6,10,14,17,20,28]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(29,box917),(261,box916),(203,box15),(87,box918),(58,box919),(58,box920),(29,box921),(58,box922),(29,box16),(29,box923)] [] 203
private theorem checked148 : leaf148.checkCount tally 6 376740 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box924 : List (Fin 29) := [1,2,6,16,22,23,26]
private noncomputable def pos149 := box924 :: pos147
private noncomputable def neg149 := box924 :: neg132
private noncomputable def mask149 := fullMask 1 box924 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box924 ||| a) eq147
private noncomputable def box925 : List (Fin 29) := [4,8,10,12,17,20,27]
private noncomputable def box926 : List (Fin 29) := [4,8,11,12,16,19,28]
private noncomputable def box927 : List (Fin 29) := [5,7,10,14,18,20,25]
private noncomputable def box928 : List (Fin 29) := [3,7,10,14,15,21,28]
private noncomputable def box929 : List (Fin 29) := [3,9,12,14,19,21,24]
private noncomputable def box930 : List (Fin 29) := [3,8,12,15,18,20,25]
private noncomputable def box931 : List (Fin 29) := [3,8,11,15,19,20,25]
private noncomputable def box932 : List (Fin 29) := [4,7,10,13,15,20,28]
private noncomputable def leaf150 : SignCertificate.Tree 29 := .leaf [(203,box924),(29,box925),(87,box926),(29,box927),(174,box15),(87,box928),(29,box929),(29,box930),(58,box931),(29,box14),(58,box159),(29,box932)] [] 203
private theorem checked150 : leaf150.checkCount tally 6 376740 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 28 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box933 : List (Fin 29) := [3,8,10,12,14,16,25]
private noncomputable def pos151 := box933 :: pos149
private noncomputable def neg151 := box933 :: neg132
private noncomputable def mask151 := fullMask 1 box933 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box933 ||| a) eq149
private noncomputable def box934 : List (Fin 29) := [2,6,11,15,18,20,28]
private noncomputable def box935 : List (Fin 29) := [2,6,12,16,19,21,26]
private noncomputable def box936 : List (Fin 29) := [2,6,11,17,20,21,26]
private noncomputable def box937 : List (Fin 29) := [5,7,13,15,19,20,23]
private noncomputable def box938 : List (Fin 29) := [1,9,11,15,18,21,28]
private noncomputable def box939 : List (Fin 29) := [2,6,11,14,21,22,26]
private noncomputable def leaf152 : SignCertificate.Tree 29 := .leaf [(203,box933),(29,box16),(29,box934),(174,box835),(174,box15),(29,box935),(116,box936),(29,box937),(29,box938),(29,box939)] [] 203
private theorem checked152 : leaf152.checkCount tally 6 376740 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 28 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box940 : List (Fin 29) := [1,4,8,15,19,23,26]
private noncomputable def pos153 := box940 :: pos151
private noncomputable def neg153 := box940 :: neg132
private noncomputable def mask153 := fullMask 1 box940 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box940 ||| a) eq151
private noncomputable def box941 : List (Fin 29) := [3,6,11,12,17,22,27]
private noncomputable def box942 : List (Fin 29) := [3,6,10,12,16,22,28]
private noncomputable def box943 : List (Fin 29) := [3,7,11,14,17,22,25]
private noncomputable def box944 : List (Fin 29) := [3,7,11,16,17,21,25]
private noncomputable def box945 : List (Fin 29) := [2,6,12,15,20,22,25]
private noncomputable def box946 : List (Fin 29) := [2,6,11,12,20,21,28]
private noncomputable def box947 : List (Fin 29) := [2,6,10,14,18,22,27]
private noncomputable def box948 : List (Fin 29) := [2,6,10,13,17,22,28]
private noncomputable def box949 : List (Fin 29) := [2,6,10,15,16,22,28]
private noncomputable def box950 : List (Fin 29) := [2,7,10,14,18,20,28]
private noncomputable def box951 : List (Fin 29) := [5,7,10,14,17,20,25]
private noncomputable def box952 : List (Fin 29) := [3,6,11,14,16,21,27]
private noncomputable def box953 : List (Fin 29) := [3,10,11,14,18,21,24]
private noncomputable def box954 : List (Fin 29) := [3,7,10,12,16,21,28]
private noncomputable def box955 : List (Fin 29) := [5,9,11,14,16,20,24]
private noncomputable def leaf154 : SignCertificate.Tree 29 := .leaf [(87,box14),(464,box15),(58,box17),(29,box941),(609,box940),(29,box942),(232,box943),(116,box944),(87,box945),(203,box946),(29,box947),(145,box948),(58,box949),(87,box950),(87,box951),(29,box952),(29,box953),(87,box954),(58,box955)] [] 609
private theorem checked154 : leaf154.checkCount tally 6 376740 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 28 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box956 : List (Fin 29) := [1,2,4,15,21,25,28]
private noncomputable def pos155 := box956 :: pos153
private noncomputable def neg155 := box956 :: neg132
private noncomputable def mask155 := fullMask 1 box956 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box956 ||| a) eq153
private noncomputable def box957 : List (Fin 29) := [3,6,11,12,19,22,26]
private noncomputable def box958 : List (Fin 29) := [7,8,12,14,16,20,23]
private noncomputable def box959 : List (Fin 29) := [7,8,11,16,17,19,23]
private noncomputable def box960 : List (Fin 29) := [6,9,11,16,17,20,22]
private noncomputable def box961 : List (Fin 29) := [6,7,10,16,19,20,23]
private noncomputable def box962 : List (Fin 29) := [6,8,10,12,17,20,25]
private noncomputable def box963 : List (Fin 29) := [3,7,10,14,16,22,26]
private noncomputable def box964 : List (Fin 29) := [3,7,11,14,17,20,26]
private noncomputable def box965 : List (Fin 29) := [3,10,11,14,19,22,23]
private noncomputable def box966 : List (Fin 29) := [6,8,12,13,17,20,23]
private noncomputable def box967 : List (Fin 29) := [3,8,10,12,19,21,26]
private noncomputable def leaf156 : SignCertificate.Tree 29 := .leaf [(203,box15),(203,box956),(58,box957),(29,box958),(58,box959),(29,box960),(29,box961),(29,box962),(58,box963),(29,box964),(29,box965),(58,box966),(29,box967)] [] 203
private theorem checked156 : leaf156.checkCount tally 6 376740 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 28 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box968 : List (Fin 29) := [3,4,6,12,20,22,26]
private noncomputable def pos157 := box968 :: pos155
private noncomputable def neg157 := box968 :: neg132
private noncomputable def mask157 := fullMask 1 box968 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box968 ||| a) eq155
private noncomputable def box969 : List (Fin 29) := [2,6,11,15,17,23,26]
private noncomputable def box970 : List (Fin 29) := [2,8,13,15,17,21,25]
private noncomputable def box971 : List (Fin 29) := [2,8,11,15,19,21,25]
private noncomputable def box972 : List (Fin 29) := [4,8,11,14,17,19,25]
private noncomputable def box973 : List (Fin 29) := [1,8,13,15,19,23,25]
private noncomputable def box974 : List (Fin 29) := [1,8,12,16,19,23,25]
private noncomputable def box975 : List (Fin 29) := [1,7,11,15,17,21,28]
private noncomputable def box976 : List (Fin 29) := [2,8,10,14,16,20,28]
private noncomputable def box977 : List (Fin 29) := [2,10,11,14,17,22,25]
private noncomputable def box978 : List (Fin 29) := [2,7,10,16,18,23,25]
private noncomputable def box979 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box980 : List (Fin 29) := [3,8,10,14,17,21,25]
private noncomputable def box981 : List (Fin 29) := [5,8,10,11,17,22,25]
private noncomputable def box982 : List (Fin 29) := [5,9,11,14,17,19,23]
private noncomputable def box983 : List (Fin 29) := [4,8,10,15,17,22,23]
private noncomputable def box984 : List (Fin 29) := [1,5,10,16,19,22,28]
private noncomputable def box985 : List (Fin 29) := [3,8,10,15,16,22,25]
private noncomputable def box986 : List (Fin 29) := [6,9,10,14,16,19,24]
private noncomputable def box987 : List (Fin 29) := [2,7,9,14,16,21,28]
private noncomputable def box988 : List (Fin 29) := [2,8,10,14,19,21,26]
private noncomputable def box989 : List (Fin 29) := [2,7,8,14,16,23,28]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(8642,box15),(1624,box17),(290,box835),(8439,box968),(1595,box969),(174,box970),(870,box971),(1566,box972),(2291,box973),(2117,box974),(5249,box975),(2117,box976),(261,box977),(2726,box978),(232,box979),(145,box980),(58,box981),(957,box982),(261,box983),(899,box984),(116,box985),(290,box986),(1972,box987),(522,box988),(319,box989)] [] 10556
private theorem checked158 : leaf158.checkCount tally 6 376740 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box990 : List (Fin 29) := [2,6,8,12,16,22,28]
private noncomputable def pos159 := box990 :: pos157
private noncomputable def neg159 := box990 :: neg132
private noncomputable def mask159 := fullMask 1 box990 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box990 ||| a) eq157
private noncomputable def box991 : List (Fin 29) := [2,5,9,12,17,23,28]
private noncomputable def box992 : List (Fin 29) := [2,8,11,15,17,21,25]
private noncomputable def box993 : List (Fin 29) := [3,7,11,16,18,21,23]
private noncomputable def box994 : List (Fin 29) := [3,7,10,17,19,21,23]
private noncomputable def box995 : List (Fin 29) := [3,6,9,15,19,20,26]
private noncomputable def box996 : List (Fin 29) := [2,6,9,15,19,22,26]
private noncomputable def box997 : List (Fin 29) := [3,7,10,14,17,20,26]
private noncomputable def box998 : List (Fin 29) := [2,7,10,13,17,23,26]
private noncomputable def box999 : List (Fin 29) := [4,7,10,15,19,20,23]
private noncomputable def box1000 : List (Fin 29) := [2,7,10,14,19,22,25]
private noncomputable def box1001 : List (Fin 29) := [3,6,10,16,19,20,25]
private noncomputable def box1002 : List (Fin 29) := [1,8,13,16,19,21,25]
private noncomputable def box1003 : List (Fin 29) := [1,5,11,15,19,21,28]
private noncomputable def box1004 : List (Fin 29) := [1,8,11,15,19,22,26]
private noncomputable def box1005 : List (Fin 29) := [3,7,11,13,17,21,25]
private noncomputable def box1006 : List (Fin 29) := [1,5,10,14,18,23,28]
private noncomputable def box1007 : List (Fin 29) := [1,5,9,16,18,23,28]
private noncomputable def box1008 : List (Fin 29) := [4,6,10,14,16,21,25]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(464,box16),(116,box991),(812,box15),(290,box992),(174,box993),(29,box994),(174,box995),(87,box996),(638,box990),(174,box356),(232,box835),(203,box997),(58,box998),(203,box999),(174,box17),(29,box1000),(174,box1001),(58,box1002),(58,box1003),(232,box1004),(290,box1005),(203,box1006),(29,box1007),(145,box1008)] [] 1218
private theorem checked160 : leaf160.checkCount tally 6 376740 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box1009 : List (Fin 29) := [1,5,11,14,17,20,27]
private noncomputable def box1010 : List (Fin 29) := [1,5,11,13,19,24,25]
private noncomputable def box1011 : List (Fin 29) := [1,5,11,13,16,21,28]
private noncomputable def box1012 : List (Fin 29) := [1,5,11,12,18,24,26]
private noncomputable def box1013 : List (Fin 29) := [2,5,8,16,17,20,28]
private noncomputable def box1014 : List (Fin 29) := [0,6,7,17,20,24,27]
private noncomputable def box1015 : List (Fin 29) := [0,6,8,10,21,25,28]
private noncomputable def box1016 : List (Fin 29) := [0,6,8,13,17,26,28]
private noncomputable def box1017 : List (Fin 29) := [0,6,13,17,19,21,26]
private noncomputable def box1018 : List (Fin 29) := [3,4,9,12,21,22,26]
private noncomputable def box1019 : List (Fin 29) := [3,4,9,13,17,23,26]
private noncomputable def box1020 : List (Fin 29) := [3,4,12,15,18,20,23]
private noncomputable def box1021 : List (Fin 29) := [3,4,12,13,21,22,23]
private noncomputable def box1022 : List (Fin 29) := [7,8,10,14,15,16,23]
private noncomputable def box1023 : List (Fin 29) := [7,8,9,10,13,22,24]
private noncomputable def box1024 : List (Fin 29) := [2,7,9,10,15,24,27]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(87,box1009),(319,box1010),(290,box1011),(116,box1012),(203,box1013),(232,box1014),(203,box1015),(87,box1016),(696,box1017),(116,box1018),(116,box1019),(493,box1020),(290,box1021),(116,box1022),(29,box1023),(812,box1024)] [] 1015
private theorem checked161 : leaf161.checkCount tally 6 376740 mask159 pos159 neg132 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos159 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq159 checked161
private theorem ok159 : SignCertificate.Excludes 28 6 pos157 neg132 := SignCertificate.splitExcludes box990 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 28 6 pos155 neg132 := SignCertificate.splitExcludes box968 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 28 6 pos153 neg132 := SignCertificate.splitExcludes box956 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 28 6 pos151 neg132 := SignCertificate.splitExcludes box940 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 28 6 pos149 neg132 := SignCertificate.splitExcludes box933 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 28 6 pos147 neg132 := SignCertificate.splitExcludes box924 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg132 := SignCertificate.splitExcludes box916 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg132 := SignCertificate.splitExcludes box905 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg132 := SignCertificate.splitExcludes box890 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg132 := SignCertificate.splitExcludes box880 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg132 := SignCertificate.splitExcludes box872 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg132 := SignCertificate.splitExcludes box856 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg132 := SignCertificate.splitExcludes box842 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.splitExcludes box836 (by decide) ok135 ok134
private noncomputable def box1025 : List (Fin 29) := [1,2,11,15,17,22,25]
private noncomputable def pos162 := box1025 :: pos132
private noncomputable def neg162 := box1025 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1025 ||| mask132
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1025 ||| a) eq132
private noncomputable def box1026 : List (Fin 29) := [3,6,9,16,19,20,28]
private noncomputable def box1027 : List (Fin 29) := [3,7,9,14,19,20,28]
private noncomputable def box1028 : List (Fin 29) := [5,6,8,12,20,23,27]
private noncomputable def box1029 : List (Fin 29) := [3,7,8,13,20,23,27]
private noncomputable def box1030 : List (Fin 29) := [3,7,10,12,18,21,28]
private noncomputable def box1031 : List (Fin 29) := [4,6,10,16,18,21,26]
private noncomputable def box1032 : List (Fin 29) := [6,8,10,13,16,21,26]
private noncomputable def box1033 : List (Fin 29) := [4,6,8,15,20,23,26]
private noncomputable def box1034 : List (Fin 29) := [6,8,10,15,16,20,26]
private noncomputable def box1035 : List (Fin 29) := [4,8,10,14,16,19,28]
private noncomputable def box1036 : List (Fin 29) := [5,8,12,14,20,22,23]
private noncomputable def box1037 : List (Fin 29) := [4,7,10,13,16,20,28]
private noncomputable def box1038 : List (Fin 29) := [3,7,10,14,19,22,26]
private noncomputable def box1039 : List (Fin 29) := [3,7,8,14,19,21,28]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(1044,box1025),(58,box1026),(29,box1027),(754,box15),(174,box1028),(87,box1029),(232,box1030),(261,box16),(348,box1031),(58,box1032),(87,box1033),(58,box1034),(29,box1035),(145,box1036),(174,box586),(116,box1037),(174,box1038),(377,box1039)] [] 1015
private theorem checked163 : leaf163.checkCount tally 6 376740 mask132 pos132 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos132 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq132 checked163
private noncomputable def box1040 : List (Fin 29) := [1,2,7,12,20,23,26]
private noncomputable def pos164 := box1040 :: pos162
private noncomputable def neg164 := box1040 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1040 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1040 ||| a) eq162
private noncomputable def box1041 : List (Fin 29) := [4,9,13,16,18,21,23]
private noncomputable def box1042 : List (Fin 29) := [5,6,11,15,19,21,25]
private noncomputable def box1043 : List (Fin 29) := [3,6,8,14,18,22,28]
private noncomputable def box1044 : List (Fin 29) := [6,9,11,14,15,22,25]
private noncomputable def box1045 : List (Fin 29) := [4,9,13,15,18,19,25]
private noncomputable def box1046 : List (Fin 29) := [4,7,10,14,17,19,28]
private noncomputable def box1047 : List (Fin 29) := [4,8,10,15,17,22,25]
private noncomputable def box1048 : List (Fin 29) := [4,8,12,16,17,21,24]
private noncomputable def box1049 : List (Fin 29) := [4,5,11,14,16,22,28]
private noncomputable def box1050 : List (Fin 29) := [4,6,10,12,16,22,28]
private noncomputable def box1051 : List (Fin 29) := [3,7,11,15,17,19,28]
private noncomputable def box1052 : List (Fin 29) := [6,9,13,16,19,21,22]
private noncomputable def box1053 : List (Fin 29) := [3,6,11,14,17,22,27]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(957,box17),(232,box1041),(3654,box1040),(1247,box1042),(493,box1043),(58,box1044),(580,box1045),(2349,box15),(29,box1046),(1305,box1047),(232,box1048),(145,box1049),(1247,box1050),(464,box14),(1740,box1051),(58,box1052),(464,box1053)] [(116,box835)] 3654
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1054 : List (Fin 29) := [1,4,6,8,11,25,28]
private noncomputable def pos166 := box1054 :: pos164
private noncomputable def neg166 := box1054 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1054 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1054 ||| a) eq164
private noncomputable def box1055 : List (Fin 29) := [3,10,14,16,19,21,23]
private noncomputable def box1056 : List (Fin 29) := [3,7,10,16,17,22,26]
private noncomputable def box1057 : List (Fin 29) := [2,7,11,15,20,22,26]
private noncomputable def box1058 : List (Fin 29) := [2,9,15,16,19,22,24]
private noncomputable def box1059 : List (Fin 29) := [2,7,13,16,19,20,27]
private noncomputable def box1060 : List (Fin 29) := [2,7,12,17,18,22,26]
private noncomputable def box1061 : List (Fin 29) := [3,9,14,17,19,21,23]
private noncomputable def box1062 : List (Fin 29) := [5,11,14,15,17,20,23]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(203,box1054),(145,box15),(29,box14),(87,box1055),(29,box1056),(29,box17),(87,box1057),(29,box1058),(29,box1059),(58,box1060),(58,box1061),(58,box1062)] [] 203
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1063 : List (Fin 29) := [1,2,3,10,20,26,28]
private noncomputable def pos168 := box1063 :: pos166
private noncomputable def neg168 := box1063 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1063 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1063 ||| a) eq166
private noncomputable def box1064 : List (Fin 29) := [1,6,10,15,21,23,28]
private noncomputable def box1065 : List (Fin 29) := [7,9,11,15,16,19,25]
private noncomputable def box1066 : List (Fin 29) := [6,8,12,15,17,22,23]
private noncomputable def box1067 : List (Fin 29) := [4,7,11,14,17,22,25]
private noncomputable def box1068 : List (Fin 29) := [6,8,11,14,18,19,25]
private noncomputable def box1069 : List (Fin 29) := [4,8,13,15,18,19,25]
private noncomputable def box1070 : List (Fin 29) := [4,11,12,14,15,19,27]
private noncomputable def box1071 : List (Fin 29) := [4,6,11,14,16,21,27]
private noncomputable def box1072 : List (Fin 29) := [4,7,11,15,19,21,24]
private noncomputable def box1073 : List (Fin 29) := [6,7,12,16,19,21,23]
private noncomputable def box1074 : List (Fin 29) := [5,7,11,14,16,19,27]
private noncomputable def box1075 : List (Fin 29) := [6,9,12,14,16,19,25]
private noncomputable def box1076 : List (Fin 29) := [4,8,11,14,16,22,25]
private noncomputable def box1077 : List (Fin 29) := [2,7,14,16,19,22,25]
private noncomputable def box1078 : List (Fin 29) := [5,8,11,14,16,21,25]
private noncomputable def box1079 : List (Fin 29) := [5,7,14,15,19,21,23]
private noncomputable def box1080 : List (Fin 29) := [7,11,13,15,17,19,23]
private noncomputable def box1081 : List (Fin 29) := [4,8,14,16,17,19,25]
private noncomputable def leaf169 : SignCertificate.Tree 29 := .leaf [(29,box1064),(29,box17),(232,box1065),(7279,box1063),(6235,box15),(1044,box14),(3683,box1066),(2204,box1067),(145,box1068),(928,box1069),(87,box1070),(754,box1071),(1044,box1072),(2320,box1073),(203,box1074),(174,box1075),(1392,box1076),(29,box1077),(290,box1078),(754,box1079),(522,box1080),(870,box1081),(29,box454)] [] 7308
private theorem checked169 : leaf169.checkCount tally 6 376740 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 28 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1082 : List (Fin 29) := [3,6,7,15,16,20,22]
private noncomputable def pos170 := box1082 :: pos168
private noncomputable def neg170 := box1082 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1082 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1082 ||| a) eq168
private noncomputable def box1083 : List (Fin 29) := [2,6,10,14,19,21,28]
private noncomputable def box1084 : List (Fin 29) := [4,10,11,13,18,19,26]
private noncomputable def box1085 : List (Fin 29) := [2,8,11,13,19,23,26]
private noncomputable def box1086 : List (Fin 29) := [2,7,11,14,19,23,26]
private noncomputable def box1087 : List (Fin 29) := [2,8,10,11,17,25,28]
private noncomputable def box1088 : List (Fin 29) := [1,8,11,14,18,23,28]
private noncomputable def box1089 : List (Fin 29) := [2,8,11,17,18,19,28]
private noncomputable def box1090 : List (Fin 29) := [1,10,12,16,19,23,26]
private noncomputable def box1091 : List (Fin 29) := [2,5,12,17,22,24,25]
private noncomputable def box1092 : List (Fin 29) := [2,5,11,12,21,23,28]
private noncomputable def box1093 : List (Fin 29) := [4,7,11,12,18,19,28]
private noncomputable def box1094 : List (Fin 29) := [2,4,10,16,19,23,28]
private noncomputable def box1095 : List (Fin 29) := [2,10,11,12,18,21,28]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(203,box1083),(1160,box17),(15370,box1082),(8004,box16),(116,box1084),(12441,box15),(1044,box1085),(1537,box1086),(5249,box1087),(2697,box1088),(435,box1089),(2900,box1090),(174,box1091),(986,box1092),(58,box1093),(2494,box1094),(1479,box1095)] [] 13601
private theorem checked171 : leaf171.checkCount tally 6 376740 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1096 : List (Fin 29) := [2,4,6,8,15,23,28]
private noncomputable def pos172 := box1096 :: pos170
private noncomputable def neg172 := box1096 :: seedNeg
private noncomputable def mask172 : Nat := unionDigits% 29 1 1 mask128 [1,5,8,11,18,22,25] [0,4,7,17,22,23,27] [1,2,11,15,17,22,25] [1,2,7,12,20,23,26] [1,4,6,8,11,25,28] [1,2,3,10,20,26,28] [3,6,7,15,16,20,22] [2,4,6,8,15,23,28]
private theorem cached172 : fullMask 1 box1096 ||| mask170 = mask172 := by decide +kernel
private theorem eq172 : fullUnion 1 pos172 = mask172 := (congrArg (fun a => fullMask 1 box1096 ||| a) eq170).trans cached172
private noncomputable def box1097 : List (Fin 29) := [3,7,11,13,18,22,26]
private noncomputable def box1098 : List (Fin 29) := [7,11,13,16,17,20,22]
private noncomputable def box1099 : List (Fin 29) := [3,7,12,15,17,22,25]
private noncomputable def box1100 : List (Fin 29) := [3,10,12,15,17,19,26]
private noncomputable def box1101 : List (Fin 29) := [1,10,16,17,19,21,26]
private noncomputable def leaf173 : SignCertificate.Tree 29 := .leaf [(203,box1096),(203,box15),(145,box1097),(174,box14),(29,box1098),(29,box1099),(29,box1100),(29,box1101)] [] 203
private theorem checked173 : leaf173.checkCount tally 6 376740 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 28 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1102 : List (Fin 29) := [1,4,11,14,17,21,25]
private noncomputable def pos174 := box1102 :: pos172
private noncomputable def neg174 := box1102 :: seedNeg
private noncomputable def mask174 := fullMask 1 box1102 ||| mask172
private theorem eq174 : fullUnion 1 pos174 = mask174 := congrArg (fun a => fullMask 1 box1102 ||| a) eq172
private noncomputable def box1103 : List (Fin 29) := [3,6,10,16,18,19,28]
private noncomputable def box1104 : List (Fin 29) := [2,7,9,15,20,23,26]
private noncomputable def box1105 : List (Fin 29) := [2,7,8,13,19,23,28]
private noncomputable def box1106 : List (Fin 29) := [3,8,10,15,16,22,26]
private noncomputable def box1107 : List (Fin 29) := [3,6,8,12,20,22,28]
private noncomputable def box1108 : List (Fin 29) := [6,7,10,12,16,22,26]
private noncomputable def box1109 : List (Fin 29) := [3,8,11,12,16,20,28]
private noncomputable def box1110 : List (Fin 29) := [6,8,11,15,18,20,23]
private noncomputable def box1111 : List (Fin 29) := [3,7,12,14,18,20,26]
private noncomputable def box1112 : List (Fin 29) := [3,7,8,15,19,20,28]
private noncomputable def box1113 : List (Fin 29) := [2,5,8,16,19,23,28]
private noncomputable def box1114 : List (Fin 29) := [2,6,10,15,20,23,26]
private noncomputable def leaf175 : SignCertificate.Tree 29 := .leaf [(116,box17),(464,box1102),(87,box1103),(116,box1104),(116,box1105),(290,box15),(29,box1106),(87,box1107),(116,box1108),(29,box1109),(58,box1110),(29,box1111),(29,box1112),(58,box1113),(58,box1114)] [] 406
private theorem checked175 : leaf175.checkCount tally 6 376740 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 28 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1115 : List (Fin 29) := [1,3,5,11,17,25,27]
private noncomputable def pos176 := box1115 :: pos174
private noncomputable def neg176 := box1115 :: seedNeg
private noncomputable def mask176 := fullMask 1 box1115 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1115 ||| a) eq174
private noncomputable def box1116 : List (Fin 29) := [4,8,13,15,19,20,23]
private noncomputable def box1117 : List (Fin 29) := [4,7,9,16,20,22,24]
private noncomputable def box1118 : List (Fin 29) := [2,6,9,14,18,22,28]
private noncomputable def box1119 : List (Fin 29) := [2,7,10,12,18,22,28]
private noncomputable def box1120 : List (Fin 29) := [2,7,12,14,16,21,28]
private noncomputable def box1121 : List (Fin 29) := [2,7,10,16,19,22,26]
private noncomputable def box1122 : List (Fin 29) := [2,6,8,15,19,22,28]
private noncomputable def box1123 : List (Fin 29) := [7,8,10,15,18,21,23]
private noncomputable def box1124 : List (Fin 29) := [6,10,12,14,16,21,23]
private noncomputable def box1125 : List (Fin 29) := [5,9,13,15,16,21,23]
private noncomputable def leaf177 : SignCertificate.Tree 29 := .leaf [(87,box1116),(203,box1115),(29,box1117),(87,box15),(87,box16),(29,box14),(29,box1118),(29,box1119),(29,box1120),(58,box1121),(29,box493),(29,box1122),(58,box1123),(29,box1124),(29,box1125)] [] 203
private theorem checked177 : leaf177.checkCount tally 6 376740 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 28 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1126 : List (Fin 29) := [4,6,11,12,15,18,20]
private noncomputable def pos178 := box1126 :: pos176
private noncomputable def neg178 := box1126 :: seedNeg
private noncomputable def mask178 := fullMask 1 box1126 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1126 ||| a) eq176
private noncomputable def box1127 : List (Fin 29) := [2,8,9,15,19,23,26]
private noncomputable def box1128 : List (Fin 29) := [1,5,7,16,22,26,28]
private noncomputable def box1129 : List (Fin 29) := [2,7,8,17,19,25,26]
private noncomputable def box1130 : List (Fin 29) := [2,7,8,15,17,23,28]
private noncomputable def box1131 : List (Fin 29) := [1,8,12,17,22,23,25]
private noncomputable def box1132 : List (Fin 29) := [2,5,9,15,21,25,26]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(203,box17),(232,box1126),(87,box15),(58,box1127),(58,box1128),(29,box1129),(58,box1130),(58,box1131),(29,box1104),(29,box1132)] [] 203
private theorem checked179 : leaf179.checkCount tally 6 376740 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1133 : List (Fin 29) := [3,6,8,15,17,19,23]
private noncomputable def pos180 := box1133 :: pos178
private noncomputable def neg180 := box1133 :: seedNeg
private noncomputable def mask180 := fullMask 1 box1133 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1133 ||| a) eq178
private noncomputable def box1134 : List (Fin 29) := [2,5,9,14,19,22,28]
private noncomputable def box1135 : List (Fin 29) := [3,5,8,16,19,24,26]
private noncomputable def box1136 : List (Fin 29) := [6,7,10,11,16,21,27]
private noncomputable def box1137 : List (Fin 29) := [3,8,11,12,16,21,27]
private noncomputable def box1138 : List (Fin 29) := [1,10,11,16,20,22,26]
private noncomputable def box1139 : List (Fin 29) := [2,7,10,11,20,22,28]
private noncomputable def box1140 : List (Fin 29) := [2,9,13,14,16,19,28]
private noncomputable def box1141 : List (Fin 29) := [2,10,12,15,16,22,26]
private noncomputable def box1142 : List (Fin 29) := [1,7,11,14,16,26,28]
private noncomputable def box1143 : List (Fin 29) := [2,6,11,14,16,22,28]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(58,box1134),(1044,box16),(29,box17),(1131,box15),(29,box1135),(1305,box1133),(29,box1136),(29,box1137),(116,box14),(87,box1138),(725,box1139),(87,box1140),(29,box1141),(29,box1142),(319,box1143)] [] 1218
private theorem checked181 : leaf181.checkCount tally 6 376740 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1144 : List (Fin 29) := [1,3,11,17,19,22,23]
private noncomputable def pos182 := box1144 :: pos180
private noncomputable def neg182 := box1144 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1144 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1144 ||| a) eq180
private noncomputable def box1145 : List (Fin 29) := [2,5,6,15,20,26,28]
private noncomputable def box1146 : List (Fin 29) := [4,7,10,13,15,23,26]
private noncomputable def box1147 : List (Fin 29) := [3,6,10,14,16,20,28]
private noncomputable def box1148 : List (Fin 29) := [2,5,8,13,17,26,28]
private noncomputable def box1149 : List (Fin 29) := [2,6,8,16,20,24,26]
private noncomputable def box1150 : List (Fin 29) := [2,7,8,14,20,21,28]
private noncomputable def box1151 : List (Fin 29) := [2,7,8,15,19,21,28]
private noncomputable def box1152 : List (Fin 29) := [5,7,8,13,15,21,28]
private noncomputable def box1153 : List (Fin 29) := [4,7,9,14,17,21,26]
private noncomputable def box1154 : List (Fin 29) := [4,7,11,14,16,20,26]
private noncomputable def box1155 : List (Fin 29) := [4,7,8,12,15,25,27]
private noncomputable def box1156 : List (Fin 29) := [2,6,11,12,15,25,28]
private noncomputable def box1157 : List (Fin 29) := [6,7,10,14,16,21,25]
private noncomputable def box1158 : List (Fin 29) := [2,6,7,15,18,24,28]
private noncomputable def box1159 : List (Fin 29) := [5,8,10,12,16,20,26]
private noncomputable def box1160 : List (Fin 29) := [2,8,10,15,16,22,27]
private noncomputable def box1161 : List (Fin 29) := [2,4,8,12,21,25,28]
private noncomputable def box1162 : List (Fin 29) := [4,8,10,12,15,23,26]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(232,box1145),(87,box1146),(2059,box1144),(2001,box15),(377,box1147),(116,box1148),(29,box1149),(377,box1150),(174,box1151),(29,box1152),(261,box1153),(377,box1154),(58,box1155),(609,box16),(145,box1156),(841,box1157),(232,box1158),(232,box1159),(377,box1160),(551,box1161),(290,box1162)] [(203,box835)] 2233
private theorem checked183 : leaf183.checkCount tally 6 376740 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1163 : List (Fin 29) := [1,6,8,11,15,22,28]
private noncomputable def pos184 := box1163 :: pos182
private noncomputable def neg184 := box1163 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1163 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1163 ||| a) eq182
private noncomputable def box1164 : List (Fin 29) := [2,4,12,15,19,23,27]
private noncomputable def box1165 : List (Fin 29) := [2,7,13,16,18,20,26]
private noncomputable def box1166 : List (Fin 29) := [3,5,10,17,19,21,26]
private noncomputable def box1167 : List (Fin 29) := [3,5,11,14,20,23,25]
private noncomputable def box1168 : List (Fin 29) := [3,7,10,14,20,21,25]
private noncomputable def box1169 : List (Fin 29) := [4,9,10,13,17,20,25]
private noncomputable def box1170 : List (Fin 29) := [4,7,9,15,17,20,26]
private noncomputable def box1171 : List (Fin 29) := [4,9,12,16,17,20,23]
private noncomputable def box1172 : List (Fin 29) := [4,5,10,16,18,23,25]
private noncomputable def box1173 : List (Fin 29) := [3,5,9,14,17,23,27]
private noncomputable def box1174 : List (Fin 29) := [3,7,9,15,18,23,25]
private noncomputable def box1175 : List (Fin 29) := [3,7,10,13,18,23,25]
private noncomputable def box1176 : List (Fin 29) := [2,7,9,14,19,23,26]
private noncomputable def box1177 : List (Fin 29) := [2,4,14,17,19,23,26]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(87,box1164),(290,box15),(116,box16),(203,box17),(145,box1165),(609,box1163),(145,box1166),(232,box687),(87,box1167),(29,box1168),(87,box1169),(58,box1170),(87,box1171),(58,box1172),(29,box1173),(29,box1174),(87,box1175),(29,box1176),(116,box1177)] [] 609
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1178 : List (Fin 29) := [3,4,10,12,15,20,26]
private noncomputable def pos186 := box1178 :: pos184
private noncomputable def neg186 := box1178 :: seedNeg
private noncomputable def mask186 := fullMask 1 box1178 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1178 ||| a) eq184
private noncomputable def box1179 : List (Fin 29) := [1,6,8,17,20,23,28]
private noncomputable def box1180 : List (Fin 29) := [2,8,11,14,17,23,25]
private noncomputable def box1181 : List (Fin 29) := [2,7,10,14,19,23,25]
private noncomputable def box1182 : List (Fin 29) := [5,8,11,14,19,21,22]
private noncomputable def box1183 : List (Fin 29) := [1,6,11,16,19,21,28]
private noncomputable def box1184 : List (Fin 29) := [1,7,12,16,21,23,25]
private noncomputable def box1185 : List (Fin 29) := [2,6,8,16,19,22,27]
private noncomputable def box1186 : List (Fin 29) := [5,6,8,16,18,22,25]
private noncomputable def box1187 : List (Fin 29) := [1,7,14,17,20,22,25]
private noncomputable def box1188 : List (Fin 29) := [2,6,14,16,19,22,24]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(145,box1179),(406,box1178),(377,box15),(58,box1180),(174,box1181),(29,box1182),(145,box1183),(29,box1184),(29,box1185),(29,box14),(116,box723),(29,box1186),(87,box1187),(29,box1188)] [] 406
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1189 : List (Fin 29) := [2,4,7,11,18,23,28]
private noncomputable def pos188 := box1189 :: pos186
private noncomputable def neg188 := box1189 :: seedNeg
private noncomputable def mask188 : Nat := unionDigits% 29 1 1 mask172 [1,4,11,14,17,21,25] [1,3,5,11,17,25,27] [4,6,11,12,15,18,20] [3,6,8,15,17,19,23] [1,3,11,17,19,22,23] [1,6,8,11,15,22,28] [3,4,10,12,15,20,26] [2,4,7,11,18,23,28]
private theorem cached188 : fullMask 1 box1189 ||| mask186 = mask188 := by decide +kernel
private theorem eq188 : fullUnion 1 pos188 = mask188 := (congrArg (fun a => fullMask 1 box1189 ||| a) eq186).trans cached188
private noncomputable def box1190 : List (Fin 29) := [5,6,12,15,17,19,25]
private noncomputable def box1191 : List (Fin 29) := [3,8,12,15,16,19,25]
private noncomputable def box1192 : List (Fin 29) := [2,6,10,15,17,21,27]
private noncomputable def box1193 : List (Fin 29) := [2,8,10,13,17,22,26]
private noncomputable def box1194 : List (Fin 29) := [1,8,12,15,19,21,26]
private noncomputable def box1195 : List (Fin 29) := [1,6,13,15,20,22,26]
private noncomputable def box1196 : List (Fin 29) := [1,9,12,15,17,22,26]
private noncomputable def box1197 : List (Fin 29) := [1,5,14,16,21,22,26]
private noncomputable def box1198 : List (Fin 29) := [3,6,10,15,17,21,26]
private noncomputable def box1199 : List (Fin 29) := [5,8,9,12,17,20,25]
private noncomputable def box1200 : List (Fin 29) := [3,7,12,14,17,20,25]
private noncomputable def box1201 : List (Fin 29) := [5,8,10,14,17,20,23]
private noncomputable def box1202 : List (Fin 29) := [4,6,9,14,17,22,25]
private noncomputable def box1203 : List (Fin 29) := [6,8,11,14,16,19,23]
private noncomputable def box1204 : List (Fin 29) := [2,5,10,16,17,22,27]
private noncomputable def box1205 : List (Fin 29) := [1,7,10,16,17,22,28]
private noncomputable def box1206 : List (Fin 29) := [1,6,10,16,19,24,26]
private noncomputable def box1207 : List (Fin 29) := [2,6,11,17,19,21,25]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(87,box14),(58,box1190),(725,box15),(1421,box1189),(551,box1191),(58,box1192),(58,box1193),(232,box1194),(841,box1195),(116,box1196),(174,box1197),(870,box17),(145,box1198),(522,box1199),(58,box1200),(116,box1201),(261,box1202),(145,box1203),(29,box1204),(203,box1205),(58,box1206),(58,box1207)] [(58,box835)] 1624
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1208 : List (Fin 29) := [1,8,12,16,17,20,26]
private noncomputable def box1209 : List (Fin 29) := [1,8,12,15,17,23,25]
private noncomputable def box1210 : List (Fin 29) := [1,8,12,14,16,19,28]
private noncomputable def box1211 : List (Fin 29) := [1,8,12,13,18,22,26]
private noncomputable def box1212 : List (Fin 29) := [2,8,9,14,17,23,25]
private noncomputable def box1213 : List (Fin 29) := [1,4,7,18,22,24,27]
private noncomputable def box1214 : List (Fin 29) := [4,6,9,11,17,19,28]
private noncomputable def box1215 : List (Fin 29) := [3,6,10,11,17,20,28]
private noncomputable def box1216 : List (Fin 29) := [5,9,10,11,18,20,23]
private noncomputable def box1217 : List (Fin 29) := [3,6,9,15,16,21,26]
private noncomputable def box1218 : List (Fin 29) := [2,6,11,17,21,22,23]
private noncomputable def box1219 : List (Fin 29) := [2,5,7,15,19,22,28]
private noncomputable def box1220 : List (Fin 29) := [6,7,13,15,17,19,21]
private noncomputable def box1221 : List (Fin 29) := [5,7,11,16,17,19,22]
private noncomputable def box1222 : List (Fin 29) := [4,9,11,14,16,18,23]
private noncomputable def box1223 : List (Fin 29) := [4,7,11,15,16,20,23]
private noncomputable def box1224 : List (Fin 29) := [3,4,11,13,17,23,27]
private noncomputable def box1225 : List (Fin 29) := [2,6,11,13,18,23,25]
private noncomputable def box1226 : List (Fin 29) := [1,7,9,13,18,22,28]
private noncomputable def box1227 : List (Fin 29) := [4,5,8,12,19,22,26]
private noncomputable def box1228 : List (Fin 29) := [4,6,9,12,18,21,25]
private noncomputable def box1229 : List (Fin 29) := [1,4,8,16,18,25,28]
private noncomputable def leaf190 : SignCertificate.Tree 29 := .leaf [(63713,box1208),(15428,box1209),(3683,box1210),(6554,box1211),(33611,box1212),(7018,box1213),(15428,box1214),(28594,box1215),(3944,box1216),(37990,box1217),(30653,box16),(106865,box17),(8555,box1218),(70383,box1219),(3103,box1220),(5017,box1221),(580,box1222),(48488,box1223),(1943,box1224),(62843,box1225),(41383,box1226),(59566,box15),(36482,box1227),(18879,box1228),(15921,box1229)] [] 175392
private theorem checked190 : leaf190.checkCount tally 6 376740 mask188 pos188 seedNeg := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf190 thresholdOK eq188 checked190
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 seedNeg := SignCertificate.splitExcludes box1189 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 seedNeg := SignCertificate.splitExcludes box1178 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 seedNeg := SignCertificate.splitExcludes box1163 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos180 seedNeg := SignCertificate.splitExcludes box1144 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 28 6 pos178 seedNeg := SignCertificate.splitExcludes box1133 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 28 6 pos176 seedNeg := SignCertificate.splitExcludes box1126 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 28 6 pos174 seedNeg := SignCertificate.splitExcludes box1115 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 28 6 pos172 seedNeg := SignCertificate.splitExcludes box1102 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 seedNeg := SignCertificate.splitExcludes box1096 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 28 6 pos168 seedNeg := SignCertificate.splitExcludes box1082 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 seedNeg := SignCertificate.splitExcludes box1063 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 seedNeg := SignCertificate.splitExcludes box1054 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.splitExcludes box1040 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box1025 (by decide) ok164 ok163
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box835 (by decide) ok162 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box823 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box814 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box799 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box793 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box788 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box783 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box775 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box767 (by decide) ok118 ok117
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok116 ok1

theorem region18 : SignCertificate.Excludes 28 6 [[0,3,8,15,16,24,28],[2,3,10,11,16,21,23],[3,6,7,11,17,19,22],[5,6,8,9,13,17,22],[1,5,8,10,15,18,27],[1,5,11,13,16,18,22],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,9,12,16,20,21,25],[0,5,9,13,18,24,27],[0,4,12,14,20,24,26],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
