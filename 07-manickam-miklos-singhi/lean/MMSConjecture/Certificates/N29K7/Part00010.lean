import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,8,10,15,18,20,26]
private noncomputable def box1 : List (Fin 29) := [1,4,8,13,17,20,26]
private noncomputable def box2 : List (Fin 29) := [2,6,9,11,15,20,23]
private noncomputable def box3 : List (Fin 29) := [2,5,8,9,15,17,28]
private noncomputable def box4 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box5 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box6 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box7 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box8 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box9 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box10 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box11 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box12 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12]
private noncomputable def box13 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def box14 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box13,box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24] [2,5,8,9,15,17,28] [2,6,9,11,15,20,23] [1,4,8,13,17,20,26] [0,8,10,15,18,20,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box15 : List (Fin 29) := [0,5,11,14,18,22,27]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [3,7,8,10,17,20,23]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [2,6,12,15,16,26,28]
private noncomputable def box18 : List (Fin 29) := [2,6,9,13,21,24,28]
private noncomputable def box19 : List (Fin 29) := [4,6,9,14,16,24,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box16),(174,box13),(203,box15),(58,box17),(116,box18),(87,box14),(29,box19)] [(29,box0)] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box20 : List (Fin 29) := [2,3,8,11,15,20,28]
private noncomputable def pos3 := box20 :: pos1
private noncomputable def neg3 := box20 :: neg0
private noncomputable def mask3 := fullMask 1 box20 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box20 ||| a) eq1
private noncomputable def box21 : List (Fin 29) := [4,6,9,13,20,23,27]
private noncomputable def box22 : List (Fin 29) := [5,6,11,13,17,23,27]
private noncomputable def box23 : List (Fin 29) := [5,6,9,17,18,22,27]
private noncomputable def box24 : List (Fin 29) := [5,9,13,16,17,23,24]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box20),(232,box14),(87,box21),(58,box22),(58,box23),(29,box24)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box25 : List (Fin 29) := [3,6,9,12,15,20,23]
private noncomputable def pos5 := box25 :: pos3
private noncomputable def neg5 := box25 :: neg0
private noncomputable def mask5 := fullMask 1 box25 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box25 ||| a) eq3
private noncomputable def box26 : List (Fin 29) := [2,8,10,15,17,25,27]
private noncomputable def box27 : List (Fin 29) := [2,8,11,12,17,26,28]
private noncomputable def box28 : List (Fin 29) := [2,5,8,13,21,27,28]
private noncomputable def box29 : List (Fin 29) := [2,4,8,16,21,26,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(29,box26),(174,box14),(232,box25),(87,box13),(145,box15),(29,box27),(58,box28),(87,box29)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box30 : List (Fin 29) := [0,2,6,14,22,25,27]
private noncomputable def pos7 := box30 :: pos5
private noncomputable def neg7 := box30 :: neg0
private noncomputable def mask7 := fullMask 1 box30 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box30 ||| a) eq5
private noncomputable def box31 : List (Fin 29) := [5,8,10,11,16,18,21]
private noncomputable def pos8 := box31 :: pos5
private noncomputable def neg8 := box31 :: neg7
private noncomputable def mask8 := fullMask 1 box31 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box31 ||| a) eq5
private noncomputable def box32 : List (Fin 29) := [2,7,15,17,19,20,28]
private noncomputable def box33 : List (Fin 29) := [2,4,12,17,18,24,28]
private noncomputable def box34 : List (Fin 29) := [3,7,9,12,19,23,28]
private noncomputable def box35 : List (Fin 29) := [3,4,9,17,19,24,28]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(29,box32),(261,box30),(290,box31),(29,box33),(145,box13),(58,box34),(29,box35)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box36 : List (Fin 29) := [1,6,8,11,17,21,25]
private noncomputable def pos10 := box36 :: pos8
private noncomputable def neg10 := box36 :: neg7
private noncomputable def mask10 := fullMask 1 box36 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box36 ||| a) eq8
private noncomputable def box37 : List (Fin 29) := [2,7,9,15,20,23,27]
private noncomputable def box38 : List (Fin 29) := [3,9,13,15,19,23,24]
private noncomputable def box39 : List (Fin 29) := [3,9,13,16,19,20,26]
private noncomputable def box40 : List (Fin 29) := [3,10,13,16,18,20,26]
private noncomputable def box41 : List (Fin 29) := [2,5,9,15,20,23,28]
private noncomputable def box42 : List (Fin 29) := [2,4,9,16,20,24,28]
private noncomputable def box43 : List (Fin 29) := [2,4,10,15,19,24,28]
private noncomputable def box44 : List (Fin 29) := [3,5,9,15,20,23,27]
private noncomputable def box45 : List (Fin 29) := [3,5,10,14,20,23,27]
private noncomputable def box46 : List (Fin 29) := [3,7,12,16,19,20,27]
private noncomputable def box47 : List (Fin 29) := [3,7,10,15,16,22,28]
private noncomputable def box48 : List (Fin 29) := [3,7,10,13,16,23,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(58,box37),(1276,box36),(116,box14),(522,box15),(493,box13),(145,box38),(29,box39),(116,box40),(203,box41),(174,box42),(203,box43),(145,box44),(145,box45),(145,box46),(116,box47),(319,box48)] [] 1015
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box49 : List (Fin 29) := [2,4,8,15,17,20,24]
private noncomputable def pos12 := box49 :: pos10
private noncomputable def neg12 := box49 :: neg7
private noncomputable def mask12 := fullMask 1 box49 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box49 ||| a) eq10
private noncomputable def box50 : List (Fin 29) := [1,9,11,13,20,23,28]
private noncomputable def box51 : List (Fin 29) := [5,7,11,12,19,23,26]
private noncomputable def box52 : List (Fin 29) := [3,7,10,12,20,23,27]
private noncomputable def box53 : List (Fin 29) := [3,7,12,13,19,23,26]
private noncomputable def box54 : List (Fin 29) := [5,6,10,13,18,21,28]
private noncomputable def box55 : List (Fin 29) := [1,6,10,13,22,24,28]
private noncomputable def box56 : List (Fin 29) := [6,9,11,13,16,22,26]
private noncomputable def box57 : List (Fin 29) := [4,9,10,13,19,22,26]
private noncomputable def box58 : List (Fin 29) := [4,6,10,13,16,23,28]
private noncomputable def box59 : List (Fin 29) := [3,9,11,12,16,23,28]
private noncomputable def box60 : List (Fin 29) := [3,6,10,12,17,24,28]
private noncomputable def box61 : List (Fin 29) := [5,9,12,13,17,21,26]
private noncomputable def box62 : List (Fin 29) := [5,9,10,12,15,23,28]
private noncomputable def box63 : List (Fin 29) := [1,7,9,12,22,26,28]
private noncomputable def box64 : List (Fin 29) := [5,6,9,12,19,22,28]
private noncomputable def box65 : List (Fin 29) := [1,8,9,13,19,26,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(18763,box30),(30218,box49),(21286,box14),(3857,box50),(3248,box51),(1015,box52),(8120,box53),(14326,box15),(8439,box54),(290,box55),(3074,box56),(638,box57),(145,box58),(9599,box59),(493,box60),(3393,box61),(3103,box13),(1798,box62),(435,box63),(2900,box64),(6148,box65)] [] 34104
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box66 : List (Fin 29) := [2,3,6,12,13,24,28]
private noncomputable def pos14 := box66 :: pos12
private noncomputable def neg14 := box66 :: neg7
private noncomputable def mask14 := fullMask 1 box66 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box66 ||| a) eq12
private noncomputable def box67 : List (Fin 29) := [4,5,9,17,20,22,27]
private noncomputable def box68 : List (Fin 29) := [4,7,9,14,17,23,27]
private noncomputable def box69 : List (Fin 29) := [4,9,13,15,17,20,26]
private noncomputable def box70 : List (Fin 29) := [5,8,13,17,20,22,23]
private noncomputable def box71 : List (Fin 29) := [4,8,9,15,19,22,26]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(203,box66),(145,box15),(261,box14),(29,box67),(29,box68),(58,box69),(29,box70),(87,box71)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box72 : List (Fin 29) := [4,8,9,13,15,19,24]
private noncomputable def pos16 := box72 :: pos14
private noncomputable def neg16 := box72 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [3,7,8,10,17,20,23] [2,3,8,11,15,20,28] [3,6,9,12,15,20,23] [5,8,10,11,16,18,21] [1,6,8,11,17,21,25] [2,4,8,15,17,20,24] [2,3,6,12,13,24,28] [4,8,9,13,15,19,24]
private theorem cached16 : fullMask 1 box72 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box72 ||| a) eq14).trans cached16
private noncomputable def box73 : List (Fin 29) := [3,10,11,16,17,20,27]
private noncomputable def box74 : List (Fin 29) := [3,6,12,16,17,23,26]
private noncomputable def box75 : List (Fin 29) := [3,5,11,12,19,23,28]
private noncomputable def box76 : List (Fin 29) := [3,5,12,15,17,23,27]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(174,box30),(29,box73),(203,box72),(58,box15),(203,box14),(29,box74),(116,box75),(29,box76)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box77 : List (Fin 29) := [4,5,8,12,13,17,28]
private noncomputable def pos18 := box77 :: pos16
private noncomputable def neg18 := box77 :: neg7
private noncomputable def mask18 := fullMask 1 box77 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box77 ||| a) eq16
private noncomputable def box78 : List (Fin 29) := [2,9,14,16,19,23,24]
private noncomputable def box79 : List (Fin 29) := [3,9,11,15,20,23,24]
private noncomputable def box80 : List (Fin 29) := [3,6,12,16,19,20,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(174,box30),(203,box77),(232,box14),(29,box78),(174,box79),(29,box80)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box81 : List (Fin 29) := [3,7,10,13,17,20,22]
private noncomputable def pos20 := box81 :: pos18
private noncomputable def neg20 := box81 :: neg7
private noncomputable def mask20 := fullMask 1 box81 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box81 ||| a) eq18
private noncomputable def box82 : List (Fin 29) := [5,7,9,11,16,24,28]
private noncomputable def box83 : List (Fin 29) := [4,7,9,15,18,21,27]
private noncomputable def box84 : List (Fin 29) := [3,5,9,14,16,25,28]
private noncomputable def box85 : List (Fin 29) := [5,6,9,14,15,24,28]
private noncomputable def box86 : List (Fin 29) := [2,6,9,14,16,25,28]
private noncomputable def box87 : List (Fin 29) := [2,5,8,16,19,23,28]
private noncomputable def box88 : List (Fin 29) := [2,5,9,11,19,26,28]
private noncomputable def box89 : List (Fin 29) := [2,5,9,12,20,24,28]
private noncomputable def box90 : List (Fin 29) := [1,5,9,16,21,23,28]
private noncomputable def box91 : List (Fin 29) := [5,6,9,12,18,23,27]
private noncomputable def box92 : List (Fin 29) := [4,6,9,12,17,23,28]
private noncomputable def box93 : List (Fin 29) := [4,6,8,15,19,21,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(232,box30),(58,box82),(406,box81),(58,box83),(261,box13),(232,box14),(29,box84),(87,box15),(29,box85),(29,box86),(29,box87),(58,box88),(58,box89),(29,box90),(29,box91),(29,box92),(58,box93)] [(29,box9)] 406
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box94 : List (Fin 29) := [1,4,10,12,15,19,28]
private noncomputable def pos22 := box94 :: pos20
private noncomputable def neg22 := box94 :: neg7
private noncomputable def mask22 := fullMask 1 box94 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box94 ||| a) eq20
private noncomputable def box95 : List (Fin 29) := [2,5,8,17,19,24,27]
private noncomputable def box96 : List (Fin 29) := [5,9,12,16,17,21,24]
private noncomputable def box97 : List (Fin 29) := [5,8,9,13,17,24,26]
private noncomputable def box98 : List (Fin 29) := [3,7,8,13,19,23,27]
private noncomputable def box99 : List (Fin 29) := [3,6,9,14,20,23,26]
private noncomputable def box100 : List (Fin 29) := [3,5,9,14,21,24,26]
private noncomputable def box101 : List (Fin 29) := [3,8,11,16,20,22,24]
private noncomputable def box102 : List (Fin 29) := [5,8,13,17,18,22,23]
private noncomputable def box103 : List (Fin 29) := [2,6,11,13,22,23,26]
private noncomputable def box104 : List (Fin 29) := [3,7,9,13,17,24,27]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(58,box95),(87,box30),(29,box96),(203,box94),(29,box97),(145,box14),(29,box98),(87,box99),(29,box100),(29,box101),(58,box102),(29,box103),(29,box104)] [] 203
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box105 : List (Fin 29) := [1,3,5,13,17,23,28]
private noncomputable def pos24 := box105 :: pos22
private noncomputable def neg24 := box105 :: neg7
private noncomputable def mask24 := fullMask 1 box105 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box105 ||| a) eq22
private noncomputable def box106 : List (Fin 29) := [2,5,8,15,20,24,27]
private noncomputable def box107 : List (Fin 29) := [7,8,9,12,19,22,26]
private noncomputable def box108 : List (Fin 29) := [8,9,11,14,15,21,26]
private noncomputable def box109 : List (Fin 29) := [4,9,12,14,19,20,25]
private noncomputable def box110 : List (Fin 29) := [4,9,12,15,18,19,26]
private noncomputable def box111 : List (Fin 29) := [4,11,12,15,16,20,26]
private noncomputable def box112 : List (Fin 29) := [4,8,12,14,16,20,27]
private noncomputable def box113 : List (Fin 29) := [2,4,9,15,20,24,27]
private noncomputable def box114 : List (Fin 29) := [5,8,11,14,19,22,24]
private noncomputable def box115 : List (Fin 29) := [4,8,11,14,20,22,24]
private noncomputable def box116 : List (Fin 29) := [4,6,9,11,19,24,27]
private noncomputable def box117 : List (Fin 29) := [2,6,10,12,19,24,27]
private noncomputable def box118 : List (Fin 29) := [2,6,11,15,20,22,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(29,box106),(87,box30),(406,box105),(319,box14),(87,box107),(87,box108),(29,box109),(87,box110),(29,box111),(58,box112),(87,box113),(58,box114),(87,box115),(29,box116),(116,box117),(87,box118)] [] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box119 : List (Fin 29) := [1,3,6,9,16,26,28]
private noncomputable def pos26 := box119 :: pos24
private noncomputable def neg26 := box119 :: neg7
private noncomputable def mask26 := fullMask 1 box119 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box119 ||| a) eq24
private noncomputable def box120 : List (Fin 29) := [2,4,12,14,19,23,27]
private noncomputable def box121 : List (Fin 29) := [4,7,11,13,19,22,25]
private noncomputable def box122 : List (Fin 29) := [2,10,12,15,19,22,24]
private noncomputable def box123 : List (Fin 29) := [5,10,13,15,17,20,24]
private noncomputable def box124 : List (Fin 29) := [2,8,13,15,20,22,24]
private noncomputable def box125 : List (Fin 29) := [5,8,13,14,19,22,23]
private noncomputable def box126 : List (Fin 29) := [4,7,12,15,17,21,25]
private noncomputable def box127 : List (Fin 29) := [4,8,11,15,19,21,24]
private noncomputable def box128 : List (Fin 29) := [2,8,12,15,20,23,24]
private noncomputable def box129 : List (Fin 29) := [5,8,10,12,15,23,27]
private noncomputable def box130 : List (Fin 29) := [5,7,12,14,19,20,25]
private noncomputable def box131 : List (Fin 29) := [7,10,13,15,17,20,23]
private noncomputable def box132 : List (Fin 29) := [4,8,12,13,17,20,27]
private noncomputable def box133 : List (Fin 29) := [4,8,11,13,20,23,24]
private noncomputable def box134 : List (Fin 29) := [5,10,11,13,17,21,25]
private noncomputable def box135 : List (Fin 29) := [2,5,12,15,19,21,27]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(261,box120),(812,box119),(58,box121),(522,box14),(87,box122),(87,box123),(203,box124),(87,box125),(377,box15),(116,box126),(58,box127),(87,box128),(58,box129),(87,box130),(29,box131),(29,box132),(290,box133),(29,box134),(87,box135)] [] 812
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box136 : List (Fin 29) := [1,3,8,13,20,24,26]
private noncomputable def pos28 := box136 :: pos26
private noncomputable def neg28 := box136 :: neg7
private noncomputable def mask28 := fullMask 1 box136 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box136 ||| a) eq26
private noncomputable def box137 : List (Fin 29) := [4,6,11,15,19,21,25]
private noncomputable def box138 : List (Fin 29) := [2,4,12,15,17,23,28]
private noncomputable def box139 : List (Fin 29) := [3,7,9,14,15,23,28]
private noncomputable def box140 : List (Fin 29) := [4,6,9,14,15,23,28]
private noncomputable def box141 : List (Fin 29) := [4,7,9,12,15,23,28]
private noncomputable def box142 : List (Fin 29) := [3,6,10,12,17,22,28]
private noncomputable def box143 : List (Fin 29) := [3,5,9,12,19,22,28]
private noncomputable def box144 : List (Fin 29) := [3,6,11,14,17,20,28]
private noncomputable def box145 : List (Fin 29) := [5,9,12,15,17,20,24]
private noncomputable def box146 : List (Fin 29) := [2,6,11,12,17,23,28]
private noncomputable def box147 : List (Fin 29) := [2,6,11,15,17,22,27]
private noncomputable def box148 : List (Fin 29) := [4,8,13,15,17,19,26]
private noncomputable def box149 : List (Fin 29) := [4,8,13,15,19,21,23]
private noncomputable def box150 : List (Fin 29) := [5,6,12,15,17,21,25]
private noncomputable def box151 : List (Fin 29) := [4,5,9,14,16,23,28]
private noncomputable def box152 : List (Fin 29) := [2,5,9,14,19,23,27]
private noncomputable def box153 : List (Fin 29) := [4,9,11,15,16,19,27]
private noncomputable def box154 : List (Fin 29) := [4,6,10,14,19,22,25]
private noncomputable def box155 : List (Fin 29) := [4,9,12,14,17,19,26]
private noncomputable def box156 : List (Fin 29) := [2,5,10,14,16,24,28]
private noncomputable def box157 : List (Fin 29) := [4,7,12,14,16,19,28]
private noncomputable def box158 : List (Fin 29) := [5,6,12,15,16,19,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(667,box137),(9976,box14),(11339,box136),(986,box138),(261,box139),(1102,box140),(1537,box141),(1218,box142),(3451,box15),(2407,box143),(232,box144),(812,box145),(2958,box146),(4350,box147),(87,box148),(957,box149),(783,box150),(725,box151),(3857,box152),(725,box153),(957,box154),(957,box155),(232,box156),(609,box157),(116,box158)] [] 12383
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box159 : List (Fin 29) := [2,5,8,12,19,23,26]
private noncomputable def pos30 := box159 :: pos28
private noncomputable def neg30 := box159 :: neg7
private noncomputable def mask30 := fullMask 1 box159 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box159 ||| a) eq28
private noncomputable def box160 : List (Fin 29) := [1,6,11,13,17,24,28]
private noncomputable def box161 : List (Fin 29) := [4,9,12,13,17,22,24]
private noncomputable def box162 : List (Fin 29) := [3,5,12,13,18,20,28]
private noncomputable def box163 : List (Fin 29) := [1,4,9,15,20,24,28]
private noncomputable def box164 : List (Fin 29) := [1,8,13,15,17,21,27]
private noncomputable def box165 : List (Fin 29) := [3,6,11,14,15,22,27]
private noncomputable def box166 : List (Fin 29) := [3,8,10,13,16,21,27]
private noncomputable def box167 : List (Fin 29) := [3,8,11,14,20,21,24]
private noncomputable def box168 : List (Fin 29) := [3,8,13,15,17,21,24]
private noncomputable def box169 : List (Fin 29) := [3,7,9,12,17,21,28]
private noncomputable def box170 : List (Fin 29) := [3,7,11,13,16,20,28]
private noncomputable def box171 : List (Fin 29) := [4,7,9,13,17,20,28]
private noncomputable def box172 : List (Fin 29) := [3,7,9,14,17,20,28]
private noncomputable def box173 : List (Fin 29) := [3,6,9,13,16,23,27]
private noncomputable def box174 : List (Fin 29) := [1,4,11,16,19,22,28]
private noncomputable def box175 : List (Fin 29) := [4,10,13,14,17,20,24]
private noncomputable def box176 : List (Fin 29) := [3,6,11,13,17,22,26]
private noncomputable def box177 : List (Fin 29) := [4,9,11,12,15,20,28]
private noncomputable def box178 : List (Fin 29) := [3,6,11,15,19,22,24]
private noncomputable def box179 : List (Fin 29) := [4,9,12,15,17,20,24]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(1160,box30),(522,box160),(87,box161),(87,box162),(3915,box14),(3973,box159),(2378,box163),(290,box164),(1131,box165),(319,box166),(87,box167),(406,box168),(58,box169),(232,box170),(377,box171),(493,box172),(1102,box173),(1073,box15),(522,box174),(841,box175),(290,box13),(812,box176),(406,box177),(290,box178),(174,box179)] [] 5075
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box180 : List (Fin 29) := [1,9,11,14,17,22,26]
private noncomputable def box181 : List (Fin 29) := [1,9,11,13,20,23,25]
private noncomputable def box182 : List (Fin 29) := [4,5,10,17,20,21,24]
private noncomputable def box183 : List (Fin 29) := [3,5,11,14,17,21,26]
private noncomputable def box184 : List (Fin 29) := [2,5,13,14,21,23,24]
private noncomputable def box185 : List (Fin 29) := [3,6,13,17,19,20,23]
private noncomputable def box186 : List (Fin 29) := [3,7,8,10,17,23,28]
private noncomputable def box187 : List (Fin 29) := [3,8,12,15,18,19,24]
private noncomputable def box188 : List (Fin 29) := [2,10,11,13,16,21,26]
private noncomputable def box189 : List (Fin 29) := [5,6,10,13,16,21,26]
private noncomputable def box190 : List (Fin 29) := [1,8,9,15,19,21,27]
private noncomputable def box191 : List (Fin 29) := [2,5,9,12,20,22,28]
private noncomputable def box192 : List (Fin 29) := [2,4,9,12,19,24,28]
private noncomputable def box193 : List (Fin 29) := [2,5,9,13,18,22,28]
private noncomputable def box194 : List (Fin 29) := [2,8,9,13,18,21,27]
private noncomputable def box195 : List (Fin 29) := [1,4,10,13,20,23,28]
private noncomputable def box196 : List (Fin 29) := [1,7,11,13,17,21,28]
private noncomputable def box197 : List (Fin 29) := [1,5,10,13,17,24,28]
private noncomputable def box198 : List (Fin 29) := [1,5,11,15,19,20,28]
private noncomputable def box199 : List (Fin 29) := [4,6,9,12,15,23,27]
private noncomputable def box200 : List (Fin 29) := [4,7,11,13,16,20,26]
private noncomputable def box201 : List (Fin 29) := [3,8,9,13,16,23,26]
private noncomputable def box202 : List (Fin 29) := [4,7,9,12,16,23,26]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(3625,box180),(290,box181),(17197,box30),(6177,box182),(2233,box183),(290,box184),(1827,box185),(4350,box186),(12238,box187),(7424,box14),(957,box188),(1450,box189),(1943,box190),(957,box191),(261,box192),(1566,box193),(2117,box194),(4002,box195),(754,box196),(4379,box197),(7076,box198),(2088,box199),(3016,box200),(2697,box201),(7801,box202)] [] 23345
private theorem checked32 : leaf32.checkCount tally 6 376740 mask30 pos30 neg7 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq30 checked32
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg7 := SignCertificate.splitExcludes box159 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg7 := SignCertificate.splitExcludes box136 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg7 := SignCertificate.splitExcludes box119 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg7 := SignCertificate.splitExcludes box105 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg7 := SignCertificate.splitExcludes box94 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg7 := SignCertificate.splitExcludes box81 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg7 := SignCertificate.splitExcludes box77 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box72 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box66 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box49 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box36 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box31 (by decide) ok10 ok9
private noncomputable def box203 : List (Fin 29) := [0,6,10,13,14,25,27]
private noncomputable def pos33 := box203 :: pos7
private noncomputable def neg33 := box203 :: neg0
private noncomputable def mask33 := fullMask 1 box203 ||| mask7
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box203 ||| a) eq7
private noncomputable def box204 : List (Fin 29) := [3,4,8,12,15,20,26]
private noncomputable def pos34 := box204 :: pos7
private noncomputable def neg34 := box204 :: neg33
private noncomputable def mask34 := fullMask 1 box204 ||| mask7
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box204 ||| a) eq7
private noncomputable def box205 : List (Fin 29) := [2,6,11,14,17,23,28]
private noncomputable def box206 : List (Fin 29) := [1,7,9,14,22,24,28]
private noncomputable def box207 : List (Fin 29) := [2,10,13,16,22,23,24]
private noncomputable def box208 : List (Fin 29) := [5,6,13,16,20,22,24]
private noncomputable def box209 : List (Fin 29) := [2,6,9,16,19,24,27]
private noncomputable def box210 : List (Fin 29) := [2,8,9,12,19,24,28]
private noncomputable def box211 : List (Fin 29) := [2,5,9,13,21,24,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(58,box13),(435,box204),(145,box205),(58,box206),(290,box15),(406,box14),(29,box207),(29,box208),(29,box209),(29,box210),(174,box211)] [] 406
private theorem checked35 : leaf35.checkCount tally 6 376740 mask7 pos7 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos7 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq7 checked35
private noncomputable def box212 : List (Fin 29) := [2,4,6,9,15,24,28]
private noncomputable def pos36 := box212 :: pos34
private noncomputable def neg36 := box212 :: neg33
private noncomputable def mask36 := fullMask 1 box212 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box212 ||| a) eq34
private noncomputable def box213 : List (Fin 29) := [3,8,10,13,20,23,26]
private noncomputable def box214 : List (Fin 29) := [2,5,13,17,20,23,26]
private noncomputable def box215 : List (Fin 29) := [3,10,13,14,17,23,25]
private noncomputable def box216 : List (Fin 29) := [3,8,12,15,17,22,26]
private noncomputable def box217 : List (Fin 29) := [3,8,13,16,17,20,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(203,box212),(232,box14),(116,box213),(29,box214),(203,box15),(29,box215),(29,box216),(29,box217)] [(29,box30)] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box218 : List (Fin 29) := [2,4,8,15,18,20,24]
private noncomputable def pos38 := box218 :: pos36
private noncomputable def neg38 := box218 :: neg33
private noncomputable def mask38 := fullMask 1 box218 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box218 ||| a) eq36
private noncomputable def box219 : List (Fin 29) := [3,5,11,12,20,23,28]
private noncomputable def box220 : List (Fin 29) := [4,8,9,12,16,23,28]
private noncomputable def box221 : List (Fin 29) := [1,9,11,16,17,23,28]
private noncomputable def box222 : List (Fin 29) := [3,7,9,12,20,22,28]
private noncomputable def box223 : List (Fin 29) := [3,6,12,13,20,23,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(174,box14),(174,box203),(58,box219),(290,box218),(29,box220),(87,box221),(29,box15),(29,box222),(29,box223)] [(58,box0)] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box224 : List (Fin 29) := [3,4,9,12,16,21,24]
private noncomputable def pos40 := box224 :: pos38
private noncomputable def neg40 := box224 :: neg33
private noncomputable def mask40 : Nat := unionDigits% 29 1 1 seedMask [3,7,8,10,17,20,23] [2,3,8,11,15,20,28] [3,6,9,12,15,20,23] [0,2,6,14,22,25,27] [3,4,8,12,15,20,26] [2,4,6,9,15,24,28] [2,4,8,15,18,20,24] [3,4,9,12,16,21,24]
private theorem cached40 : fullMask 1 box224 ||| mask38 = mask40 := by decide +kernel
private theorem eq40 : fullUnion 1 pos40 = mask40 := (congrArg (fun a => fullMask 1 box224 ||| a) eq38).trans cached40
private noncomputable def box225 : List (Fin 29) := [2,6,8,17,19,23,28]
private noncomputable def box226 : List (Fin 29) := [2,5,10,15,18,23,28]
private noncomputable def box227 : List (Fin 29) := [2,8,12,15,17,23,26]
private noncomputable def box228 : List (Fin 29) := [2,6,13,17,19,20,28]
private noncomputable def box229 : List (Fin 29) := [2,7,11,14,20,23,26]
private noncomputable def box230 : List (Fin 29) := [2,7,12,15,19,22,26]
private noncomputable def box231 : List (Fin 29) := [1,6,8,15,20,26,28]
private noncomputable def box232 : List (Fin 29) := [2,7,8,13,19,25,28]
private noncomputable def box233 : List (Fin 29) := [5,8,11,13,19,20,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(116,box14),(203,box224),(29,box225),(29,box226),(145,box15),(29,box227),(58,box203),(29,box228),(29,box229),(29,box230),(87,box231),(29,box232),(29,box233)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box234 : List (Fin 29) := [1,3,8,12,19,23,26]
private noncomputable def pos42 := box234 :: pos40
private noncomputable def neg42 := box234 :: neg33
private noncomputable def mask42 := fullMask 1 box234 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box234 ||| a) eq40
private noncomputable def box235 : List (Fin 29) := [2,6,13,16,17,21,28]
private noncomputable def box236 : List (Fin 29) := [2,6,12,15,18,22,27]
private noncomputable def box237 : List (Fin 29) := [5,10,11,14,17,20,25]
private noncomputable def box238 : List (Fin 29) := [6,7,11,15,19,21,24]
private noncomputable def box239 : List (Fin 29) := [5,7,11,14,20,22,24]
private noncomputable def box240 : List (Fin 29) := [4,7,9,15,18,20,28]
private noncomputable def box241 : List (Fin 29) := [4,6,11,14,17,20,28]
private noncomputable def box242 : List (Fin 29) := [5,6,9,14,16,22,28]
private noncomputable def box243 : List (Fin 29) := [4,8,9,15,17,20,28]
private noncomputable def box244 : List (Fin 29) := [4,9,12,15,17,22,24]
private noncomputable def box245 : List (Fin 29) := [3,5,11,15,17,22,28]
private noncomputable def box246 : List (Fin 29) := [2,5,11,14,17,24,28]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(87,box235),(29,box236),(29,box237),(116,box203),(261,box14),(580,box234),(58,box238),(58,box239),(29,box240),(29,box241),(87,box242),(29,box243),(58,box244),(87,box245),(58,box246),(87,box15)] [] 406
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box247 : List (Fin 29) := [1,3,5,9,13,27,28]
private noncomputable def pos44 := box247 :: pos42
private noncomputable def neg44 := box247 :: neg33
private noncomputable def mask44 := fullMask 1 box247 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box247 ||| a) eq42
private noncomputable def box248 : List (Fin 29) := [2,6,12,16,17,21,28]
private noncomputable def box249 : List (Fin 29) := [2,6,12,14,20,23,26]
private noncomputable def box250 : List (Fin 29) := [4,8,13,16,19,21,23]
private noncomputable def box251 : List (Fin 29) := [4,8,14,16,18,22,23]
private noncomputable def box252 : List (Fin 29) := [4,8,12,14,18,22,24]
private noncomputable def box253 : List (Fin 29) := [4,8,14,15,17,21,24]
private noncomputable def box254 : List (Fin 29) := [4,6,11,15,17,22,26]
private noncomputable def box255 : List (Fin 29) := [4,6,11,17,21,22,24]
private noncomputable def box256 : List (Fin 29) := [4,8,11,16,17,23,24]
private noncomputable def box257 : List (Fin 29) := [6,10,11,17,19,20,23]
private noncomputable def box258 : List (Fin 29) := [6,8,11,15,19,20,24]
private noncomputable def box259 : List (Fin 29) := [3,11,14,17,19,20,24]
private noncomputable def box260 : List (Fin 29) := [2,8,11,15,19,22,26]
private noncomputable def box261 : List (Fin 29) := [2,9,14,17,19,22,24]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(58,box248),(1711,box249),(58,box15),(2987,box247),(3045,box14),(58,box250),(232,box251),(667,box252),(841,box253),(116,box254),(174,box255),(348,box256),(696,box257),(290,box258),(58,box259),(609,box260),(58,box261),(609,box13)] [] 3045
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box262 : List (Fin 29) := [1,3,5,13,18,22,28]
private noncomputable def pos46 := box262 :: pos44
private noncomputable def neg46 := box262 :: neg33
private noncomputable def mask46 := fullMask 1 box262 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box262 ||| a) eq44
private noncomputable def box263 : List (Fin 29) := [4,8,10,12,20,24,25]
private noncomputable def box264 : List (Fin 29) := [5,8,12,16,17,20,24]
private noncomputable def box265 : List (Fin 29) := [6,8,11,14,17,21,24]
private noncomputable def box266 : List (Fin 29) := [4,9,10,12,17,23,26]
private noncomputable def box267 : List (Fin 29) := [4,8,10,11,17,24,27]
private noncomputable def box268 : List (Fin 29) := [4,8,9,14,17,23,26]
private noncomputable def box269 : List (Fin 29) := [2,8,11,12,20,23,27]
private noncomputable def box270 : List (Fin 29) := [2,6,9,15,20,23,27]
private noncomputable def box271 : List (Fin 29) := [2,9,11,15,17,23,26]
private noncomputable def box272 : List (Fin 29) := [6,7,9,15,17,24,25]
private noncomputable def box273 : List (Fin 29) := [7,8,11,12,16,20,27]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(609,box262),(29,box263),(290,box13),(116,box203),(435,box14),(29,box264),(174,box265),(87,box266),(58,box267),(145,box268),(29,box269),(261,box270),(87,box271),(29,box272),(145,box273)] [] 609
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box274 : List (Fin 29) := [3,7,8,10,16,20,25]
private noncomputable def pos48 := box274 :: pos46
private noncomputable def neg48 := box274 :: neg33
private noncomputable def mask48 := fullMask 1 box274 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box274 ||| a) eq46
private noncomputable def box275 : List (Fin 29) := [2,9,11,14,16,21,28]
private noncomputable def box276 : List (Fin 29) := [1,5,13,16,18,23,28]
private noncomputable def box277 : List (Fin 29) := [2,6,9,13,19,23,28]
private noncomputable def box278 : List (Fin 29) := [6,9,12,14,17,21,23]
private noncomputable def box279 : List (Fin 29) := [2,6,11,14,17,22,28]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box270),(203,box13),(203,box274),(29,box275),(29,box276),(174,box15),(116,box277),(29,box278),(29,box279)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box280 : List (Fin 29) := [2,7,8,9,20,22,23]
private noncomputable def pos50 := box280 :: pos48
private noncomputable def neg50 := box280 :: neg33
private noncomputable def mask50 := fullMask 1 box280 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box280 ||| a) eq48
private noncomputable def box281 : List (Fin 29) := [4,5,12,13,19,23,26]
private noncomputable def box282 : List (Fin 29) := [4,9,10,11,16,24,27]
private noncomputable def box283 : List (Fin 29) := [4,5,10,12,17,24,28]
private noncomputable def box284 : List (Fin 29) := [3,5,9,11,22,24,28]
private noncomputable def box285 : List (Fin 29) := [2,4,10,13,20,25,28]
private noncomputable def box286 : List (Fin 29) := [3,9,14,15,18,19,26]
private noncomputable def box287 : List (Fin 29) := [2,3,13,17,19,24,28]
private noncomputable def box288 : List (Fin 29) := [4,8,11,15,16,18,28]
private noncomputable def box289 : List (Fin 29) := [3,5,11,16,17,21,28]
private noncomputable def box290 : List (Fin 29) := [2,6,13,17,18,24,25]
private noncomputable def box291 : List (Fin 29) := [3,6,13,15,18,21,26]
private noncomputable def box292 : List (Fin 29) := [2,6,12,16,18,20,28]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(261,box281),(3451,box203),(58,box282),(4205,box280),(174,box283),(290,box284),(29,box285),(493,box286),(4147,box13),(174,box287),(406,box288),(1363,box14),(1189,box15),(3161,box289),(232,box290),(551,box291),(841,box292)] [] 5075
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box293 : List (Fin 29) := [2,5,10,15,17,18,22]
private noncomputable def pos52 := box293 :: pos50
private noncomputable def neg52 := box293 :: neg33
private noncomputable def mask52 := fullMask 1 box293 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box293 ||| a) eq50
private noncomputable def box294 : List (Fin 29) := [2,6,8,15,19,26,27]
private noncomputable def box295 : List (Fin 29) := [1,6,8,13,22,26,28]
private noncomputable def box296 : List (Fin 29) := [1,8,11,12,21,26,27]
private noncomputable def box297 : List (Fin 29) := [3,6,8,12,21,23,28]
private noncomputable def box298 : List (Fin 29) := [4,8,9,12,16,24,27]
private noncomputable def box299 : List (Fin 29) := [3,7,9,11,21,24,27]
private noncomputable def box300 : List (Fin 29) := [3,7,9,13,16,23,28]
private noncomputable def box301 : List (Fin 29) := [1,4,9,15,21,26,28]
private noncomputable def box302 : List (Fin 29) := [4,7,9,13,18,21,27]
private noncomputable def box303 : List (Fin 29) := [2,8,9,13,20,23,27]
private noncomputable def box304 : List (Fin 29) := [3,6,9,13,19,23,27]
private noncomputable def box305 : List (Fin 29) := [3,7,8,13,22,23,27]
private noncomputable def box306 : List (Fin 29) := [3,6,8,11,20,25,28]
private noncomputable def box307 : List (Fin 29) := [1,7,9,13,19,25,28]
private noncomputable def box308 : List (Fin 29) := [1,7,8,16,20,24,28]
private noncomputable def box309 : List (Fin 29) := [1,7,9,14,21,23,28]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(87,box294),(522,box295),(3248,box14),(7105,box293),(1624,box203),(406,box296),(4872,box13),(899,box297),(928,box298),(174,box299),(493,box300),(1218,box301),(87,box302),(696,box303),(2320,box304),(783,box305),(1653,box306),(580,box307),(1131,box308),(609,box309)] [] 7105
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box310 : List (Fin 29) := [2,6,9,12,13,17,28]
private noncomputable def pos54 := box310 :: pos52
private noncomputable def neg54 := box310 :: neg33
private noncomputable def mask54 := fullMask 1 box310 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box310 ||| a) eq52
private noncomputable def box311 : List (Fin 29) := [3,4,11,17,22,23,26]
private noncomputable def box312 : List (Fin 29) := [3,6,8,14,20,23,27]
private noncomputable def box313 : List (Fin 29) := [3,5,8,15,20,24,27]
private noncomputable def box314 : List (Fin 29) := [4,7,8,15,19,23,26]
private noncomputable def box315 : List (Fin 29) := [4,8,11,15,20,22,23]
private noncomputable def box316 : List (Fin 29) := [3,8,11,15,20,22,24]
private noncomputable def box317 : List (Fin 29) := [3,5,9,17,21,23,26]
private noncomputable def box318 : List (Fin 29) := [2,7,9,15,22,23,26]
private noncomputable def box319 : List (Fin 29) := [3,4,9,18,21,23,27]
private noncomputable def box320 : List (Fin 29) := [3,4,8,18,22,24,27]
private noncomputable def box321 : List (Fin 29) := [4,8,10,11,20,23,26]
private noncomputable def box322 : List (Fin 29) := [4,8,9,11,20,24,26]
private noncomputable def box323 : List (Fin 29) := [3,4,8,15,20,24,28]
private noncomputable def box324 : List (Fin 29) := [2,5,11,15,22,23,26]
private noncomputable def box325 : List (Fin 29) := [2,5,11,16,20,23,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(1247,box310),(87,box311),(754,box13),(899,box15),(1595,box14),(377,box312),(174,box313),(116,box314),(58,box315),(203,box316),(232,box317),(58,box318),(58,box319),(116,box320),(29,box321),(29,box322),(377,box323),(232,box324),(87,box325)] [] 1624
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box326 : List (Fin 29) := [3,5,8,11,15,22,27]
private noncomputable def pos56 := box326 :: pos54
private noncomputable def neg56 := box326 :: neg33
private noncomputable def mask56 : Nat := unionDigits% 29 1 1 mask40 [1,3,8,12,19,23,26] [1,3,5,9,13,27,28] [1,3,5,13,18,22,28] [3,7,8,10,16,20,25] [2,7,8,9,20,22,23] [2,5,10,15,17,18,22] [2,6,9,12,13,17,28] [3,5,8,11,15,22,27]
private theorem cached56 : fullMask 1 box326 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box326 ||| a) eq54).trans cached56
private noncomputable def box327 : List (Fin 29) := [2,8,9,15,17,22,28]
private noncomputable def box328 : List (Fin 29) := [2,6,12,15,19,20,28]
private noncomputable def box329 : List (Fin 29) := [5,8,14,15,17,20,23]
private noncomputable def box330 : List (Fin 29) := [2,6,12,13,17,22,28]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(203,box14),(203,box13),(29,box327),(203,box326),(29,box328),(116,box277),(29,box329),(29,box330)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box331 : List (Fin 29) := [1,3,8,12,19,23,28]
private noncomputable def pos58 := box331 :: pos56
private noncomputable def neg58 := box331 :: neg33
private noncomputable def mask58 := fullMask 1 box331 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box331 ||| a) eq56
private noncomputable def box332 : List (Fin 29) := [2,5,9,15,19,24,27]
private noncomputable def box333 : List (Fin 29) := [4,6,11,14,17,21,26]
private noncomputable def box334 : List (Fin 29) := [4,6,9,13,20,22,26]
private noncomputable def box335 : List (Fin 29) := [4,6,11,16,17,20,26]
private noncomputable def box336 : List (Fin 29) := [4,6,13,15,17,22,24]
private noncomputable def box337 : List (Fin 29) := [4,8,9,13,17,22,26]
private noncomputable def box338 : List (Fin 29) := [2,9,13,14,16,22,26]
private noncomputable def box339 : List (Fin 29) := [5,7,11,15,17,20,24]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(87,box332),(29,box13),(145,box14),(58,box203),(203,box331),(58,box333),(29,box334),(29,box335),(58,box15),(29,box336),(29,box337),(29,box338),(58,box339)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box340 : List (Fin 29) := [1,2,6,12,20,26,28]
private noncomputable def pos60 := box340 :: pos58
private noncomputable def neg60 := box340 :: neg33
private noncomputable def mask60 := fullMask 1 box340 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box340 ||| a) eq58
private noncomputable def box341 : List (Fin 29) := [3,4,10,15,19,23,27]
private noncomputable def box342 : List (Fin 29) := [3,8,10,15,18,23,24]
private noncomputable def box343 : List (Fin 29) := [3,5,9,15,17,24,27]
private noncomputable def box344 : List (Fin 29) := [4,7,9,13,17,21,27]
private noncomputable def box345 : List (Fin 29) := [4,8,9,14,15,22,27]
private noncomputable def box346 : List (Fin 29) := [3,9,11,13,16,23,25]
private noncomputable def box347 : List (Fin 29) := [4,8,12,13,16,21,24]
private noncomputable def box348 : List (Fin 29) := [4,9,11,13,17,19,25]
private noncomputable def box349 : List (Fin 29) := [4,7,11,15,17,19,25]
private noncomputable def box350 : List (Fin 29) := [4,8,11,14,17,22,23]
private noncomputable def box351 : List (Fin 29) := [5,7,9,14,18,22,24]
private noncomputable def box352 : List (Fin 29) := [5,8,12,14,17,19,23]
private noncomputable def box353 : List (Fin 29) := [3,8,12,15,19,21,23]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(406,box340),(261,box14),(145,box15),(58,box341),(87,box342),(145,box343),(29,box344),(29,box345),(58,box346),(87,box347),(58,box348),(29,box349),(116,box350),(87,box351),(29,box352),(58,box353)] [] 406
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box354 : List (Fin 29) := [1,4,12,14,18,22,24]
private noncomputable def pos62 := box354 :: pos60
private noncomputable def neg62 := box354 :: neg33
private noncomputable def mask62 := fullMask 1 box354 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box354 ||| a) eq60
private noncomputable def box355 : List (Fin 29) := [3,8,11,13,16,21,26]
private noncomputable def box356 : List (Fin 29) := [2,7,9,11,20,23,28]
private noncomputable def box357 : List (Fin 29) := [3,5,11,15,17,20,28]
private noncomputable def box358 : List (Fin 29) := [3,5,8,13,19,23,28]
private noncomputable def box359 : List (Fin 29) := [3,6,7,16,19,23,27]
private noncomputable def box360 : List (Fin 29) := [3,5,9,15,19,23,26]
private noncomputable def box361 : List (Fin 29) := [3,5,8,15,19,23,27]
private noncomputable def box362 : List (Fin 29) := [2,6,8,11,20,25,28]
private noncomputable def box363 : List (Fin 29) := [2,6,9,16,20,21,27]
private noncomputable def box364 : List (Fin 29) := [5,6,9,11,17,23,27]
private noncomputable def box365 : List (Fin 29) := [5,7,9,13,17,20,26]
private noncomputable def box366 : List (Fin 29) := [2,3,11,16,17,26,28]
private noncomputable def box367 : List (Fin 29) := [2,6,11,13,17,21,28]
private noncomputable def box368 : List (Fin 29) := [2,5,9,17,20,23,26]
private noncomputable def box369 : List (Fin 29) := [3,8,9,11,17,23,28]
private noncomputable def box370 : List (Fin 29) := [2,5,8,14,17,26,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(145,box355),(609,box203),(203,box356),(812,box14),(1421,box354),(29,box357),(58,box358),(29,box359),(145,box360),(522,box361),(290,box362),(232,box363),(29,box364),(377,box365),(203,box366),(232,box367),(145,box368),(290,box369),(116,box370)] [] 1421
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box371 : List (Fin 29) := [1,5,11,16,20,22,23]
private noncomputable def pos64 := box371 :: pos62
private noncomputable def neg64 := box371 :: neg33
private noncomputable def mask64 := fullMask 1 box371 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box371 ||| a) eq62
private noncomputable def box372 : List (Fin 29) := [4,7,9,11,18,22,26]
private noncomputable def box373 : List (Fin 29) := [2,6,9,13,17,24,27]
private noncomputable def box374 : List (Fin 29) := [4,8,11,13,15,21,24]
private noncomputable def box375 : List (Fin 29) := [3,7,8,13,19,22,27]
private noncomputable def box376 : List (Fin 29) := [3,6,9,13,18,23,26]
private noncomputable def box377 : List (Fin 29) := [4,6,9,13,18,21,26]
private noncomputable def box378 : List (Fin 29) := [2,6,8,13,18,25,27]
private noncomputable def box379 : List (Fin 29) := [2,5,9,12,18,24,28]
private noncomputable def box380 : List (Fin 29) := [2,3,8,15,20,26,28]
private noncomputable def box381 : List (Fin 29) := [2,3,9,15,19,25,28]
private noncomputable def box382 : List (Fin 29) := [5,8,11,12,15,18,26]
private noncomputable def box383 : List (Fin 29) := [3,8,10,13,17,19,27]
private noncomputable def box384 : List (Fin 29) := [4,7,10,12,15,19,28]
private noncomputable def box385 : List (Fin 29) := [2,6,8,14,17,23,28]
private noncomputable def box386 : List (Fin 29) := [2,7,9,12,17,24,27]
private noncomputable def box387 : List (Fin 29) := [3,8,10,12,18,21,26]
private noncomputable def box388 : List (Fin 29) := [4,7,9,13,17,21,25]
private noncomputable def box389 : List (Fin 29) := [2,5,8,14,19,24,27]
private noncomputable def box390 : List (Fin 29) := [3,6,8,15,18,22,27]
private noncomputable def box391 : List (Fin 29) := [3,6,9,15,17,21,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(580,box372),(2755,box203),(4147,box14),(1015,box373),(348,box15),(4582,box13),(6844,box371),(1276,box374),(696,box375),(667,box376),(667,box377),(319,box378),(1392,box379),(2494,box380),(1218,box381),(290,box382),(1044,box383),(1334,box384),(1827,box385),(609,box386),(58,box387),(899,box388),(1073,box169),(464,box389),(870,box390),(1218,box391)] [] 9338
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box392 : List (Fin 29) := [2,9,12,14,16,20,25]
private noncomputable def box393 : List (Fin 29) := [2,4,8,16,20,22,28]
private noncomputable def box394 : List (Fin 29) := [2,4,8,15,20,24,27]
private noncomputable def box395 : List (Fin 29) := [1,3,13,16,19,24,27]
private noncomputable def box396 : List (Fin 29) := [2,3,11,15,17,24,28]
private noncomputable def box397 : List (Fin 29) := [2,3,12,15,19,23,27]
private noncomputable def box398 : List (Fin 29) := [6,7,10,13,16,19,23]
private noncomputable def box399 : List (Fin 29) := [1,6,9,15,18,23,27]
private noncomputable def box400 : List (Fin 29) := [1,5,9,13,21,23,28]
private noncomputable def box401 : List (Fin 29) := [1,6,9,12,17,25,28]
private noncomputable def box402 : List (Fin 29) := [4,8,10,12,15,20,25]
private noncomputable def box403 : List (Fin 29) := [4,7,11,15,17,20,22]
private noncomputable def box404 : List (Fin 29) := [4,8,11,12,17,19,24]
private noncomputable def box405 : List (Fin 29) := [4,8,11,13,17,20,22]
private noncomputable def box406 : List (Fin 29) := [3,6,8,12,19,24,26]
private noncomputable def box407 : List (Fin 29) := [2,8,9,14,16,23,26]
private noncomputable def box408 : List (Fin 29) := [3,6,9,13,17,23,26]
private noncomputable def box409 : List (Fin 29) := [3,8,9,14,17,20,26]
private noncomputable def box410 : List (Fin 29) := [2,6,8,15,18,21,28]
private noncomputable def box411 : List (Fin 29) := [2,5,7,15,20,22,28]
private noncomputable def box412 : List (Fin 29) := [2,7,10,13,15,21,28]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(783,box392),(2262,box393),(3045,box394),(174,box395),(2784,box396),(1131,box397),(1392,box398),(8932,box14),(8526,box15),(928,box399),(3306,box400),(1914,box401),(2175,box402),(203,box403),(3828,box13),(870,box404),(1421,box405),(3103,box406),(261,box407),(6206,box408),(406,box409),(261,box410),(1972,box411),(1305,box412)] [] 13804
private theorem checked66 : leaf66.checkCount tally 6 376740 mask64 pos64 neg33 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq64 checked66
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg33 := SignCertificate.splitExcludes box371 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg33 := SignCertificate.splitExcludes box354 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg33 := SignCertificate.splitExcludes box340 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg33 := SignCertificate.splitExcludes box331 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg33 := SignCertificate.splitExcludes box326 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg33 := SignCertificate.splitExcludes box310 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg33 := SignCertificate.splitExcludes box293 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg33 := SignCertificate.splitExcludes box280 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg33 := SignCertificate.splitExcludes box274 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg33 := SignCertificate.splitExcludes box262 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg33 := SignCertificate.splitExcludes box247 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg33 := SignCertificate.splitExcludes box234 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg33 := SignCertificate.splitExcludes box224 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg33 := SignCertificate.splitExcludes box218 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg33 := SignCertificate.splitExcludes box212 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos7 neg33 := SignCertificate.splitExcludes box204 (by decide) ok36 ok35
private noncomputable def box413 : List (Fin 29) := [1,3,6,9,19,23,28]
private noncomputable def pos67 := box413 :: pos33
private noncomputable def neg67 := box413 :: neg0
private noncomputable def mask67 := fullMask 1 box413 ||| mask33
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box413 ||| a) eq33
private noncomputable def box414 : List (Fin 29) := [3,8,13,15,16,21,27]
private noncomputable def box415 : List (Fin 29) := [2,7,11,15,18,22,27]
private noncomputable def box416 : List (Fin 29) := [2,7,14,15,17,22,27]
private noncomputable def box417 : List (Fin 29) := [7,10,12,13,15,20,27]
private noncomputable def box418 : List (Fin 29) := [6,9,13,15,17,20,24]
private noncomputable def box419 : List (Fin 29) := [2,11,13,15,17,22,26]
private noncomputable def box420 : List (Fin 29) := [4,8,10,13,17,21,27]
private noncomputable def box421 : List (Fin 29) := [4,7,11,13,17,21,27]
private noncomputable def box422 : List (Fin 29) := [4,8,12,13,17,24,25]
private noncomputable def box423 : List (Fin 29) := [4,8,12,15,17,21,25]
private noncomputable def box424 : List (Fin 29) := [6,8,11,13,15,24,26]
private noncomputable def box425 : List (Fin 29) := [5,7,11,13,17,22,26]
private noncomputable def box426 : List (Fin 29) := [2,8,10,15,17,24,27]
private noncomputable def box427 : List (Fin 29) := [5,8,11,13,16,22,26]
private noncomputable def box428 : List (Fin 29) := [5,8,12,15,16,20,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(2030,box413),(986,box13),(203,box414),(58,box415),(116,box416),(1160,box15),(1276,box14),(29,box417),(290,box418),(261,box419),(232,box420),(29,box421),(464,box422),(290,box423),(87,box424),(145,box425),(203,box426),(290,box427),(261,box428)] [] 2030
private theorem checked68 : leaf68.checkCount tally 6 376740 mask33 pos33 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos33 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq33 checked68
private noncomputable def box429 : List (Fin 29) := [2,5,6,8,17,22,28]
private noncomputable def pos69 := box429 :: pos67
private noncomputable def neg69 := box429 :: neg0
private noncomputable def mask69 := fullMask 1 box429 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box429 ||| a) eq67
private noncomputable def box430 : List (Fin 29) := [3,8,13,15,18,20,26]
private noncomputable def box431 : List (Fin 29) := [9,10,11,14,19,21,23]
private noncomputable def box432 : List (Fin 29) := [1,8,11,16,19,23,27]
private noncomputable def box433 : List (Fin 29) := [3,9,12,13,16,22,27]
private noncomputable def box434 : List (Fin 29) := [3,11,12,15,16,20,27]
private noncomputable def box435 : List (Fin 29) := [3,10,11,13,19,21,26]
private noncomputable def box436 : List (Fin 29) := [3,8,11,13,20,23,25]
private noncomputable def box437 : List (Fin 29) := [4,8,11,13,17,20,27]
private noncomputable def box438 : List (Fin 29) := [3,9,11,15,19,23,24]
private noncomputable def box439 : List (Fin 29) := [3,9,12,14,15,23,27]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(1421,box429),(1276,box13),(145,box430),(58,box431),(29,box432),(406,box15),(1131,box14),(145,box433),(116,box434),(232,box435),(290,box436),(145,box437),(145,box438),(348,box439)] [] 1421
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box440 : List (Fin 29) := [1,4,11,14,15,20,24]
private noncomputable def pos71 := box440 :: pos69
private noncomputable def neg71 := box440 :: neg0
private noncomputable def mask71 : Nat := unionDigits% 29 1 1 seedMask [3,7,8,10,17,20,23] [2,3,8,11,15,20,28] [3,6,9,12,15,20,23] [0,2,6,14,22,25,27] [0,6,10,13,14,25,27] [1,3,6,9,19,23,28] [2,5,6,8,17,22,28] [1,4,11,14,15,20,24]
private theorem cached71 : fullMask 1 box440 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box440 ||| a) eq69).trans cached71
private noncomputable def box441 : List (Fin 29) := [2,5,9,17,21,22,28]
private noncomputable def box442 : List (Fin 29) := [2,6,8,12,23,25,28]
private noncomputable def box443 : List (Fin 29) := [3,5,8,13,22,26,27]
private noncomputable def box444 : List (Fin 29) := [3,6,10,12,21,23,27]
private noncomputable def box445 : List (Fin 29) := [2,8,10,13,17,23,28]
private noncomputable def box446 : List (Fin 29) := [3,7,9,13,19,23,27]
private noncomputable def box447 : List (Fin 29) := [3,6,9,12,19,26,27]
private noncomputable def box448 : List (Fin 29) := [3,6,9,17,18,22,27]
private noncomputable def box449 : List (Fin 29) := [5,6,9,13,19,23,26]
private noncomputable def box450 : List (Fin 29) := [3,6,8,12,18,26,28]
private noncomputable def box451 : List (Fin 29) := [2,5,8,13,21,26,28]
private noncomputable def box452 : List (Fin 29) := [2,5,9,13,19,26,28]
private noncomputable def box453 : List (Fin 29) := [3,6,8,13,17,26,28]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(87,box15),(58,box441),(493,box440),(116,box442),(29,box443),(29,box444),(58,box445),(319,box14),(145,box446),(29,box447),(87,box448),(58,box449),(58,box450),(58,box451),(29,box452),(29,box453)] [] 406
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box454 : List (Fin 29) := [3,6,8,10,17,20,25]
private noncomputable def pos73 := box454 :: pos71
private noncomputable def neg73 := box454 :: neg0
private noncomputable def mask73 := fullMask 1 box454 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box454 ||| a) eq71
private noncomputable def box455 : List (Fin 29) := [2,9,11,13,16,23,28]
private noncomputable def box456 : List (Fin 29) := [4,7,9,13,16,22,28]
private noncomputable def box457 : List (Fin 29) := [2,7,9,13,20,24,27]
private noncomputable def box458 : List (Fin 29) := [2,6,8,15,20,23,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box454),(87,box14),(87,box455),(203,box15),(29,box456),(58,box41),(29,box457),(29,box458)] [(29,box203),(29,box0)] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box459 : List (Fin 29) := [1,3,4,12,15,26,28]
private noncomputable def pos75 := box459 :: pos73
private noncomputable def neg75 := box459 :: neg0
private noncomputable def mask75 := fullMask 1 box459 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box459 ||| a) eq73
private noncomputable def box460 : List (Fin 29) := [6,8,9,14,20,23,24]
private noncomputable def box461 : List (Fin 29) := [5,8,13,16,19,20,23]
private noncomputable def box462 : List (Fin 29) := [2,6,11,13,20,23,27]
private noncomputable def box463 : List (Fin 29) := [6,8,12,13,17,22,24]
private noncomputable def box464 : List (Fin 29) := [6,8,9,14,17,20,27]
private noncomputable def box465 : List (Fin 29) := [2,9,11,17,20,23,24]
private noncomputable def box466 : List (Fin 29) := [5,8,9,17,19,22,24]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box459),(116,box15),(203,box14),(58,box460),(29,box461),(58,box462),(58,box463),(29,box464),(29,box465),(58,box466)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box467 : List (Fin 29) := [3,5,8,11,15,17,28]
private noncomputable def pos77 := box467 :: pos75
private noncomputable def neg77 := box467 :: neg0
private noncomputable def mask77 := fullMask 1 box467 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box467 ||| a) eq75
private noncomputable def box468 : List (Fin 29) := [2,6,11,13,19,23,27]
private noncomputable def box469 : List (Fin 29) := [3,7,9,13,18,23,27]
private noncomputable def box470 : List (Fin 29) := [2,6,9,17,20,22,27]
private noncomputable def box471 : List (Fin 29) := [5,9,12,13,20,22,23]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(174,box467),(203,box14),(203,box13),(29,box270),(29,box277),(58,box468),(29,box469),(87,box470),(29,box471)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box472 : List (Fin 29) := [2,4,8,9,19,23,25]
private noncomputable def pos79 := box472 :: pos77
private noncomputable def neg79 := box472 :: neg0
private noncomputable def mask79 := fullMask 1 box472 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box472 ||| a) eq77
private noncomputable def box473 : List (Fin 29) := [3,7,10,13,17,21,28]
private noncomputable def box474 : List (Fin 29) := [6,10,11,15,16,20,24]
private noncomputable def box475 : List (Fin 29) := [3,6,12,13,16,22,28]
private noncomputable def box476 : List (Fin 29) := [1,7,12,15,17,23,28]
private noncomputable def box477 : List (Fin 29) := [3,6,9,14,17,24,27]
private noncomputable def box478 : List (Fin 29) := [2,7,12,15,17,21,27]
private noncomputable def box479 : List (Fin 29) := [3,6,11,16,17,20,28]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(145,box15),(145,box13),(174,box472),(87,box14),(87,box473),(29,box474),(58,box475),(29,box476),(29,box477),(29,box478),(29,box479)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box480 : List (Fin 29) := [5,7,9,11,13,17,22]
private noncomputable def pos81 := box480 :: pos79
private noncomputable def neg81 := box480 :: neg0
private noncomputable def mask81 := fullMask 1 box480 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box480 ||| a) eq79
private noncomputable def box481 : List (Fin 29) := [2,6,8,16,21,23,27]
private noncomputable def box482 : List (Fin 29) := [1,3,12,15,20,27,28]
private noncomputable def box483 : List (Fin 29) := [2,3,10,15,21,25,28]
private noncomputable def box484 : List (Fin 29) := [1,3,10,17,21,26,28]
private noncomputable def box485 : List (Fin 29) := [2,6,10,13,18,25,27]
private noncomputable def box486 : List (Fin 29) := [3,4,10,17,19,23,27]
private noncomputable def box487 : List (Fin 29) := [2,3,15,18,21,23,27]
private noncomputable def box488 : List (Fin 29) := [2,3,14,17,20,24,27]
private noncomputable def box489 : List (Fin 29) := [3,6,8,15,18,22,28]
private noncomputable def box490 : List (Fin 29) := [3,6,8,16,20,22,27]
private noncomputable def box491 : List (Fin 29) := [2,6,8,15,19,23,28]
private noncomputable def box492 : List (Fin 29) := [1,6,9,16,20,25,27]
private noncomputable def box493 : List (Fin 29) := [2,6,9,16,20,22,27]
private noncomputable def box494 : List (Fin 29) := [1,3,13,18,20,24,28]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(145,box481),(1131,box480),(348,box15),(1305,box13),(87,box482),(435,box483),(116,box484),(58,box485),(116,box486),(29,box487),(58,box488),(696,box14),(87,box489),(290,box490),(493,box491),(87,box492),(203,box493),(203,box494)] [] 1421
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box495 : List (Fin 29) := [2,5,8,15,18,20,22]
private noncomputable def pos83 := box495 :: pos81
private noncomputable def neg83 := box495 :: neg0
private noncomputable def mask83 := fullMask 1 box495 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box495 ||| a) eq81
private noncomputable def box496 : List (Fin 29) := [1,8,11,14,17,26,27]
private noncomputable def box497 : List (Fin 29) := [3,8,10,11,17,23,28]
private noncomputable def box498 : List (Fin 29) := [3,8,9,11,16,26,28]
private noncomputable def box499 : List (Fin 29) := [3,6,11,12,17,24,27]
private noncomputable def box500 : List (Fin 29) := [3,6,10,13,17,23,27]
private noncomputable def box501 : List (Fin 29) := [3,7,10,13,17,22,27]
private noncomputable def box502 : List (Fin 29) := [3,7,11,13,17,23,26]
private noncomputable def box503 : List (Fin 29) := [1,6,11,13,22,24,27]
private noncomputable def box504 : List (Fin 29) := [4,7,10,11,16,26,27]
private noncomputable def box505 : List (Fin 29) := [4,7,11,14,16,23,25]
private noncomputable def box506 : List (Fin 29) := [1,4,11,14,21,24,28]
private noncomputable def box507 : List (Fin 29) := [1,6,9,12,20,27,28]
private noncomputable def box508 : List (Fin 29) := [1,7,11,15,17,23,28]
private noncomputable def box509 : List (Fin 29) := [1,8,11,13,17,24,28]
private noncomputable def box510 : List (Fin 29) := [1,6,9,13,21,24,28]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(812,box495),(667,box13),(58,box496),(29,box497),(261,box498),(58,box499),(348,box500),(87,box501),(29,box502),(87,box503),(29,box504),(58,box505),(464,box14),(29,box506),(58,box507),(145,box508),(29,box92),(29,box509),(232,box510)] [(145,box0)] 812
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box511 : List (Fin 29) := [2,4,10,13,16,21,24]
private noncomputable def pos85 := box511 :: pos83
private noncomputable def neg85 := box511 :: neg0
private noncomputable def mask85 := fullMask 1 box511 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box511 ||| a) eq83
private noncomputable def box512 : List (Fin 29) := [5,6,8,15,22,23,25]
private noncomputable def box513 : List (Fin 29) := [1,6,8,15,19,25,28]
private noncomputable def box514 : List (Fin 29) := [6,9,11,12,16,20,26]
private noncomputable def box515 : List (Fin 29) := [3,8,9,12,21,23,26]
private noncomputable def box516 : List (Fin 29) := [3,7,9,12,19,23,27]
private noncomputable def box517 : List (Fin 29) := [3,7,8,15,20,23,26]
private noncomputable def box518 : List (Fin 29) := [5,8,9,14,19,20,26]
private noncomputable def box519 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box520 : List (Fin 29) := [1,8,12,14,16,23,28]
private noncomputable def box521 : List (Fin 29) := [1,6,9,17,20,22,28]
private noncomputable def box522 : List (Fin 29) := [3,7,12,16,17,20,26]
private noncomputable def box523 : List (Fin 29) := [1,7,9,12,20,25,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(29,box512),(464,box513),(725,box15),(87,box14),(812,box511),(29,box514),(116,box515),(87,box516),(116,box517),(58,box518),(203,box519),(29,box520),(87,box521),(290,box522),(232,box523)] [] 812
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box524 : List (Fin 29) := [3,4,8,9,14,24,28]
private noncomputable def pos87 := box524 :: pos85
private noncomputable def neg87 := box524 :: neg0
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 mask71 [3,6,8,10,17,20,25] [1,3,4,12,15,26,28] [3,5,8,11,15,17,28] [2,4,8,9,19,23,25] [5,7,9,11,13,17,22] [2,5,8,15,18,20,22] [2,4,10,13,16,21,24] [3,4,8,9,14,24,28]
private theorem cached87 : fullMask 1 box524 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box524 ||| a) eq85).trans cached87
private noncomputable def box525 : List (Fin 29) := [3,6,12,13,17,23,26]
private noncomputable def box526 : List (Fin 29) := [5,9,12,13,17,20,24]
private noncomputable def box527 : List (Fin 29) := [2,8,12,15,17,20,27]
private noncomputable def box528 : List (Fin 29) := [2,5,13,17,20,21,26]
private noncomputable def box529 : List (Fin 29) := [2,6,12,15,18,22,26]
private noncomputable def box530 : List (Fin 29) := [2,6,11,13,17,22,28]
private noncomputable def box531 : List (Fin 29) := [1,6,12,15,20,23,26]
private noncomputable def box532 : List (Fin 29) := [1,6,12,16,19,23,26]
private noncomputable def box533 : List (Fin 29) := [2,6,9,16,20,23,26]
private noncomputable def box534 : List (Fin 29) := [4,8,13,15,19,20,23]
private noncomputable def box535 : List (Fin 29) := [2,5,11,13,20,23,27]
private noncomputable def box536 : List (Fin 29) := [2,6,10,13,19,23,27]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(319,box524),(58,box13),(232,box15),(406,box14),(87,box525),(29,box526),(58,box527),(58,box528),(29,box529),(87,box530),(87,box531),(29,box532),(58,box533),(29,box534),(87,box535),(29,box536)] [] 406
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box537 : List (Fin 29) := [1,4,9,12,19,24,26]
private noncomputable def pos89 := box537 :: pos87
private noncomputable def neg89 := box537 :: neg0
private noncomputable def mask89 := fullMask 1 box537 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box537 ||| a) eq87
private noncomputable def box538 : List (Fin 29) := [2,5,8,14,20,23,28]
private noncomputable def box539 : List (Fin 29) := [3,5,8,14,19,22,28]
private noncomputable def box540 : List (Fin 29) := [3,6,8,13,20,23,27]
private noncomputable def box541 : List (Fin 29) := [3,6,11,13,17,23,26]
private noncomputable def box542 : List (Fin 29) := [2,8,10,13,16,22,28]
private noncomputable def box543 : List (Fin 29) := [3,8,11,13,15,22,27]
private noncomputable def box544 : List (Fin 29) := [2,6,13,15,16,22,27]
private noncomputable def box545 : List (Fin 29) := [2,6,12,15,17,20,28]
private noncomputable def box546 : List (Fin 29) := [3,6,11,15,17,20,27]
private noncomputable def box547 : List (Fin 29) := [3,7,11,14,17,22,25]
private noncomputable def box548 : List (Fin 29) := [2,6,10,15,17,21,28]
private noncomputable def box549 : List (Fin 29) := [3,6,10,14,15,23,28]
private noncomputable def box550 : List (Fin 29) := [5,8,13,14,17,20,23]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(348,box15),(957,box14),(551,box538),(145,box539),(174,box540),(261,box541),(1218,box537),(58,box542),(203,box543),(203,box544),(145,box545),(116,box546),(261,box547),(261,box548),(58,box549),(174,box550)] [(87,box0)] 1218
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box551 : List (Fin 29) := [3,8,11,13,16,17,23]
private noncomputable def pos91 := box551 :: pos89
private noncomputable def neg91 := box551 :: neg0
private noncomputable def mask91 := fullMask 1 box551 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box551 ||| a) eq89
private noncomputable def box552 : List (Fin 29) := [1,5,9,13,21,24,28]
private noncomputable def box553 : List (Fin 29) := [1,5,8,14,21,24,28]
private noncomputable def box554 : List (Fin 29) := [1,5,8,12,22,26,28]
private noncomputable def box555 : List (Fin 29) := [2,5,9,12,20,26,27]
private noncomputable def box556 : List (Fin 29) := [2,6,9,12,20,24,27]
private noncomputable def box557 : List (Fin 29) := [1,4,8,15,20,26,28]
private noncomputable def box558 : List (Fin 29) := [4,6,8,15,18,22,26]
private noncomputable def box559 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box560 : List (Fin 29) := [3,5,7,15,20,23,27]
private noncomputable def box561 : List (Fin 29) := [3,5,9,13,20,22,27]
private noncomputable def box562 : List (Fin 29) := [4,7,9,13,15,22,27]
private noncomputable def box563 : List (Fin 29) := [4,6,9,10,21,22,28]
private noncomputable def box564 : List (Fin 29) := [2,5,6,15,20,25,28]
private noncomputable def box565 : List (Fin 29) := [2,6,9,10,21,25,28]
private noncomputable def box566 : List (Fin 29) := [2,5,9,11,20,25,28]
private noncomputable def box567 : List (Fin 29) := [1,6,9,15,19,22,28]
private noncomputable def box568 : List (Fin 29) := [2,6,8,15,20,21,28]
private noncomputable def box569 : List (Fin 29) := [2,8,10,15,20,21,25]
private noncomputable def box570 : List (Fin 29) := [2,5,7,15,20,23,28]
private noncomputable def box571 : List (Fin 29) := [2,5,9,15,19,21,28]
private noncomputable def box572 : List (Fin 29) := [2,6,7,15,22,23,27]
private noncomputable def box573 : List (Fin 29) := [2,6,10,13,19,22,27]
private noncomputable def box574 : List (Fin 29) := [1,3,8,15,22,26,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(31552,box551),(1711,box552),(841,box553),(203,box554),(29058,box14),(2349,box555),(11281,box556),(3799,box557),(32248,box13),(4031,box558),(12760,box15),(232,box559),(5191,box560),(5887,box561),(2726,box562),(3277,box563),(5945,box564),(7453,box565),(1769,box566),(8091,box567),(348,box568),(1856,box569),(7656,box570),(1537,box571),(1450,box572),(4205,box573),(3451,box574)] [] 46081
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box575 : List (Fin 29) := [3,5,9,15,16,21,27]
private noncomputable def pos93 := box575 :: pos91
private noncomputable def neg93 := box575 :: neg0
private noncomputable def mask93 := fullMask 1 box575 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box575 ||| a) eq91
private noncomputable def box576 : List (Fin 29) := [2,6,8,13,17,23,28]
private noncomputable def box577 : List (Fin 29) := [2,6,11,13,17,20,28]
private noncomputable def box578 : List (Fin 29) := [1,9,11,15,20,23,24]
private noncomputable def box579 : List (Fin 29) := [3,7,11,14,17,23,24]
private noncomputable def box580 : List (Fin 29) := [3,8,9,11,16,24,27]
private noncomputable def box581 : List (Fin 29) := [1,4,10,15,20,22,28]
private noncomputable def box582 : List (Fin 29) := [2,6,8,11,20,23,28]
private noncomputable def box583 : List (Fin 29) := [1,3,12,15,20,22,28]
private noncomputable def box584 : List (Fin 29) := [3,6,9,15,20,23,24]
private noncomputable def box585 : List (Fin 29) := [3,6,9,11,17,25,27]
private noncomputable def box586 : List (Fin 29) := [1,7,10,13,17,22,28]
private noncomputable def box587 : List (Fin 29) := [1,5,9,13,19,24,28]
private noncomputable def box588 : List (Fin 29) := [3,7,9,13,17,22,26]
private noncomputable def box589 : List (Fin 29) := [2,4,12,15,20,24,25]
private noncomputable def box590 : List (Fin 29) := [4,8,10,13,17,20,25]
private noncomputable def box591 : List (Fin 29) := [5,8,11,13,15,20,25]
private noncomputable def box592 : List (Fin 29) := [2,6,9,12,19,23,27]
private noncomputable def box593 : List (Fin 29) := [2,5,10,15,17,22,27]
private noncomputable def box594 : List (Fin 29) := [1,5,8,15,20,25,27]
private noncomputable def box595 : List (Fin 29) := [2,7,11,13,18,23,25]
private noncomputable def box596 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box597 : List (Fin 29) := [2,6,11,15,19,21,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(7598,box13),(6380,box14),(2784,box576),(58,box577),(29,box578),(754,box579),(29,box580),(203,box581),(4611,box582),(1450,box583),(928,box584),(29,box585),(377,box586),(3828,box15),(1073,box587),(2958,box588),(145,box589),(2610,box590),(348,box591),(1363,box592),(986,box593),(174,box594),(4147,box575),(87,box595),(261,box596),(522,box597)] [] 10556
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box598 : List (Fin 29) := [1,6,8,14,18,25,26]
private noncomputable def box599 : List (Fin 29) := [1,6,8,10,21,24,27]
private noncomputable def box600 : List (Fin 29) := [2,6,7,12,19,25,26]
private noncomputable def box601 : List (Fin 29) := [5,7,10,11,16,21,23]
private noncomputable def box602 : List (Fin 29) := [5,7,9,15,16,20,22]
private noncomputable def box603 : List (Fin 29) := [5,7,9,13,16,20,23]
private noncomputable def box604 : List (Fin 29) := [2,4,13,15,17,22,24]
private noncomputable def box605 : List (Fin 29) := [4,6,11,13,15,17,27]
private noncomputable def box606 : List (Fin 29) := [2,4,12,14,16,23,26]
private noncomputable def box607 : List (Fin 29) := [2,3,4,17,23,26,27]
private noncomputable def box608 : List (Fin 29) := [2,3,4,14,21,26,28]
private noncomputable def box609 : List (Fin 29) := [1,3,4,15,21,27,28]
private noncomputable def box610 : List (Fin 29) := [0,5,12,14,21,24,25]
private noncomputable def box611 : List (Fin 29) := [0,5,12,15,20,22,26]
private noncomputable def box612 : List (Fin 29) := [0,5,12,17,18,21,27]
private noncomputable def box613 : List (Fin 29) := [0,5,13,16,19,22,25]
private noncomputable def box614 : List (Fin 29) := [1,9,11,15,17,19,25]
private noncomputable def box615 : List (Fin 29) := [2,9,10,11,14,20,28]
private noncomputable def box616 : List (Fin 29) := [2,8,9,10,19,20,28]
private noncomputable def box617 : List (Fin 29) := [2,3,11,16,18,19,28]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(3509,box598),(6786,box599),(580,box600),(3335,box601),(725,box602),(4785,box603),(2900,box604),(2929,box605),(4843,box606),(3074,box607),(290,box608),(2001,box609),(6351,box610),(3741,box611),(4089,box612),(1856,box613),(3741,box614),(1044,box615),(5742,box616),(4118,box617)] [] 16037
private theorem checked95 : leaf95.checkCount tally 6 376740 mask93 pos93 neg0 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box575 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box551 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box537 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box524 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box511 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box495 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box480 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box472 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box467 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box459 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box454 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box440 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box429 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box413 (by decide) ok69 ok68
private theorem ok33 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box203 (by decide) ok67 ok34
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box30 (by decide) ok33 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box25 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box20 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box618 : List (Fin 29) := [3,6,9,11,15,20,23]
private noncomputable def pos96 := box618 :: pos0
private noncomputable def neg96 := box618 :: seedNeg
private noncomputable def mask96 := fullMask 1 box618 ||| mask0
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box618 ||| a) eq0
private noncomputable def box619 : List (Fin 29) := [2,5,8,13,22,26,28]
private noncomputable def box620 : List (Fin 29) := [2,7,12,16,17,22,28]
private noncomputable def box621 : List (Fin 29) := [2,5,12,14,17,26,28]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box13),(232,box618),(203,box14),(145,box619),(29,box620),(29,box621)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask0 pos0 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos0 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq0 checked97
private noncomputable def box622 : List (Fin 29) := [2,3,6,9,17,22,28]
private noncomputable def pos98 := box622 :: pos96
private noncomputable def neg98 := box622 :: seedNeg
private noncomputable def mask98 := fullMask 1 box622 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box622 ||| a) eq96
private noncomputable def box623 : List (Fin 29) := [8,10,11,18,20,21,23]
private noncomputable def box624 : List (Fin 29) := [4,5,11,13,21,23,27]
private noncomputable def box625 : List (Fin 29) := [5,10,12,13,15,22,27]
private noncomputable def box626 : List (Fin 29) := [6,8,11,13,15,23,27]
private noncomputable def box627 : List (Fin 29) := [5,8,12,13,15,23,27]
private noncomputable def box628 : List (Fin 29) := [5,7,11,14,18,20,27]
private noncomputable def box629 : List (Fin 29) := [5,10,11,15,19,21,24]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(377,box13),(406,box622),(29,box623),(435,box14),(29,box624),(58,box625),(29,box626),(145,box627),(145,box628),(29,box629)] [] 406
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box630 : List (Fin 29) := [1,2,5,12,15,24,28]
private noncomputable def pos100 := box630 :: pos98
private noncomputable def neg100 := box630 :: seedNeg
private noncomputable def mask100 := fullMask 1 box630 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box630 ||| a) eq98
private noncomputable def box631 : List (Fin 29) := [5,6,9,14,20,23,26]
private noncomputable def box632 : List (Fin 29) := [4,9,12,17,21,22,23]
private noncomputable def box633 : List (Fin 29) := [4,6,8,14,20,23,27]
private noncomputable def box634 : List (Fin 29) := [4,8,12,13,18,20,27]
private noncomputable def box635 : List (Fin 29) := [3,7,9,13,20,23,27]
private noncomputable def box636 : List (Fin 29) := [4,8,11,14,17,20,27]
private noncomputable def box637 : List (Fin 29) := [4,8,11,13,17,23,26]
private noncomputable def box638 : List (Fin 29) := [3,9,10,14,19,22,26]
private noncomputable def box639 : List (Fin 29) := [3,6,12,14,19,23,26]
private noncomputable def box640 : List (Fin 29) := [3,6,11,17,19,22,26]
private noncomputable def box641 : List (Fin 29) := [4,6,9,17,18,22,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(203,box630),(29,box631),(203,box14),(29,box632),(29,box633),(29,box634),(58,box635),(58,box636),(29,box637),(58,box638),(29,box639),(58,box640),(29,box641)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box642 : List (Fin 29) := [1,3,8,14,19,22,23]
private noncomputable def pos102 := box642 :: pos100
private noncomputable def neg102 := box642 :: seedNeg
private noncomputable def mask102 := fullMask 1 box642 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box642 ||| a) eq100
private noncomputable def box643 : List (Fin 29) := [5,6,11,13,17,21,28]
private noncomputable def box644 : List (Fin 29) := [5,6,10,13,15,24,28]
private noncomputable def box645 : List (Fin 29) := [2,7,11,13,16,25,28]
private noncomputable def box646 : List (Fin 29) := [5,6,11,12,17,24,27]
private noncomputable def box647 : List (Fin 29) := [2,6,11,15,17,26,27]
private noncomputable def box648 : List (Fin 29) := [4,5,9,12,17,27,28]
private noncomputable def box649 : List (Fin 29) := [2,5,9,13,20,25,28]
private noncomputable def box650 : List (Fin 29) := [4,6,9,12,18,25,27]
private noncomputable def box651 : List (Fin 29) := [4,8,10,13,17,20,28]
private noncomputable def box652 : List (Fin 29) := [5,8,11,13,17,20,27]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(145,box13),(319,box14),(522,box642),(87,box643),(29,box644),(87,box645),(87,box646),(116,box647),(58,box648),(87,box649),(87,box650),(58,box651),(58,box652)] [(58,box9)] 406
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box653 : List (Fin 29) := [1,3,7,12,17,23,26]
private noncomputable def pos104 := box653 :: pos102
private noncomputable def neg104 := box653 :: seedNeg
private noncomputable def mask104 := fullMask 1 box653 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box653 ||| a) eq102
private noncomputable def box654 : List (Fin 29) := [5,6,11,15,19,22,25]
private noncomputable def box655 : List (Fin 29) := [4,6,11,15,20,22,25]
private noncomputable def box656 : List (Fin 29) := [5,9,11,13,15,20,28]
private noncomputable def box657 : List (Fin 29) := [6,9,10,14,15,20,28]
private noncomputable def box658 : List (Fin 29) := [2,9,10,15,19,22,27]
private noncomputable def box659 : List (Fin 29) := [2,5,11,16,20,22,28]
private noncomputable def box660 : List (Fin 29) := [2,6,9,16,21,22,28]
private noncomputable def box661 : List (Fin 29) := [5,9,11,14,19,21,24]
private noncomputable def box662 : List (Fin 29) := [4,6,10,14,19,20,28]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(87,box13),(290,box653),(29,box654),(58,box655),(116,box14),(58,box656),(29,box657),(29,box658),(29,box659),(58,box660),(29,box661),(29,box662)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box663 : List (Fin 29) := [0,2,7,18,22,25,26]
private noncomputable def pos106 := box663 :: pos104
private noncomputable def neg106 := box663 :: seedNeg
private noncomputable def mask106 := fullMask 1 box663 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box663 ||| a) eq104
private noncomputable def box664 : List (Fin 29) := [5,8,10,11,15,17,21]
private noncomputable def pos107 := box664 :: pos104
private noncomputable def neg107 := box664 :: neg106
private noncomputable def mask107 := fullMask 1 box664 ||| mask104
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box664 ||| a) eq104
private noncomputable def box665 : List (Fin 29) := [2,5,9,16,20,23,28]
private noncomputable def box666 : List (Fin 29) := [3,6,9,13,18,23,28]
private noncomputable def box667 : List (Fin 29) := [3,6,12,13,16,23,28]
private noncomputable def box668 : List (Fin 29) := [3,9,12,14,16,20,28]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(203,box663),(87,box665),(203,box13),(232,box664),(58,box666),(29,box667),(29,box668)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask104 pos104 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos104 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq104 checked108
private noncomputable def box669 : List (Fin 29) := [1,2,5,11,14,26,28]
private noncomputable def pos109 := box669 :: pos107
private noncomputable def neg109 := box669 :: neg106
private noncomputable def mask109 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,18,22,27] [3,6,9,11,15,20,23] [2,3,6,9,17,22,28] [1,2,5,12,15,24,28] [1,3,8,14,19,22,23] [1,3,7,12,17,23,26] [5,8,10,11,15,17,21] [1,2,5,11,14,26,28]
private theorem cached109 : fullMask 1 box669 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box669 ||| a) eq107).trans cached109
private noncomputable def box670 : List (Fin 29) := [4,8,12,17,20,22,23]
private noncomputable def box671 : List (Fin 29) := [4,8,13,17,19,22,23]
private noncomputable def box672 : List (Fin 29) := [6,8,13,15,19,21,23]
private noncomputable def box673 : List (Fin 29) := [4,6,8,13,20,23,27]
private noncomputable def box674 : List (Fin 29) := [4,6,9,13,20,22,27]
private noncomputable def box675 : List (Fin 29) := [3,6,9,13,18,24,27]
private noncomputable def box676 : List (Fin 29) := [3,8,12,15,17,20,27]
private noncomputable def box677 : List (Fin 29) := [3,7,13,15,20,23,24]
private noncomputable def box678 : List (Fin 29) := [3,9,12,15,18,23,24]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(203,box669),(58,box670),(29,box671),(29,box672),(203,box14),(29,box673),(29,box674),(87,box675),(29,box676),(29,box80),(29,box677),(58,box244),(29,box678)] [] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box679 : List (Fin 29) := [3,6,9,13,16,19,21]
private noncomputable def pos111 := box679 :: pos109
private noncomputable def neg111 := box679 :: neg106
private noncomputable def mask111 := fullMask 1 box679 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box679 ||| a) eq109
private noncomputable def box680 : List (Fin 29) := [1,8,10,14,17,27,28]
private noncomputable def box681 : List (Fin 29) := [1,5,11,15,20,24,28]
private noncomputable def box682 : List (Fin 29) := [5,8,11,14,15,23,26]
private noncomputable def box683 : List (Fin 29) := [1,9,10,12,22,24,28]
private noncomputable def box684 : List (Fin 29) := [5,9,11,12,14,23,28]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(203,box663),(290,box679),(58,box680),(58,box283),(29,box681),(87,box13),(58,box682),(29,box683),(29,box684)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box685 : List (Fin 29) := [3,6,8,11,14,17,27]
private noncomputable def pos113 := box685 :: pos111
private noncomputable def neg113 := box685 :: neg106
private noncomputable def mask113 := fullMask 1 box685 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box685 ||| a) eq111
private noncomputable def box686 : List (Fin 29) := [1,6,10,15,20,23,28]
private noncomputable def box687 : List (Fin 29) := [5,9,12,15,19,21,23]
private noncomputable def box688 : List (Fin 29) := [4,5,10,13,19,23,27]
private noncomputable def box689 : List (Fin 29) := [3,9,10,16,21,23,24]
private noncomputable def box690 : List (Fin 29) := [2,5,11,13,19,23,28]
private noncomputable def box691 : List (Fin 29) := [1,8,9,13,21,24,28]
private noncomputable def box692 : List (Fin 29) := [2,5,8,13,22,24,28]
private noncomputable def box693 : List (Fin 29) := [2,4,9,17,21,23,28]
private noncomputable def box694 : List (Fin 29) := [2,5,9,17,20,22,28]
private noncomputable def box695 : List (Fin 29) := [1,5,9,15,22,24,28]
private noncomputable def box696 : List (Fin 29) := [1,4,9,19,22,24,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(29,box686),(232,box663),(377,box687),(29,box688),(841,box13),(1189,box685),(29,box689),(1131,box14),(522,box690),(29,box691),(145,box692),(232,box693),(87,box694),(58,box695),(116,box696)] [] 1218
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box697 : List (Fin 29) := [3,5,9,13,17,20,23]
private noncomputable def pos115 := box697 :: pos113
private noncomputable def neg115 := box697 :: neg106
private noncomputable def mask115 := fullMask 1 box697 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box697 ||| a) eq113
private noncomputable def box698 : List (Fin 29) := [2,6,11,14,15,27,28]
private noncomputable def box699 : List (Fin 29) := [4,8,10,12,15,25,27]
private noncomputable def box700 : List (Fin 29) := [2,7,11,15,16,22,28]
private noncomputable def box701 : List (Fin 29) := [3,8,11,12,16,22,28]
private noncomputable def box702 : List (Fin 29) := [4,5,8,11,21,24,28]
private noncomputable def box703 : List (Fin 29) := [1,6,8,15,22,24,28]
private noncomputable def box704 : List (Fin 29) := [7,8,10,12,15,21,28]
private noncomputable def box705 : List (Fin 29) := [2,6,11,15,19,22,27]
private noncomputable def box706 : List (Fin 29) := [2,5,8,11,22,27,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(116,box698),(87,box663),(406,box697),(58,box699),(290,box13),(29,box700),(29,box701),(348,box14),(29,box702),(87,box703),(29,box704),(87,box705),(87,box706)] [] 406
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box707 : List (Fin 29) := [1,2,6,9,21,23,28]
private noncomputable def pos117 := box707 :: pos115
private noncomputable def neg117 := box707 :: neg106
private noncomputable def mask117 := fullMask 1 box707 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box707 ||| a) eq115
private noncomputable def box708 : List (Fin 29) := [3,6,10,15,16,24,27]
private noncomputable def box709 : List (Fin 29) := [4,10,13,16,17,19,25]
private noncomputable def box710 : List (Fin 29) := [3,10,12,15,17,19,27]
private noncomputable def box711 : List (Fin 29) := [4,8,11,13,15,22,27]
private noncomputable def box712 : List (Fin 29) := [5,7,11,15,17,19,27]
private noncomputable def box713 : List (Fin 29) := [5,7,11,14,16,20,27]
private noncomputable def box714 : List (Fin 29) := [5,8,12,15,18,19,25]
private noncomputable def box715 : List (Fin 29) := [3,5,8,14,20,24,27]
private noncomputable def box716 : List (Fin 29) := [5,8,12,14,17,20,25]
private noncomputable def box717 : List (Fin 29) := [3,5,11,13,16,24,28]
private noncomputable def box718 : List (Fin 29) := [3,5,11,16,18,22,27]
private noncomputable def box719 : List (Fin 29) := [3,5,11,15,18,24,26]
private noncomputable def box720 : List (Fin 29) := [4,10,12,15,18,20,24]
private noncomputable def box721 : List (Fin 29) := [4,9,12,15,19,20,24]
private noncomputable def box722 : List (Fin 29) := [5,8,13,16,17,20,24]
private noncomputable def box723 : List (Fin 29) := [3,8,12,13,20,22,25]
private noncomputable def box724 : List (Fin 29) := [3,7,13,15,17,20,27]
private noncomputable def box725 : List (Fin 29) := [3,8,10,13,19,22,26]
private noncomputable def box726 : List (Fin 29) := [3,7,12,16,19,20,26]
private noncomputable def box727 : List (Fin 29) := [3,8,13,15,18,22,24]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(232,box708),(12354,box707),(1421,box709),(1624,box710),(6148,box13),(6902,box14),(2320,box711),(580,box712),(2610,box713),(203,box714),(116,box715),(3712,box716),(232,box717),(464,box718),(4060,box719),(203,box720),(232,box721),(2262,box437),(609,box722),(348,box723),(2378,box724),(2262,box725),(116,box726),(754,box727)] [] 12586
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box728 : List (Fin 29) := [3,5,6,11,13,23,28]
private noncomputable def pos119 := box728 :: pos117
private noncomputable def neg119 := box728 :: neg106
private noncomputable def mask119 := fullMask 1 box728 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box728 ||| a) eq117
private noncomputable def box729 : List (Fin 29) := [4,9,11,16,17,21,24]
private noncomputable def box730 : List (Fin 29) := [1,9,14,17,20,21,26]
private noncomputable def box731 : List (Fin 29) := [2,8,14,16,17,20,27]
private noncomputable def box732 : List (Fin 29) := [2,8,9,15,19,22,27]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(29,box729),(174,box13),(203,box728),(29,box730),(203,box14),(58,box731),(145,box732)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box733 : List (Fin 29) := [1,4,6,8,14,26,28]
private noncomputable def pos121 := box733 :: pos119
private noncomputable def neg121 := box733 :: neg106
private noncomputable def mask121 := fullMask 1 box733 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box733 ||| a) eq119
private noncomputable def box734 : List (Fin 29) := [2,5,11,15,20,23,26]
private noncomputable def box735 : List (Fin 29) := [3,9,12,16,19,22,23]
private noncomputable def box736 : List (Fin 29) := [4,5,9,13,19,23,27]
private noncomputable def box737 : List (Fin 29) := [3,11,12,15,19,20,24]
private noncomputable def box738 : List (Fin 29) := [2,11,13,15,19,21,24]
private noncomputable def box739 : List (Fin 29) := [2,8,11,13,17,23,27]
private noncomputable def box740 : List (Fin 29) := [3,5,12,13,17,24,27]
private noncomputable def box741 : List (Fin 29) := [2,5,10,16,20,22,27]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(58,box734),(203,box733),(203,box14),(87,box735),(58,box124),(29,box736),(58,box737),(29,box738),(29,box739),(58,box740),(29,box741)] [] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box742 : List (Fin 29) := [6,9,11,12,13,15,20]
private noncomputable def pos123 := box742 :: pos121
private noncomputable def neg123 := box742 :: neg106
private noncomputable def mask123 := fullMask 1 box742 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box742 ||| a) eq121
private noncomputable def box743 : List (Fin 29) := [1,5,13,14,19,23,28]
private noncomputable def box744 : List (Fin 29) := [1,5,10,16,17,26,28]
private noncomputable def box745 : List (Fin 29) := [1,4,9,16,21,24,28]
private noncomputable def box746 : List (Fin 29) := [3,5,8,16,18,24,27]
private noncomputable def box747 : List (Fin 29) := [3,4,8,14,19,24,28]
private noncomputable def box748 : List (Fin 29) := [2,3,10,17,21,23,28]
private noncomputable def box749 : List (Fin 29) := [1,5,10,17,22,23,27]
private noncomputable def box750 : List (Fin 29) := [3,5,8,14,22,23,27]
private noncomputable def box751 : List (Fin 29) := [2,5,8,16,22,23,27]
private noncomputable def box752 : List (Fin 29) := [3,7,8,13,17,23,28]
private noncomputable def box753 : List (Fin 29) := [3,6,8,14,17,23,28]
private noncomputable def box754 : List (Fin 29) := [1,4,12,17,20,24,27]
private noncomputable def box755 : List (Fin 29) := [1,8,13,15,17,23,27]
private noncomputable def box756 : List (Fin 29) := [1,5,8,17,21,26,27]
private noncomputable def box757 : List (Fin 29) := [4,5,11,16,17,21,27]
private noncomputable def box758 : List (Fin 29) := [3,5,15,17,19,21,25]
private noncomputable def box759 : List (Fin 29) := [3,7,10,14,17,21,27]
private noncomputable def box760 : List (Fin 29) := [1,4,10,17,21,23,28]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(232,box743),(261,box744),(2871,box663),(3944,box742),(116,box745),(1827,box746),(899,box747),(609,box748),(406,box749),(203,box750),(580,box751),(116,box752),(116,box753),(116,box754),(87,box755),(232,box756),(116,box757),(1102,box13),(203,box758),(87,box759),(1711,box760),(986,box14)] [] 4060
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box761 : List (Fin 29) := [2,5,9,11,13,22,28]
private noncomputable def pos125 := box761 :: pos123
private noncomputable def neg125 := box761 :: neg106
private noncomputable def mask125 : Nat := unionDigits% 29 1 1 mask109 [3,6,9,13,16,19,21] [3,6,8,11,14,17,27] [3,5,9,13,17,20,23] [1,2,6,9,21,23,28] [3,5,6,11,13,23,28] [1,4,6,8,14,26,28] [6,9,11,12,13,15,20] [2,5,9,11,13,22,28]
private theorem cached125 : fullMask 1 box761 ||| mask123 = mask125 := by decide +kernel
private theorem eq125 : fullUnion 1 pos125 = mask125 := (congrArg (fun a => fullMask 1 box761 ||| a) eq123).trans cached125
private noncomputable def box762 : List (Fin 29) := [1,4,9,16,19,25,28]
private noncomputable def box763 : List (Fin 29) := [1,8,13,16,18,20,28]
private noncomputable def box764 : List (Fin 29) := [5,8,11,15,16,20,25]
private noncomputable def box765 : List (Fin 29) := [3,6,13,15,17,20,27]
private noncomputable def box766 : List (Fin 29) := [3,8,10,15,19,23,24]
private noncomputable def box767 : List (Fin 29) := [1,8,9,16,20,23,27]
private noncomputable def box768 : List (Fin 29) := [1,6,8,16,21,23,28]
private noncomputable def box769 : List (Fin 29) := [3,6,8,17,19,23,26]
private noncomputable def box770 : List (Fin 29) := [3,6,8,14,19,23,27]
private noncomputable def box771 : List (Fin 29) := [4,10,12,16,17,21,23]
private noncomputable def box772 : List (Fin 29) := [4,8,14,15,16,21,24]
private noncomputable def box773 : List (Fin 29) := [4,8,12,16,17,20,24]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(7163,box761),(1044,box751),(7395,box14),(58,box762),(116,box763),(6438,box13),(58,box764),(2494,box765),(116,box766),(841,box767),(174,box768),(1073,box769),(3132,box770),(58,box771),(261,box772),(696,box773)] [] 7511
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box774 : List (Fin 29) := [2,4,12,15,17,18,22]
private noncomputable def pos127 := box774 :: pos125
private noncomputable def neg127 := box774 :: neg106
private noncomputable def mask127 := fullMask 1 box774 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box774 ||| a) eq125
private noncomputable def box775 : List (Fin 29) := [5,8,9,13,16,22,26]
private noncomputable def box776 : List (Fin 29) := [3,6,8,12,19,24,27]
private noncomputable def box777 : List (Fin 29) := [1,6,9,14,21,24,27]
private noncomputable def box778 : List (Fin 29) := [6,8,9,11,14,25,28]
private noncomputable def box779 : List (Fin 29) := [1,6,9,11,21,26,28]
private noncomputable def box780 : List (Fin 29) := [1,6,10,11,20,26,28]
private noncomputable def box781 : List (Fin 29) := [3,5,8,11,19,25,28]
private noncomputable def box782 : List (Fin 29) := [5,8,10,13,14,23,27]
private noncomputable def box783 : List (Fin 29) := [5,8,11,12,14,23,27]
private noncomputable def box784 : List (Fin 29) := [3,5,8,14,20,23,27]
private noncomputable def box785 : List (Fin 29) := [1,7,9,13,20,23,28]
private noncomputable def box786 : List (Fin 29) := [3,9,11,13,15,24,26]
private noncomputable def box787 : List (Fin 29) := [1,8,11,14,17,24,27]
private noncomputable def box788 : List (Fin 29) := [3,7,11,13,16,23,26]
private noncomputable def box789 : List (Fin 29) := [3,7,9,13,16,24,27]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(783,box774),(29,box663),(29,box775),(580,box14),(145,box776),(174,box777),(58,box778),(232,box779),(203,box780),(145,box781),(29,box782),(29,box783),(203,box13),(290,box784),(58,box785),(29,box786),(29,box787),(116,box552),(87,box788),(116,box789)] [] 812
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box790 : List (Fin 29) := [1,3,5,14,19,24,28]
private noncomputable def pos129 := box790 :: pos127
private noncomputable def neg129 := box790 :: neg106
private noncomputable def mask129 := fullMask 1 box790 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box790 ||| a) eq127
private noncomputable def box791 : List (Fin 29) := [4,6,9,12,17,23,27]
private noncomputable def box792 : List (Fin 29) := [2,7,11,12,20,23,26]
private noncomputable def box793 : List (Fin 29) := [2,6,11,13,19,23,26]
private noncomputable def box794 : List (Fin 29) := [2,8,13,14,17,20,27]
private noncomputable def box795 : List (Fin 29) := [4,8,11,13,15,22,26]
private noncomputable def box796 : List (Fin 29) := [2,8,12,13,17,21,27]
private noncomputable def box797 : List (Fin 29) := [2,7,9,15,18,22,27]
private noncomputable def box798 : List (Fin 29) := [6,9,12,15,18,20,22]
private noncomputable def box799 : List (Fin 29) := [2,9,11,15,16,22,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(116,box791),(203,box14),(203,box790),(29,box792),(58,box793),(29,box794),(87,box795),(29,box796),(29,box797),(29,box798),(29,box799)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box800 : List (Fin 29) := [1,4,8,11,20,23,28]
private noncomputable def pos131 := box800 :: pos129
private noncomputable def neg131 := box800 :: neg106
private noncomputable def mask131 := fullMask 1 box800 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box800 ||| a) eq129
private noncomputable def box801 : List (Fin 29) := [3,9,13,16,17,19,24]
private noncomputable def box802 : List (Fin 29) := [3,5,11,14,18,22,26]
private noncomputable def box803 : List (Fin 29) := [3,9,12,14,17,19,25]
private noncomputable def box804 : List (Fin 29) := [5,6,10,14,17,19,27]
private noncomputable def box805 : List (Fin 29) := [3,6,9,14,18,21,27]
private noncomputable def box806 : List (Fin 29) := [2,6,10,14,19,22,26]
private noncomputable def box807 : List (Fin 29) := [2,6,13,14,16,22,27]
private noncomputable def box808 : List (Fin 29) := [3,8,12,13,15,22,26]
private noncomputable def box809 : List (Fin 29) := [2,7,9,15,17,22,27]
private noncomputable def box810 : List (Fin 29) := [5,6,12,15,16,19,26]
private noncomputable def box811 : List (Fin 29) := [2,5,12,15,17,24,26]
private noncomputable def box812 : List (Fin 29) := [3,6,9,12,18,24,26]
private noncomputable def box813 : List (Fin 29) := [3,6,13,15,18,21,24]
private noncomputable def box814 : List (Fin 29) := [3,6,12,15,17,21,25]
private noncomputable def box815 : List (Fin 29) := [5,6,9,12,16,22,27]
private noncomputable def box816 : List (Fin 29) := [3,5,9,13,19,24,26]
private noncomputable def box817 : List (Fin 29) := [2,5,10,13,18,24,27]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(290,box801),(2842,box800),(116,box802),(174,box803),(1682,box14),(1160,box13),(174,box804),(203,box805),(377,box806),(638,box807),(348,box808),(1160,box809),(174,box810),(58,box811),(116,box812),(116,box813),(986,box814),(58,box815),(493,box816),(609,box817)] [] 2842
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box818 : List (Fin 29) := [1,6,11,13,19,23,25]
private noncomputable def pos133 := box818 :: pos131
private noncomputable def neg133 := box818 :: neg106
private noncomputable def mask133 := fullMask 1 box818 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box818 ||| a) eq131
private noncomputable def box819 : List (Fin 29) := [3,8,11,15,17,21,23]
private noncomputable def box820 : List (Fin 29) := [1,5,9,17,18,23,28]
private noncomputable def box821 : List (Fin 29) := [3,5,9,14,17,21,28]
private noncomputable def box822 : List (Fin 29) := [3,8,10,13,15,20,27]
private noncomputable def box823 : List (Fin 29) := [4,8,10,12,15,20,26]
private noncomputable def box824 : List (Fin 29) := [4,6,8,12,16,21,28]
private noncomputable def box825 : List (Fin 29) := [2,5,9,14,20,22,27]
private noncomputable def box826 : List (Fin 29) := [3,7,10,12,17,20,27]
private noncomputable def box827 : List (Fin 29) := [3,7,11,13,17,22,24]
private noncomputable def box828 : List (Fin 29) := [3,5,9,13,16,24,27]
private noncomputable def box829 : List (Fin 29) := [1,5,10,15,20,24,26]
private noncomputable def box830 : List (Fin 29) := [3,8,11,14,16,21,24]
private noncomputable def box831 : List (Fin 29) := [2,4,9,15,19,22,28]
private noncomputable def box832 : List (Fin 29) := [2,7,10,13,16,20,28]
private noncomputable def box833 : List (Fin 29) := [2,6,8,15,17,23,27]
private noncomputable def box834 : List (Fin 29) := [1,6,11,15,18,22,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(58,box663),(58,box14),(87,box13),(29,box819),(58,box820),(29,box821),(29,box822),(87,box818),(29,box823),(58,box824),(58,box825),(29,box826),(29,box827),(29,box828),(29,box829),(29,box830),(29,box831),(29,box832),(29,box833),(29,box834)] [] 203
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box835 : List (Fin 29) := [1,6,10,12,14,25,28]
private noncomputable def box836 : List (Fin 29) := [1,6,9,18,20,22,25]
private noncomputable def box837 : List (Fin 29) := [1,6,9,16,18,21,27]
private noncomputable def box838 : List (Fin 29) := [1,8,10,16,21,22,23]
private noncomputable def box839 : List (Fin 29) := [0,6,8,13,21,25,27]
private noncomputable def box840 : List (Fin 29) := [0,6,8,17,20,23,28]
private noncomputable def box841 : List (Fin 29) := [0,6,9,13,20,25,27]
private noncomputable def box842 : List (Fin 29) := [3,4,10,13,18,19,28]
private noncomputable def box843 : List (Fin 29) := [3,4,8,13,17,23,27]
private noncomputable def box844 : List (Fin 29) := [2,4,10,13,17,24,26]
private noncomputable def box845 : List (Fin 29) := [2,4,8,13,19,23,27]
private noncomputable def box846 : List (Fin 29) := [7,9,11,12,14,20,22]
private noncomputable def box847 : List (Fin 29) := [0,3,12,15,19,24,28]
private noncomputable def box848 : List (Fin 29) := [2,3,12,15,19,21,26]
private noncomputable def box849 : List (Fin 29) := [2,3,12,14,21,23,25]
private noncomputable def box850 : List (Fin 29) := [4,5,7,15,16,21,26]
private noncomputable def box851 : List (Fin 29) := [4,5,9,13,16,20,26]
private noncomputable def box852 : List (Fin 29) := [5,8,9,11,14,20,25]
private noncomputable def box853 : List (Fin 29) := [4,5,8,15,16,21,25]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(2900,box835),(3016,box836),(43326,box837),(6583,box838),(3480,box839),(13166,box840),(609,box841),(8613,box842),(377,box843),(24679,box844),(8033,box845),(15805,box846),(31146,box847),(1479,box848),(14210,box849),(7424,box663),(21924,box850),(319,box851),(22910,box852),(1276,box853)] [] 55825
private theorem checked135 : leaf135.checkCount tally 6 376740 mask133 pos133 neg106 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq133 checked135
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg106 := SignCertificate.splitExcludes box818 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg106 := SignCertificate.splitExcludes box800 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg106 := SignCertificate.splitExcludes box790 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg106 := SignCertificate.splitExcludes box774 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg106 := SignCertificate.splitExcludes box761 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg106 := SignCertificate.splitExcludes box742 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg106 := SignCertificate.splitExcludes box733 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg106 := SignCertificate.splitExcludes box728 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg106 := SignCertificate.splitExcludes box707 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg106 := SignCertificate.splitExcludes box697 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg106 := SignCertificate.splitExcludes box685 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg106 := SignCertificate.splitExcludes box679 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg106 := SignCertificate.splitExcludes box669 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.splitExcludes box664 (by decide) ok109 ok108
private noncomputable def box854 : List (Fin 29) := [2,6,8,14,16,18,22]
private noncomputable def pos136 := box854 :: pos106
private noncomputable def neg136 := box854 :: seedNeg
private noncomputable def mask136 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,18,22,27] [3,6,9,11,15,20,23] [2,3,6,9,17,22,28] [1,2,5,12,15,24,28] [1,3,8,14,19,22,23] [1,3,7,12,17,23,26] [0,2,7,18,22,25,26] [2,6,8,14,16,18,22]
private theorem cached136 : fullMask 1 box854 ||| mask106 = mask136 := by decide +kernel
private theorem eq136 : fullUnion 1 pos136 = mask136 := (congrArg (fun a => fullMask 1 box854 ||| a) eq106).trans cached136
private noncomputable def box855 : List (Fin 29) := [3,5,9,11,20,26,28]
private noncomputable def box856 : List (Fin 29) := [1,7,11,12,21,25,28]
private noncomputable def box857 : List (Fin 29) := [1,7,9,13,22,25,28]
private noncomputable def box858 : List (Fin 29) := [4,8,10,11,17,25,27]
private noncomputable def box859 : List (Fin 29) := [3,7,10,13,17,23,27]
private noncomputable def box860 : List (Fin 29) := [3,5,9,13,20,23,28]
private noncomputable def box861 : List (Fin 29) := [1,5,10,13,22,27,28]
private noncomputable def box862 : List (Fin 29) := [3,5,11,13,21,23,27]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(174,box13),(232,box854),(58,box855),(29,box856),(116,box14),(29,box857),(29,box858),(29,box859),(29,box860),(58,box861),(58,box862)] [] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask106 pos106 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos106 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq106 checked137
private noncomputable def box863 : List (Fin 29) := [3,5,8,11,13,22,24]
private noncomputable def pos138 := box863 :: pos136
private noncomputable def neg138 := box863 :: seedNeg
private noncomputable def mask138 := fullMask 1 box863 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box863 ||| a) eq136
private noncomputable def box864 : List (Fin 29) := [2,7,11,16,17,23,27]
private noncomputable def box865 : List (Fin 29) := [2,6,14,16,19,20,28]
private noncomputable def box866 : List (Fin 29) := [1,9,12,15,17,23,28]
private noncomputable def box867 : List (Fin 29) := [2,6,9,15,20,22,28]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(29,box864),(174,box13),(232,box863),(203,box14),(58,box865),(29,box866),(116,box867)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box868 : List (Fin 29) := [0,4,10,12,19,24,27]
private noncomputable def pos140 := box868 :: pos138
private noncomputable def neg140 := box868 :: seedNeg
private noncomputable def mask140 := fullMask 1 box868 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box868 ||| a) eq138
private noncomputable def box869 : List (Fin 29) := [3,7,9,11,15,17,23]
private noncomputable def pos141 := box869 :: pos138
private noncomputable def neg141 := box869 :: neg140
private noncomputable def mask141 := fullMask 1 box869 ||| mask138
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box869 ||| a) eq138
private noncomputable def box870 : List (Fin 29) := [4,5,6,17,21,25,28]
private noncomputable def box871 : List (Fin 29) := [2,6,14,18,21,22,25]
private noncomputable def box872 : List (Fin 29) := [1,6,8,16,21,25,28]
private noncomputable def box873 : List (Fin 29) := [2,5,8,13,20,26,28]
private noncomputable def box874 : List (Fin 29) := [2,6,12,14,19,21,28]
private noncomputable def box875 : List (Fin 29) := [2,5,13,16,20,22,27]
private noncomputable def box876 : List (Fin 29) := [1,5,8,16,21,26,28]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(29,box870),(116,box868),(203,box869),(87,box14),(29,box871),(29,box872),(29,box873),(58,box874),(87,box875),(58,box876),(116,box13)] [] 203
private theorem checked142 : leaf142.checkCount tally 6 376740 mask138 pos138 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos138 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq138 checked142
private noncomputable def box877 : List (Fin 29) := [3,5,8,13,15,20,26]
private noncomputable def pos143 := box877 :: pos141
private noncomputable def neg143 := box877 :: neg140
private noncomputable def mask143 := fullMask 1 box877 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box877 ||| a) eq141
private noncomputable def box878 : List (Fin 29) := [2,5,11,15,18,23,28]
private noncomputable def box879 : List (Fin 29) := [2,9,12,16,21,23,24]
private noncomputable def box880 : List (Fin 29) := [2,5,9,14,21,23,28]
private noncomputable def box881 : List (Fin 29) := [1,8,13,15,17,23,28]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(174,box868),(232,box877),(203,box14),(29,box878),(29,box879),(116,box880),(29,box235),(29,box881)] [] 203
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box882 : List (Fin 29) := [2,5,9,11,13,20,28]
private noncomputable def pos145 := box882 :: pos143
private noncomputable def neg145 := box882 :: neg140
private noncomputable def mask145 := fullMask 1 box882 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box882 ||| a) eq143
private noncomputable def box883 : List (Fin 29) := [3,6,8,15,20,23,27]
private noncomputable def box884 : List (Fin 29) := [2,7,13,16,17,23,26]
private noncomputable def box885 : List (Fin 29) := [3,6,12,14,17,22,27]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(203,box882),(203,box13),(232,box14),(174,box883),(29,box884),(29,box885)] [(29,box663)] 203
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box886 : List (Fin 29) := [1,3,5,11,20,24,27]
private noncomputable def pos147 := box886 :: pos145
private noncomputable def neg147 := box886 :: neg140
private noncomputable def mask147 := fullMask 1 box886 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box886 ||| a) eq145
private noncomputable def box887 : List (Fin 29) := [2,6,10,14,17,23,28]
private noncomputable def box888 : List (Fin 29) := [4,9,12,14,15,22,26]
private noncomputable def box889 : List (Fin 29) := [4,8,12,15,17,19,26]
private noncomputable def box890 : List (Fin 29) := [4,8,12,15,19,21,23]
private noncomputable def box891 : List (Fin 29) := [4,9,12,13,17,18,28]
private noncomputable def box892 : List (Fin 29) := [2,8,9,13,19,22,28]
private noncomputable def box893 : List (Fin 29) := [2,8,13,14,17,23,26]
private noncomputable def box894 : List (Fin 29) := [4,6,13,14,17,21,26]
private noncomputable def box895 : List (Fin 29) := [5,6,12,13,17,22,26]
private noncomputable def box896 : List (Fin 29) := [6,9,13,15,18,19,23]
private noncomputable def box897 : List (Fin 29) := [4,6,9,13,16,23,28]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(87,box887),(406,box886),(406,box14),(174,box888),(58,box889),(116,box491),(29,box890),(29,box891),(116,box892),(87,box893),(58,box894),(29,box895),(29,box896),(58,box897)] [] 406
private theorem checked148 : leaf148.checkCount tally 6 376740 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box898 : List (Fin 29) := [3,5,8,11,18,20,23]
private noncomputable def pos149 := box898 :: pos147
private noncomputable def neg149 := box898 :: neg140
private noncomputable def mask149 := fullMask 1 box898 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box898 ||| a) eq147
private noncomputable def box899 : List (Fin 29) := [1,6,9,13,20,25,28]
private noncomputable def box900 : List (Fin 29) := [1,6,9,15,21,26,27]
private noncomputable def box901 : List (Fin 29) := [2,7,10,14,17,22,28]
private noncomputable def box902 : List (Fin 29) := [2,6,14,15,16,22,28]
private noncomputable def box903 : List (Fin 29) := [2,8,12,13,17,25,26]
private noncomputable def box904 : List (Fin 29) := [1,9,13,14,17,24,27]
private noncomputable def box905 : List (Fin 29) := [1,7,9,14,17,27,28]
private noncomputable def box906 : List (Fin 29) := [2,7,13,16,17,22,26]
private noncomputable def box907 : List (Fin 29) := [6,7,9,15,17,22,25]
private noncomputable def leaf150 : SignCertificate.Tree 29 := .leaf [(58,box899),(29,box900),(203,box898),(116,box868),(87,box13),(58,box14),(29,box901),(87,box902),(29,box903),(29,box904),(29,box905),(58,box906),(29,box907)] [] 203
private theorem checked150 : leaf150.checkCount tally 6 376740 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 28 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box908 : List (Fin 29) := [3,5,8,9,13,23,28]
private noncomputable def pos151 := box908 :: pos149
private noncomputable def neg151 := box908 :: neg140
private noncomputable def mask151 := fullMask 1 box908 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box908 ||| a) eq149
private noncomputable def box909 : List (Fin 29) := [4,11,14,15,17,20,23]
private noncomputable def box910 : List (Fin 29) := [2,8,11,16,17,22,26]
private noncomputable def box911 : List (Fin 29) := [2,7,14,15,17,22,26]
private noncomputable def box912 : List (Fin 29) := [3,6,11,15,17,21,27]
private noncomputable def box913 : List (Fin 29) := [5,11,14,16,17,20,22]
private noncomputable def box914 : List (Fin 29) := [1,6,12,17,20,22,27]
private noncomputable def box915 : List (Fin 29) := [2,6,11,15,18,22,27]
private noncomputable def box916 : List (Fin 29) := [2,7,14,17,19,20,26]
private noncomputable def box917 : List (Fin 29) := [2,9,12,15,17,20,27]
private noncomputable def box918 : List (Fin 29) := [1,6,11,15,17,24,28]
private noncomputable def box919 : List (Fin 29) := [2,6,10,15,17,24,27]
private noncomputable def box920 : List (Fin 29) := [2,5,13,16,20,22,26]
private noncomputable def box921 : List (Fin 29) := [2,6,11,16,19,20,28]
private noncomputable def box922 : List (Fin 29) := [2,6,13,16,19,22,25]
private noncomputable def leaf152 : SignCertificate.Tree 29 := .leaf [(58,box909),(87,box868),(551,box908),(58,box910),(29,box911),(551,box14),(58,box912),(29,box913),(87,box914),(464,box13),(290,box915),(29,box916),(29,box917),(29,box918),(29,box919),(29,box920),(29,box470),(29,box921),(58,box922)] [] 609
private theorem checked152 : leaf152.checkCount tally 6 376740 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 28 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box923 : List (Fin 29) := [5,7,9,11,13,17,23]
private noncomputable def pos153 := box923 :: pos151
private noncomputable def neg153 := box923 :: neg140
private noncomputable def mask153 : Nat := unionDigits% 29 1 1 mask136 [3,5,8,11,13,22,24] [3,7,9,11,15,17,23] [3,5,8,13,15,20,26] [2,5,9,11,13,20,28] [1,3,5,11,20,24,27] [3,5,8,11,18,20,23] [3,5,8,9,13,23,28] [5,7,9,11,13,17,23]
private theorem cached153 : fullMask 1 box923 ||| mask151 = mask153 := by decide +kernel
private theorem eq153 : fullUnion 1 pos153 = mask153 := (congrArg (fun a => fullMask 1 box923 ||| a) eq151).trans cached153
private noncomputable def box924 : List (Fin 29) := [2,3,8,15,21,27,28]
private noncomputable def box925 : List (Fin 29) := [1,3,8,18,22,27,28]
private noncomputable def box926 : List (Fin 29) := [3,6,8,18,19,22,27]
private noncomputable def box927 : List (Fin 29) := [1,3,11,16,20,26,28]
private noncomputable def box928 : List (Fin 29) := [1,6,13,16,20,23,26]
private noncomputable def box929 : List (Fin 29) := [1,6,13,15,20,21,28]
private noncomputable def box930 : List (Fin 29) := [3,5,6,16,22,24,28]
private noncomputable def box931 : List (Fin 29) := [3,6,9,16,19,22,26]
private noncomputable def box932 : List (Fin 29) := [2,6,11,16,18,21,27]
private noncomputable def box933 : List (Fin 29) := [3,4,6,16,20,27,28]
private noncomputable def box934 : List (Fin 29) := [2,3,15,18,20,22,28]
private noncomputable def box935 : List (Fin 29) := [2,6,13,15,20,22,25]
private noncomputable def box936 : List (Fin 29) := [2,6,12,16,18,23,25]
private noncomputable def box937 : List (Fin 29) := [1,6,13,17,21,22,26]
private noncomputable def box938 : List (Fin 29) := [2,5,6,14,23,26,28]
private noncomputable def box939 : List (Fin 29) := [3,6,11,15,17,22,26]
private noncomputable def box940 : List (Fin 29) := [2,5,6,17,20,26,28]
private noncomputable def leaf154 : SignCertificate.Tree 29 := .leaf [(22040,box923),(10411,box868),(8497,box924),(4756,box925),(551,box926),(15312,box14),(1537,box927),(2088,box928),(2726,box929),(870,box930),(14297,box13),(3538,box931),(493,box932),(870,box933),(3596,box934),(9396,box935),(870,box936),(29,box937),(580,box938),(1363,box939),(2146,box940)] [] 25578
private theorem checked154 : leaf154.checkCount tally 6 376740 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 28 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box941 : List (Fin 29) := [1,3,11,15,19,20,24]
private noncomputable def pos155 := box941 :: pos153
private noncomputable def neg155 := box941 :: neg140
private noncomputable def mask155 := fullMask 1 box941 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box941 ||| a) eq153
private noncomputable def box942 : List (Fin 29) := [4,7,8,13,16,23,28]
private noncomputable def box943 : List (Fin 29) := [4,8,9,13,18,21,26]
private noncomputable def box944 : List (Fin 29) := [5,6,9,14,18,23,25]
private noncomputable def box945 : List (Fin 29) := [2,6,9,15,18,23,27]
private noncomputable def box946 : List (Fin 29) := [2,6,12,14,17,22,27]
private noncomputable def box947 : List (Fin 29) := [1,5,8,13,21,26,28]
private noncomputable def box948 : List (Fin 29) := [2,9,11,13,17,23,26]
private noncomputable def box949 : List (Fin 29) := [2,4,8,12,21,26,28]
private noncomputable def box950 : List (Fin 29) := [5,6,8,13,16,23,28]
private noncomputable def box951 : List (Fin 29) := [3,5,9,14,17,23,28]
private noncomputable def box952 : List (Fin 29) := [5,7,9,14,17,21,26]
private noncomputable def leaf156 : SignCertificate.Tree 29 := .leaf [(29,box942),(174,box941),(87,box868),(116,box14),(29,box943),(29,box944),(29,box945),(87,box946),(29,box947),(29,box948),(58,box949),(58,box950),(29,box951),(58,box952)] [] 203
private theorem checked156 : leaf156.checkCount tally 6 376740 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 28 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box953 : List (Fin 29) := [3,7,11,15,16,18,22]
private noncomputable def pos157 := box953 :: pos155
private noncomputable def neg157 := box953 :: neg140
private noncomputable def mask157 := fullMask 1 box953 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box953 ||| a) eq155
private noncomputable def box954 : List (Fin 29) := [5,8,9,13,17,21,26]
private noncomputable def box955 : List (Fin 29) := [2,6,9,15,20,23,26]
private noncomputable def box956 : List (Fin 29) := [2,6,13,14,17,23,26]
private noncomputable def box957 : List (Fin 29) := [1,5,8,13,21,25,28]
private noncomputable def box958 : List (Fin 29) := [1,6,9,14,20,25,27]
private noncomputable def box959 : List (Fin 29) := [2,6,9,14,19,23,27]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(29,box538),(29,box13),(174,box868),(29,box14),(29,box954),(203,box953),(87,box955),(58,box956),(145,box957),(29,box958),(29,box959)] [] 203
private theorem checked158 : leaf158.checkCount tally 6 376740 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box960 : List (Fin 29) := [2,3,6,13,16,25,28]
private noncomputable def pos159 := box960 :: pos157
private noncomputable def neg159 := box960 :: neg140
private noncomputable def mask159 := fullMask 1 box960 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box960 ||| a) eq157
private noncomputable def box961 : List (Fin 29) := [1,5,9,14,20,23,28]
private noncomputable def box962 : List (Fin 29) := [4,8,11,14,18,22,23]
private noncomputable def box963 : List (Fin 29) := [3,5,9,15,20,22,26]
private noncomputable def box964 : List (Fin 29) := [1,8,11,14,17,23,27]
private noncomputable def box965 : List (Fin 29) := [2,6,9,15,20,22,26]
private noncomputable def box966 : List (Fin 29) := [3,8,12,14,17,22,24]
private noncomputable def box967 : List (Fin 29) := [3,8,12,15,17,21,24]
private noncomputable def box968 : List (Fin 29) := [3,7,8,15,19,22,26]
private noncomputable def box969 : List (Fin 29) := [5,7,8,14,17,22,26]
private noncomputable def box970 : List (Fin 29) := [5,8,12,15,18,21,22]
private noncomputable def box971 : List (Fin 29) := [5,8,9,13,15,22,26]
private noncomputable def box972 : List (Fin 29) := [5,8,11,12,15,21,26]
private noncomputable def box973 : List (Fin 29) := [1,5,9,15,19,23,28]
private noncomputable def box974 : List (Fin 29) := [6,7,11,15,17,22,23]
private noncomputable def box975 : List (Fin 29) := [1,7,9,15,19,23,27]
private noncomputable def box976 : List (Fin 29) := [2,8,10,14,17,22,26]
private noncomputable def box977 : List (Fin 29) := [2,8,11,14,21,22,24]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(493,box961),(1421,box868),(1392,box14),(1276,box960),(406,box962),(290,box963),(116,box964),(522,box965),(435,box550),(87,box966),(116,box967),(58,box968),(87,box969),(145,box970),(174,box971),(58,box972),(58,box973),(29,box974),(290,box975),(87,box339),(29,box976),(116,box977)] [(116,box663)] 1827
private theorem checked160 : leaf160.checkCount tally 6 376740 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box978 : List (Fin 29) := [5,8,10,11,16,19,27]
private noncomputable def box979 : List (Fin 29) := [4,6,9,13,17,21,26]
private noncomputable def box980 : List (Fin 29) := [1,6,8,15,19,22,28]
private noncomputable def box981 : List (Fin 29) := [1,8,11,16,20,21,25]
private noncomputable def box982 : List (Fin 29) := [2,5,11,14,20,23,25]
private noncomputable def box983 : List (Fin 29) := [3,5,10,14,20,22,25]
private noncomputable def box984 : List (Fin 29) := [3,5,11,15,21,22,24]
private noncomputable def box985 : List (Fin 29) := [2,5,12,14,16,23,27]
private noncomputable def box986 : List (Fin 29) := [2,5,12,15,17,21,27]
private noncomputable def box987 : List (Fin 29) := [2,5,9,12,18,23,28]
private noncomputable def box988 : List (Fin 29) := [3,6,11,15,16,20,27]
private noncomputable def box989 : List (Fin 29) := [3,7,9,13,16,23,26]
private noncomputable def box990 : List (Fin 29) := [1,5,9,15,17,24,28]
private noncomputable def box991 : List (Fin 29) := [2,9,13,15,17,20,24]
private noncomputable def box992 : List (Fin 29) := [3,9,13,14,18,20,23]
private noncomputable def box993 : List (Fin 29) := [3,5,8,14,20,23,26]
private noncomputable def box994 : List (Fin 29) := [3,6,10,13,17,22,26]
private noncomputable def box995 : List (Fin 29) := [2,4,8,13,20,23,28]
private noncomputable def box996 : List (Fin 29) := [2,6,11,13,18,22,26]
private noncomputable def box997 : List (Fin 29) := [3,7,10,14,17,21,25]
private noncomputable def box998 : List (Fin 29) := [3,7,9,14,17,21,26]
private noncomputable def box999 : List (Fin 29) := [3,7,9,15,17,22,25]
private noncomputable def box1000 : List (Fin 29) := [3,8,11,14,17,20,25]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(203,box978),(5162,box979),(24824,box868),(17951,box980),(290,box981),(21170,box14),(4321,box982),(2755,box983),(638,box984),(8352,box985),(3219,box986),(1160,box987),(29,box173),(928,box988),(6583,box989),(10875,box990),(1218,box991),(3509,box992),(6032,box993),(1769,box994),(7569,box995),(11716,box996),(783,box997),(6293,box998),(2726,box999),(5510,box1000)] [] 37555
private theorem checked161 : leaf161.checkCount tally 6 376740 mask159 pos159 neg140 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos159 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq159 checked161
private theorem ok159 : SignCertificate.Excludes 28 6 pos157 neg140 := SignCertificate.splitExcludes box960 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 28 6 pos155 neg140 := SignCertificate.splitExcludes box953 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 28 6 pos153 neg140 := SignCertificate.splitExcludes box941 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 28 6 pos151 neg140 := SignCertificate.splitExcludes box923 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 28 6 pos149 neg140 := SignCertificate.splitExcludes box908 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 28 6 pos147 neg140 := SignCertificate.splitExcludes box898 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg140 := SignCertificate.splitExcludes box886 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg140 := SignCertificate.splitExcludes box882 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg140 := SignCertificate.splitExcludes box877 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.splitExcludes box869 (by decide) ok143 ok142
private noncomputable def box1001 : List (Fin 29) := [3,5,6,9,13,23,28]
private noncomputable def pos162 := box1001 :: pos140
private noncomputable def neg162 := box1001 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1001 ||| mask140
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1001 ||| a) eq140
private noncomputable def box1002 : List (Fin 29) := [2,8,14,17,20,22,24]
private noncomputable def box1003 : List (Fin 29) := [2,8,11,15,18,21,27]
private noncomputable def box1004 : List (Fin 29) := [2,11,13,15,17,20,27]
private noncomputable def box1005 : List (Fin 29) := [3,7,9,16,17,22,27]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(203,box1001),(174,box13),(29,box1002),(261,box14),(58,box1003),(29,box230),(58,box1004),(29,box1005)] [] 203
private theorem checked163 : leaf163.checkCount tally 6 376740 mask140 pos140 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos140 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq140 checked163
private noncomputable def box1006 : List (Fin 29) := [2,5,9,11,15,22,27]
private noncomputable def pos164 := box1006 :: pos162
private noncomputable def neg164 := box1006 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1006 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1006 ||| a) eq162
private noncomputable def box1007 : List (Fin 29) := [3,6,13,17,19,23,24]
private noncomputable def box1008 : List (Fin 29) := [4,6,8,13,17,23,28]
private noncomputable def box1009 : List (Fin 29) := [3,6,8,16,20,21,28]
private noncomputable def box1010 : List (Fin 29) := [3,6,8,13,19,23,28]
private noncomputable def box1011 : List (Fin 29) := [3,8,10,13,17,20,28]
private noncomputable def box1012 : List (Fin 29) := [3,6,12,14,17,20,28]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box1006),(232,box14),(29,box1007),(29,box1008),(58,box1009),(58,box1010),(29,box1011),(29,box1012)] [] 203
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1013 : List (Fin 29) := [1,5,11,14,17,20,23]
private noncomputable def pos166 := box1013 :: pos164
private noncomputable def neg166 := box1013 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1013 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1013 ||| a) eq164
private noncomputable def box1014 : List (Fin 29) := [2,3,9,15,21,26,28]
private noncomputable def box1015 : List (Fin 29) := [3,6,8,13,19,25,27]
private noncomputable def box1016 : List (Fin 29) := [4,7,9,12,16,22,28]
private noncomputable def box1017 : List (Fin 29) := [4,8,10,13,15,22,27]
private noncomputable def box1018 : List (Fin 29) := [3,7,10,12,19,22,27]
private noncomputable def box1019 : List (Fin 29) := [3,8,9,12,19,23,27]
private noncomputable def box1020 : List (Fin 29) := [4,6,9,12,18,22,28]
private noncomputable def box1021 : List (Fin 29) := [2,4,8,13,21,27,28]
private noncomputable def box1022 : List (Fin 29) := [2,6,8,13,22,26,27]
private noncomputable def box1023 : List (Fin 29) := [3,6,8,15,18,24,27]
private noncomputable def box1024 : List (Fin 29) := [3,6,9,12,18,23,28]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(464,box1013),(174,box13),(290,box14),(145,box1014),(116,box1015),(87,box1016),(87,box1017),(29,box1018),(29,box1019),(58,box277),(29,box1020),(29,box1021),(116,box1022),(29,box1023),(58,box1024)] [(58,box15)] 406
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1025 : List (Fin 29) := [5,8,9,11,13,17,20]
private noncomputable def pos168 := box1025 :: pos166
private noncomputable def neg168 := box1025 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1025 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1025 ||| a) eq166
private noncomputable def box1026 : List (Fin 29) := [2,3,7,18,23,26,28]
private noncomputable def box1027 : List (Fin 29) := [2,3,8,16,21,27,28]
private noncomputable def box1028 : List (Fin 29) := [2,6,11,15,18,23,27]
private noncomputable def box1029 : List (Fin 29) := [3,6,8,13,22,23,27]
private noncomputable def box1030 : List (Fin 29) := [2,6,10,15,20,22,27]
private noncomputable def box1031 : List (Fin 29) := [1,6,9,15,21,23,28]
private noncomputable def box1032 : List (Fin 29) := [1,3,14,18,22,26,27]
private noncomputable def box1033 : List (Fin 29) := [2,3,13,17,20,23,28]
private noncomputable def box1034 : List (Fin 29) := [2,5,6,15,22,26,28]
private noncomputable def leaf169 : SignCertificate.Tree 29 := .leaf [(174,box1025),(174,box14),(203,box13),(29,box483),(29,box1026),(29,box1027),(29,box1028),(58,box1029),(29,box1030),(29,box1031),(29,box1032),(29,box1033),(29,box686),(29,box1034)] [(58,box0)] 203
private theorem checked169 : leaf169.checkCount tally 6 376740 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 28 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1035 : List (Fin 29) := [3,5,8,11,17,21,25]
private noncomputable def pos170 := box1035 :: pos168
private noncomputable def neg170 := box1035 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1035 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1035 ||| a) eq168
private noncomputable def box1036 : List (Fin 29) := [2,6,9,15,19,23,27]
private noncomputable def box1037 : List (Fin 29) := [2,6,10,15,18,23,27]
private noncomputable def box1038 : List (Fin 29) := [2,8,9,15,16,23,28]
private noncomputable def box1039 : List (Fin 29) := [2,6,12,15,16,22,28]
private noncomputable def box1040 : List (Fin 29) := [2,6,9,13,20,22,28]
private noncomputable def box1041 : List (Fin 29) := [1,7,10,13,20,23,28]
private noncomputable def box1042 : List (Fin 29) := [1,6,9,15,20,23,28]
private noncomputable def box1043 : List (Fin 29) := [2,7,13,15,18,20,27]
private noncomputable def box1044 : List (Fin 29) := [2,7,11,13,18,23,27]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(203,box13),(203,box1035),(29,box1036),(29,box1037),(29,box1038),(29,box1039),(145,box14),(58,box1040),(29,box1041),(58,box1042),(29,box1043),(29,box1044)] [(29,box663)] 203
private theorem checked171 : leaf171.checkCount tally 6 376740 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1045 : List (Fin 29) := [2,3,5,9,16,26,28]
private noncomputable def pos172 := box1045 :: pos170
private noncomputable def neg172 := box1045 :: seedNeg
private noncomputable def mask172 : Nat := unionDigits% 29 1 1 mask136 [3,5,8,11,13,22,24] [0,4,10,12,19,24,27] [3,5,6,9,13,23,28] [2,5,9,11,15,22,27] [1,5,11,14,17,20,23] [5,8,9,11,13,17,20] [3,5,8,11,17,21,25] [2,3,5,9,16,26,28]
private theorem cached172 : fullMask 1 box1045 ||| mask170 = mask172 := by decide +kernel
private theorem eq172 : fullUnion 1 pos172 = mask172 := (congrArg (fun a => fullMask 1 box1045 ||| a) eq170).trans cached172
private noncomputable def box1046 : List (Fin 29) := [5,8,12,13,15,21,25]
private noncomputable def box1047 : List (Fin 29) := [6,8,11,13,18,22,23]
private noncomputable def box1048 : List (Fin 29) := [6,8,11,15,17,20,23]
private noncomputable def box1049 : List (Fin 29) := [1,8,11,15,19,22,27]
private noncomputable def box1050 : List (Fin 29) := [1,7,11,15,21,22,27]
private noncomputable def box1051 : List (Fin 29) := [2,7,13,15,20,22,24]
private noncomputable def box1052 : List (Fin 29) := [3,6,10,15,20,22,25]
private noncomputable def box1053 : List (Fin 29) := [1,6,11,13,20,23,28]
private noncomputable def box1054 : List (Fin 29) := [2,6,9,14,20,23,27]
private noncomputable def box1055 : List (Fin 29) := [4,8,12,13,20,22,23]
private noncomputable def leaf173 : SignCertificate.Tree 29 := .leaf [(174,box14),(29,box1046),(174,box1045),(174,box13),(58,box1047),(58,box1048),(29,box1049),(29,box1050),(29,box1051),(29,box1052),(29,box1053),(29,box1054),(29,box1055)] [(29,box663)] 203
private theorem checked173 : leaf173.checkCount tally 6 376740 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 28 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1056 : List (Fin 29) := [1,5,9,12,16,20,28]
private noncomputable def pos174 := box1056 :: pos172
private noncomputable def neg174 := box1056 :: seedNeg
private noncomputable def mask174 := fullMask 1 box1056 ||| mask172
private theorem eq174 : fullUnion 1 pos174 = mask174 := congrArg (fun a => fullMask 1 box1056 ||| a) eq172
private noncomputable def box1057 : List (Fin 29) := [2,4,10,15,21,23,27]
private noncomputable def box1058 : List (Fin 29) := [3,6,8,14,17,25,27]
private noncomputable def box1059 : List (Fin 29) := [3,6,8,15,23,24,25]
private noncomputable def box1060 : List (Fin 29) := [3,6,11,15,19,23,24]
private noncomputable def box1061 : List (Fin 29) := [2,6,8,15,19,24,27]
private noncomputable def box1062 : List (Fin 29) := [2,7,8,13,22,23,27]
private noncomputable def box1063 : List (Fin 29) := [3,6,11,14,18,21,26]
private noncomputable def box1064 : List (Fin 29) := [2,8,11,14,17,22,26]
private noncomputable def box1065 : List (Fin 29) := [2,4,8,17,22,24,27]
private noncomputable def box1066 : List (Fin 29) := [3,7,11,13,17,24,25]
private noncomputable def box1067 : List (Fin 29) := [4,6,11,13,18,22,25]
private noncomputable def box1068 : List (Fin 29) := [2,7,8,15,22,23,26]
private noncomputable def box1069 : List (Fin 29) := [3,7,10,13,19,22,25]
private noncomputable def leaf175 : SignCertificate.Tree 29 := .leaf [(348,box13),(464,box14),(58,box543),(812,box1056),(87,box341),(203,box1057),(87,box1058),(58,box1059),(203,box1060),(116,box1061),(203,box1062),(232,box1063),(174,box1064),(58,box1065),(29,box1066),(116,box1067),(58,box1068),(58,box1069)] [] 812
private theorem checked175 : leaf175.checkCount tally 6 376740 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 28 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1070 : List (Fin 29) := [3,9,10,12,14,17,23]
private noncomputable def pos176 := box1070 :: pos174
private noncomputable def neg176 := box1070 :: seedNeg
private noncomputable def mask176 := fullMask 1 box1070 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1070 ||| a) eq174
private noncomputable def box1071 : List (Fin 29) := [2,4,8,13,20,25,28]
private noncomputable def box1072 : List (Fin 29) := [1,5,6,15,22,27,28]
private noncomputable def box1073 : List (Fin 29) := [2,6,8,15,19,23,27]
private noncomputable def box1074 : List (Fin 29) := [2,5,6,15,22,24,28]
private noncomputable def box1075 : List (Fin 29) := [2,6,11,18,20,22,24]
private noncomputable def box1076 : List (Fin 29) := [3,5,8,16,20,22,27]
private noncomputable def box1077 : List (Fin 29) := [1,5,8,13,20,26,28]
private noncomputable def box1078 : List (Fin 29) := [2,5,6,17,20,24,28]
private noncomputable def box1079 : List (Fin 29) := [4,6,8,11,20,23,27]
private noncomputable def box1080 : List (Fin 29) := [2,6,11,16,19,20,27]
private noncomputable def box1081 : List (Fin 29) := [2,5,8,13,21,25,27]
private noncomputable def box1082 : List (Fin 29) := [1,4,8,13,22,26,28]
private noncomputable def box1083 : List (Fin 29) := [4,6,9,12,19,22,26]
private noncomputable def box1084 : List (Fin 29) := [1,4,11,19,20,22,28]
private noncomputable def box1085 : List (Fin 29) := [2,6,9,17,19,21,27]
private noncomputable def box1086 : List (Fin 29) := [2,5,7,15,22,24,27]
private noncomputable def leaf177 : SignCertificate.Tree 29 := .leaf [(493,box14),(493,box1070),(87,box1071),(87,box1072),(58,box1073),(319,box13),(87,box1074),(58,box1075),(58,box1076),(203,box1077),(29,box1078),(58,box1079),(58,box1080),(29,box1081),(58,box1082),(29,box1083),(58,box1084),(87,box1085),(116,box1086),(58,box390)] [] 609
private theorem checked177 : leaf177.checkCount tally 6 376740 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 28 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1087 : List (Fin 29) := [2,5,8,13,19,22,25]
private noncomputable def pos178 := box1087 :: pos176
private noncomputable def neg178 := box1087 :: seedNeg
private noncomputable def mask178 := fullMask 1 box1087 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1087 ||| a) eq176
private noncomputable def box1088 : List (Fin 29) := [3,7,11,13,15,20,28]
private noncomputable def box1089 : List (Fin 29) := [3,7,9,11,17,23,28]
private noncomputable def box1090 : List (Fin 29) := [4,6,9,12,16,23,27]
private noncomputable def box1091 : List (Fin 29) := [3,5,9,12,18,23,28]
private noncomputable def box1092 : List (Fin 29) := [3,6,9,12,17,24,27]
private noncomputable def box1093 : List (Fin 29) := [1,8,11,15,17,23,27]
private noncomputable def box1094 : List (Fin 29) := [2,3,11,15,18,24,28]
private noncomputable def box1095 : List (Fin 29) := [2,6,11,15,17,21,27]
private noncomputable def box1096 : List (Fin 29) := [3,6,9,14,17,22,27]
private noncomputable def box1097 : List (Fin 29) := [1,4,10,15,20,23,28]
private noncomputable def box1098 : List (Fin 29) := [1,7,9,14,18,23,28]
private noncomputable def box1099 : List (Fin 29) := [1,6,11,15,16,24,28]
private noncomputable def box1100 : List (Fin 29) := [1,6,10,14,18,23,28]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(377,box1087),(348,box14),(203,box13),(58,box1088),(29,box1089),(29,box1090),(29,box1091),(145,box1092),(58,box1093),(29,box1094),(58,box1095),(116,box1096),(174,box1097),(29,box1098),(29,box1099),(29,box1100)] [(58,box663)] 406
private theorem checked179 : leaf179.checkCount tally 6 376740 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1101 : List (Fin 29) := [4,6,11,13,14,18,26]
private noncomputable def pos180 := box1101 :: pos178
private noncomputable def neg180 := box1101 :: seedNeg
private noncomputable def mask180 := fullMask 1 box1101 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1101 ||| a) eq178
private noncomputable def box1102 : List (Fin 29) := [1,3,9,16,20,24,28]
private noncomputable def box1103 : List (Fin 29) := [4,6,8,12,17,22,27]
private noncomputable def box1104 : List (Fin 29) := [2,5,10,13,17,23,28]
private noncomputable def box1105 : List (Fin 29) := [2,5,9,15,19,23,27]
private noncomputable def box1106 : List (Fin 29) := [1,5,8,15,21,24,27]
private noncomputable def box1107 : List (Fin 29) := [1,5,10,15,20,23,27]
private noncomputable def box1108 : List (Fin 29) := [1,3,8,15,20,25,28]
private noncomputable def box1109 : List (Fin 29) := [5,7,11,13,17,20,23]
private noncomputable def box1110 : List (Fin 29) := [2,6,12,15,19,22,24]
private noncomputable def box1111 : List (Fin 29) := [2,5,9,12,21,24,27]
private noncomputable def box1112 : List (Fin 29) := [2,7,11,12,17,22,27]
private noncomputable def box1113 : List (Fin 29) := [2,8,9,12,17,22,28]
private noncomputable def box1114 : List (Fin 29) := [1,3,9,14,22,24,28]
private noncomputable def box1115 : List (Fin 29) := [2,6,9,12,19,22,28]
private noncomputable def box1116 : List (Fin 29) := [1,5,8,17,22,23,27]
private noncomputable def box1117 : List (Fin 29) := [2,5,8,16,19,23,27]
private noncomputable def box1118 : List (Fin 29) := [1,3,10,16,20,23,28]
private noncomputable def box1119 : List (Fin 29) := [2,8,11,15,20,22,23]
private noncomputable def box1120 : List (Fin 29) := [2,6,9,13,20,22,27]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(203,box13),(406,box14),(116,box1102),(87,box1103),(29,box1104),(319,box1101),(174,box1105),(58,box1106),(29,box1107),(203,box1108),(145,box1109),(58,box1110),(87,box1111),(58,box1112),(87,box1113),(87,box1114),(29,box1115),(58,box1116),(87,box994),(29,box1117),(58,box1118),(29,box1119),(58,box819),(29,box1120)] [] 609
private theorem checked181 : leaf181.checkCount tally 6 376740 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1121 : List (Fin 29) := [1,7,10,15,16,23,26]
private noncomputable def box1122 : List (Fin 29) := [1,7,10,13,19,24,25]
private noncomputable def box1123 : List (Fin 29) := [1,7,10,13,16,23,27]
private noncomputable def box1124 : List (Fin 29) := [1,7,10,12,20,21,27]
private noncomputable def box1125 : List (Fin 29) := [2,7,8,17,19,21,25]
private noncomputable def box1126 : List (Fin 29) := [0,6,10,12,22,23,28]
private noncomputable def box1127 : List (Fin 29) := [0,6,10,15,18,23,28]
private noncomputable def box1128 : List (Fin 29) := [3,5,6,14,18,22,28]
private noncomputable def box1129 : List (Fin 29) := [6,9,12,15,16,17,21]
private noncomputable def box1130 : List (Fin 29) := [5,6,12,14,16,17,27]
private noncomputable def box1131 : List (Fin 29) := [3,5,6,16,17,22,28]
private noncomputable def box1132 : List (Fin 29) := [3,8,11,12,16,19,26]
private noncomputable def box1133 : List (Fin 29) := [4,7,9,11,18,20,26]
private noncomputable def box1134 : List (Fin 29) := [2,5,11,13,18,22,27]
private noncomputable def box1135 : List (Fin 29) := [2,8,11,13,17,20,25]
private noncomputable def box1136 : List (Fin 29) := [2,5,9,13,17,22,28]
private noncomputable def box1137 : List (Fin 29) := [1,3,11,16,21,24,25]
private noncomputable def box1138 : List (Fin 29) := [3,8,9,15,18,20,23]
private noncomputable def box1139 : List (Fin 29) := [1,3,8,15,21,24,27]
private noncomputable def box1140 : List (Fin 29) := [3,5,9,16,18,21,25]
private noncomputable def leaf182 : SignCertificate.Tree 29 := .leaf [(1827,box1121),(638,box1122),(2291,box1123),(522,box1124),(1653,box1125),(2059,box1126),(2320,box1127),(2291,box1128),(899,box1129),(812,box1130),(609,box1131),(5568,box13),(87,box1132),(3016,box1133),(2320,box1134),(3306,box1135),(2668,box1136),(1218,box1137),(1450,box1138),(3451,box1139),(2204,box1140)] [] 9947
private theorem checked182 : leaf182.checkCount tally 6 376740 mask180 pos180 seedNeg := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 28 6 pos180 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf182 thresholdOK eq180 checked182
private theorem ok180 : SignCertificate.Excludes 28 6 pos178 seedNeg := SignCertificate.splitExcludes box1101 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 28 6 pos176 seedNeg := SignCertificate.splitExcludes box1087 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 28 6 pos174 seedNeg := SignCertificate.splitExcludes box1070 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 28 6 pos172 seedNeg := SignCertificate.splitExcludes box1056 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 seedNeg := SignCertificate.splitExcludes box1045 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 28 6 pos168 seedNeg := SignCertificate.splitExcludes box1035 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 seedNeg := SignCertificate.splitExcludes box1025 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 seedNeg := SignCertificate.splitExcludes box1013 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.splitExcludes box1006 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box1001 (by decide) ok164 ok163
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box868 (by decide) ok162 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box863 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box854 (by decide) ok138 ok137
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box663 (by decide) ok136 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box653 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box642 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box630 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box622 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box618 (by decide) ok98 ok97
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok96 ok1

theorem region10 : SignCertificate.Excludes 28 6 [[0,8,10,15,18,20,26],[1,4,8,13,17,20,26],[2,6,9,11,15,20,23],[2,5,8,9,15,17,28],[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,12,14,19,24,26],[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
