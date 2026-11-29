import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00051

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,4,11,16,20,24,28]
private noncomputable def box1 : List (Fin 29) := [0,6,12,16,20,24,27]
private noncomputable def box2 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def box3 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box4 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box5 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box6 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box7 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box8 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box9 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box10 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10]
private noncomputable def seedNeg : List (List (Fin 29)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26] [0,5,8,10,20,24,28] [0,6,12,16,20,24,27] [0,4,11,16,20,24,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box11 : List (Fin 29) := [0,9,11,16,21,23,26]
private noncomputable def pos0 := box11 :: seedPos
private noncomputable def neg0 := box11 :: seedNeg
private noncomputable def mask0 := fullMask 1 box11 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 29) := [2,4,7,13,15,18,24]
private noncomputable def pos1 := box12 :: seedPos
private noncomputable def neg1 := box12 :: neg0
private noncomputable def mask1 := fullMask 1 box12 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box12 ||| a) seedEq
private noncomputable def box13 : List (Fin 29) := [3,6,10,12,18,22,27]
private noncomputable def box14 : List (Fin 29) := [1,9,10,12,21,27,28]
private noncomputable def box15 : List (Fin 29) := [1,6,10,14,22,25,28]
private noncomputable def box16 : List (Fin 29) := [1,6,11,16,19,25,28]
private noncomputable def box17 : List (Fin 29) := [1,5,10,18,20,26,28]
private noncomputable def box18 : List (Fin 29) := [1,5,10,17,20,27,28]
private noncomputable def box19 : List (Fin 29) := [1,7,12,18,21,22,28]
private noncomputable def box20 : List (Fin 29) := [5,6,8,12,19,22,27]
private noncomputable def box21 : List (Fin 29) := [1,6,11,14,20,26,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box11),(348,box12),(58,box13),(29,box14),(29,box15),(29,box16),(29,box17),(29,box18),(29,box19),(29,box20),(29,box21)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box22 : List (Fin 29) := [1,5,6,8,13,19,27]
private noncomputable def pos3 := box22 :: pos1
private noncomputable def neg3 := box22 :: neg0
private noncomputable def mask3 := fullMask 1 box22 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box22 ||| a) eq1
private noncomputable def box23 : List (Fin 29) := [3,4,10,14,17,25,28]
private noncomputable def box24 : List (Fin 29) := [3,4,12,16,17,23,28]
private noncomputable def box25 : List (Fin 29) := [4,7,10,15,19,22,24]
private noncomputable def box26 : List (Fin 29) := [2,4,13,18,20,22,28]
private noncomputable def box27 : List (Fin 29) := [3,7,12,17,18,23,24]
private noncomputable def box28 : List (Fin 29) := [2,7,14,17,18,23,25]
private noncomputable def box29 : List (Fin 29) := [3,9,13,15,17,20,25]
private noncomputable def box30 : List (Fin 29) := [2,4,11,15,19,24,28]
private noncomputable def box31 : List (Fin 29) := [3,7,12,14,17,22,25]
private noncomputable def box32 : List (Fin 29) := [4,10,11,15,18,20,24]
private noncomputable def box33 : List (Fin 29) := [3,8,10,15,18,21,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(464,box22),(406,box11),(29,box23),(58,box24),(29,box25),(116,box26),(29,box27),(87,box28),(29,box29),(145,box30),(145,box31),(29,box32),(116,box33)] [] 406
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box34 : List (Fin 29) := [1,4,8,13,17,19,25]
private noncomputable def pos5 := box34 :: pos3
private noncomputable def neg5 := box34 :: neg0
private noncomputable def mask5 := fullMask 1 box34 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box34 ||| a) eq3
private noncomputable def box35 : List (Fin 29) := [2,6,7,15,22,24,28]
private noncomputable def box36 : List (Fin 29) := [3,6,7,12,21,24,28]
private noncomputable def box37 : List (Fin 29) := [3,6,7,13,19,24,28]
private noncomputable def box38 : List (Fin 29) := [5,6,12,15,18,22,24]
private noncomputable def box39 : List (Fin 29) := [3,7,11,13,15,21,28]
private noncomputable def box40 : List (Fin 29) := [3,7,11,14,15,22,27]
private noncomputable def box41 : List (Fin 29) := [3,6,10,12,15,24,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(377,box34),(203,box11),(29,box35),(87,box36),(29,box37),(29,box38),(29,box39),(29,box40),(29,box41)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box42 : List (Fin 29) := [0,6,8,12,21,25,28]
private noncomputable def pos7 := box42 :: pos5
private noncomputable def neg7 := box42 :: neg0
private noncomputable def mask7 := fullMask 1 box42 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box42 ||| a) eq5
private noncomputable def box43 : List (Fin 29) := [1,7,9,11,15,17,23]
private noncomputable def pos8 := box43 :: pos5
private noncomputable def neg8 := box43 :: neg7
private noncomputable def mask8 := fullMask 1 box43 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box43 ||| a) eq5
private noncomputable def box44 : List (Fin 29) := [2,5,13,19,21,22,26]
private noncomputable def box45 : List (Fin 29) := [3,4,12,14,19,24,27]
private noncomputable def box46 : List (Fin 29) := [4,5,14,18,19,20,26]
private noncomputable def box47 : List (Fin 29) := [2,5,11,18,20,23,26]
private noncomputable def box48 : List (Fin 29) := [2,5,10,19,20,24,26]
private noncomputable def box49 : List (Fin 29) := [3,4,13,18,19,22,27]
private noncomputable def box50 : List (Fin 29) := [3,5,10,15,19,22,26]
private noncomputable def box51 : List (Fin 29) := [2,4,13,16,19,25,27]
private noncomputable def box52 : List (Fin 29) := [2,5,12,16,19,22,27]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(406,box42),(522,box43),(29,box44),(145,box45),(29,box46),(116,box47),(29,box48),(145,box49),(145,box50),(58,box51),(58,box52)] [] 406
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box53 : List (Fin 29) := [1,4,7,10,17,22,25]
private noncomputable def pos10 := box53 :: pos8
private noncomputable def neg10 := box53 :: neg7
private noncomputable def mask10 := fullMask 1 box53 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box53 ||| a) eq8
private noncomputable def box54 : List (Fin 29) := [2,6,12,15,19,20,28]
private noncomputable def box55 : List (Fin 29) := [2,6,14,15,18,20,28]
private noncomputable def box56 : List (Fin 29) := [4,11,14,15,18,19,24]
private noncomputable def box57 : List (Fin 29) := [3,7,12,14,15,20,28]
private noncomputable def box58 : List (Fin 29) := [3,5,12,13,16,24,27]
private noncomputable def box59 : List (Fin 29) := [3,9,14,15,19,20,24]
private noncomputable def box60 : List (Fin 29) := [3,6,12,13,19,20,27]
private noncomputable def box61 : List (Fin 29) := [3,6,12,14,18,19,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(58,box42),(319,box53),(145,box11),(29,box54),(58,box55),(29,box56),(29,box57),(58,box58),(58,box59),(29,box60),(29,box61)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box62 : List (Fin 29) := [1,4,11,14,18,20,24]
private noncomputable def pos12 := box62 :: pos10
private noncomputable def neg12 := box62 :: neg7
private noncomputable def mask12 := fullMask 1 box62 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box62 ||| a) eq10
private noncomputable def box63 : List (Fin 29) := [3,5,9,13,17,22,28]
private noncomputable def box64 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box65 : List (Fin 29) := [3,7,11,15,17,19,27]
private noncomputable def box66 : List (Fin 29) := [4,7,10,15,16,19,27]
private noncomputable def box67 : List (Fin 29) := [3,5,10,15,17,22,27]
private noncomputable def box68 : List (Fin 29) := [3,5,9,15,16,25,27]
private noncomputable def box69 : List (Fin 29) := [3,6,10,15,16,23,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(290,box42),(29,box63),(348,box62),(58,box64),(58,box11),(29,box65),(29,box66),(87,box67),(29,box68),(29,box69)] [(116,box0),(29,box1)] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box70 : List (Fin 29) := [3,4,6,8,13,17,25]
private noncomputable def pos14 := box70 :: pos12
private noncomputable def neg14 := box70 :: neg7
private noncomputable def mask14 := fullMask 1 box70 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box70 ||| a) eq12
private noncomputable def box71 : List (Fin 29) := [2,7,13,15,19,20,27]
private noncomputable def box72 : List (Fin 29) := [1,7,12,17,20,22,28]
private noncomputable def box73 : List (Fin 29) := [2,5,11,15,19,21,28]
private noncomputable def box74 : List (Fin 29) := [1,5,13,15,22,24,28]
private noncomputable def box75 : List (Fin 29) := [1,9,12,14,20,24,27]
private noncomputable def box76 : List (Fin 29) := [2,10,12,17,19,23,24]
private noncomputable def box77 : List (Fin 29) := [2,5,10,15,18,24,27]
private noncomputable def box78 : List (Fin 29) := [1,10,13,14,19,22,28]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(232,box70),(203,box11),(58,box71),(116,box72),(29,box73),(29,box74),(29,box75),(29,box76),(87,box77),(29,box78)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box79 : List (Fin 29) := [2,5,8,11,14,17,23]
private noncomputable def pos16 := box79 :: pos14
private noncomputable def neg16 := box79 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,4,7,13,15,18,24] [1,5,6,8,13,19,27] [1,4,8,13,17,19,25] [1,7,9,11,15,17,23] [1,4,7,10,17,22,25] [1,4,11,14,18,20,24] [3,4,6,8,13,17,25] [2,5,8,11,14,17,23]
private theorem cached16 : fullMask 1 box79 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box79 ||| a) eq14).trans cached16
private noncomputable def box80 : List (Fin 29) := [1,7,10,18,19,26,27]
private noncomputable def box81 : List (Fin 29) := [1,4,14,21,22,25,27]
private noncomputable def box82 : List (Fin 29) := [1,4,16,17,19,26,28]
private noncomputable def box83 : List (Fin 29) := [3,4,16,19,20,21,27]
private noncomputable def box84 : List (Fin 29) := [3,4,13,16,19,22,27]
private noncomputable def box85 : List (Fin 29) := [1,7,15,19,20,24,26]
private noncomputable def box86 : List (Fin 29) := [1,10,14,18,20,22,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(58,box80),(174,box42),(319,box79),(29,box81),(29,box82),(29,box11),(29,box83),(87,box84),(58,box85),(29,box86)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box87 : List (Fin 29) := [1,4,7,12,16,20,27]
private noncomputable def pos18 := box87 :: pos16
private noncomputable def neg18 := box87 :: neg7
private noncomputable def mask18 := fullMask 1 box87 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box87 ||| a) eq16
private noncomputable def box88 : List (Fin 29) := [5,9,11,15,17,19,24]
private noncomputable def box89 : List (Fin 29) := [3,6,10,14,18,19,28]
private noncomputable def box90 : List (Fin 29) := [2,5,13,15,19,24,26]
private noncomputable def box91 : List (Fin 29) := [2,10,13,15,19,23,24]
private noncomputable def box92 : List (Fin 29) := [3,6,12,17,19,22,24]
private noncomputable def box93 : List (Fin 29) := [3,9,12,14,18,21,24]
private noncomputable def box94 : List (Fin 29) := [3,5,9,14,19,24,26]
private noncomputable def box95 : List (Fin 29) := [3,6,11,15,18,22,25]
private noncomputable def box96 : List (Fin 29) := [3,6,10,15,18,23,25]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(116,box42),(319,box87),(145,box11),(29,box88),(29,box89),(29,box90),(58,box91),(29,box92),(29,box93),(29,box94),(29,box95),(58,box96)] [(58,box1)] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box97 : List (Fin 29) := [0,2,5,8,19,26,28]
private noncomputable def pos20 := box97 :: pos18
private noncomputable def neg20 := box97 :: neg7
private noncomputable def mask20 := fullMask 1 box97 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box97 ||| a) eq18
private noncomputable def box98 : List (Fin 29) := [1,10,14,17,22,23,25]
private noncomputable def box99 : List (Fin 29) := [1,12,15,16,22,23,25]
private noncomputable def box100 : List (Fin 29) := [1,10,13,15,18,23,27]
private noncomputable def box101 : List (Fin 29) := [1,7,13,16,20,23,27]
private noncomputable def box102 : List (Fin 29) := [6,7,12,15,18,20,23]
private noncomputable def box103 : List (Fin 29) := [4,7,11,13,16,21,25]
private noncomputable def box104 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box105 : List (Fin 29) := [3,9,12,14,17,21,24]
private noncomputable def box106 : List (Fin 29) := [3,9,11,15,17,21,24]
private noncomputable def box107 : List (Fin 29) := [1,10,15,16,18,22,27]
private noncomputable def box108 : List (Fin 29) := [1,9,13,16,19,22,27]
private noncomputable def box109 : List (Fin 29) := [4,6,11,15,18,20,25]
private noncomputable def box110 : List (Fin 29) := [4,7,12,16,17,20,24]
private noncomputable def box111 : List (Fin 29) := [4,9,12,14,16,20,24]
private noncomputable def box112 : List (Fin 29) := [4,6,11,16,18,21,24]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(638,box97),(174,box98),(58,box99),(87,box100),(29,box101),(58,box102),(145,box103),(116,box104),(29,box105),(145,box106),(29,box107),(29,box108),(29,box109),(58,box110),(203,box111),(87,box112)] [(232,box0)] 406
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box113 : List (Fin 29) := [0,9,13,15,20,21,25]
private noncomputable def pos22 := box113 :: pos20
private noncomputable def neg22 := box113 :: neg7
private noncomputable def mask22 := fullMask 1 box113 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box113 ||| a) eq20
private noncomputable def box114 : List (Fin 29) := [1,5,7,13,17,23,24]
private noncomputable def pos23 := box114 :: pos20
private noncomputable def neg23 := box114 :: neg22
private noncomputable def mask23 := fullMask 1 box114 ||| mask20
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box114 ||| a) eq20
private noncomputable def box115 : List (Fin 29) := [3,4,10,15,19,23,27]
private noncomputable def box116 : List (Fin 29) := [3,6,9,12,18,22,27]
private noncomputable def box117 : List (Fin 29) := [3,6,11,16,18,19,27]
private noncomputable def box118 : List (Fin 29) := [2,4,11,18,19,22,28]
private noncomputable def box119 : List (Fin 29) := [3,6,11,12,16,22,27]
private noncomputable def box120 : List (Fin 29) := [4,5,10,12,18,22,27]
private noncomputable def box121 : List (Fin 29) := [3,4,12,16,17,24,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(319,box114),(232,box113),(116,box42),(58,box115),(29,box116),(58,box117),(87,box118),(29,box119),(29,box11),(29,box120),(29,box121)] [(145,box3),(29,box1)] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask20 pos20 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos20 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq20 checked24
private noncomputable def box122 : List (Fin 29) := [1,2,5,14,19,24,28]
private noncomputable def pos25 := box122 :: pos23
private noncomputable def neg25 := box122 :: neg22
private noncomputable def mask25 := fullMask 1 box122 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box122 ||| a) eq23
private noncomputable def box123 : List (Fin 29) := [5,8,11,12,16,18,27]
private noncomputable def box124 : List (Fin 29) := [4,6,8,15,17,22,26]
private noncomputable def box125 : List (Fin 29) := [3,7,8,15,17,23,26]
private noncomputable def box126 : List (Fin 29) := [4,7,10,11,17,22,26]
private noncomputable def box127 : List (Fin 29) := [3,6,11,14,18,22,25]
private noncomputable def box128 : List (Fin 29) := [3,6,10,15,18,22,25]
private noncomputable def box129 : List (Fin 29) := [4,7,8,12,16,22,27]
private noncomputable def box130 : List (Fin 29) := [3,6,8,12,18,23,27]
private noncomputable def box131 : List (Fin 29) := [3,7,10,12,16,23,26]
private noncomputable def box132 : List (Fin 29) := [3,6,10,13,16,23,26]
private noncomputable def box133 : List (Fin 29) := [3,7,10,13,16,22,26]
private noncomputable def box134 : List (Fin 29) := [3,6,11,15,16,20,27]
private noncomputable def box135 : List (Fin 29) := [4,8,12,16,17,20,23]
private noncomputable def box136 : List (Fin 29) := [4,7,10,15,17,18,27]
private noncomputable def box137 : List (Fin 29) := [3,6,11,12,17,21,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(2436,box122),(2030,box113),(406,box11),(348,box123),(29,box124),(203,box125),(1334,box126),(116,box127),(290,box128),(174,box129),(1334,box130),(58,box131),(87,box132),(319,box133),(58,box134),(348,box135),(348,box136),(174,box137)] [] 2436
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box138 : List (Fin 29) := [0,2,5,14,22,26,27]
private noncomputable def pos27 := box138 :: pos25
private noncomputable def neg27 := box138 :: neg22
private noncomputable def mask27 := fullMask 1 box138 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box138 ||| a) eq25
private noncomputable def box139 : List (Fin 29) := [3,6,9,12,17,20,28]
private noncomputable def box140 : List (Fin 29) := [4,6,10,13,18,23,24]
private noncomputable def box141 : List (Fin 29) := [5,8,11,12,17,20,24]
private noncomputable def box142 : List (Fin 29) := [4,7,11,16,18,19,24]
private noncomputable def box143 : List (Fin 29) := [6,8,12,13,18,19,23]
private noncomputable def box144 : List (Fin 29) := [5,7,12,16,18,19,23]
private noncomputable def box145 : List (Fin 29) := [1,8,12,15,17,23,28]
private noncomputable def box146 : List (Fin 29) := [1,6,11,16,19,24,28]
private noncomputable def box147 : List (Fin 29) := [3,6,12,16,17,23,24]
private noncomputable def box148 : List (Fin 29) := [4,7,11,13,17,21,24]
private noncomputable def box149 : List (Fin 29) := [5,7,10,12,18,21,24]
private noncomputable def box150 : List (Fin 29) := [1,7,10,16,19,23,28]
private noncomputable def box151 : List (Fin 29) := [4,6,10,12,18,20,26]
private noncomputable def box152 : List (Fin 29) := [4,6,10,15,18,21,24]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(696,box138),(87,box139),(406,box113),(29,box140),(174,box141),(58,box142),(116,box143),(29,box144),(116,box145),(87,box146),(29,box147),(174,box148),(29,box149),(116,box150),(29,box151),(116,box152)] [(290,box1),(319,box3)] 406
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box153 : List (Fin 29) := [0,1,8,12,20,27,28]
private noncomputable def pos29 := box153 :: pos27
private noncomputable def neg29 := box153 :: neg22
private noncomputable def mask29 := fullMask 1 box153 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box153 ||| a) eq27
private noncomputable def box154 : List (Fin 29) := [4,5,13,14,21,22,24]
private noncomputable def box155 : List (Fin 29) := [4,8,11,12,16,22,24]
private noncomputable def box156 : List (Fin 29) := [3,6,10,14,18,21,25]
private noncomputable def box157 : List (Fin 29) := [3,6,9,14,19,22,25]
private noncomputable def box158 : List (Fin 29) := [3,6,9,13,19,23,25]
private noncomputable def box159 : List (Fin 29) := [4,5,9,12,18,23,26]
private noncomputable def box160 : List (Fin 29) := [4,5,9,13,17,23,26]
private noncomputable def box161 : List (Fin 29) := [4,6,13,15,17,20,24]
private noncomputable def box162 : List (Fin 29) := [5,7,11,13,16,20,24]
private noncomputable def box163 : List (Fin 29) := [3,7,12,14,17,21,24]
private noncomputable def box164 : List (Fin 29) := [5,7,13,14,16,19,24]
private noncomputable def box165 : List (Fin 29) := [4,6,11,16,19,21,23]
private noncomputable def box166 : List (Fin 29) := [3,7,10,15,17,22,24]
private noncomputable def box167 : List (Fin 29) := [2,5,11,15,17,23,27]
private noncomputable def box168 : List (Fin 29) := [3,6,10,17,18,22,24]
private noncomputable def box169 : List (Fin 29) := [2,6,10,16,18,22,26]
private noncomputable def box170 : List (Fin 29) := [2,6,9,14,19,24,26]
private noncomputable def box171 : List (Fin 29) := [2,5,11,16,18,24,26]
private noncomputable def box172 : List (Fin 29) := [4,7,9,14,15,23,25]
private noncomputable def box173 : List (Fin 29) := [4,7,11,14,16,19,25]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(1566,box154),(290,box155),(14819,box153),(2581,box156),(203,box157),(2929,box158),(1856,box159),(1856,box160),(957,box161),(261,box162),(1740,box163),(1740,box164),(3712,box165),(5684,box166),(2900,box167),(870,box168),(4872,box169),(1595,box170),(3828,box171),(754,box172),(3828,box173),(3712,box113)] [(3712,box1),(812,box0)] 14007
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box174 : List (Fin 29) := [2,4,6,10,16,23,26]
private noncomputable def pos31 := box174 :: pos29
private noncomputable def neg31 := box174 :: neg22
private noncomputable def mask31 := fullMask 1 box174 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box174 ||| a) eq29
private noncomputable def box175 : List (Fin 29) := [3,5,10,12,19,20,28]
private noncomputable def box176 : List (Fin 29) := [1,8,13,17,18,22,27]
private noncomputable def box177 : List (Fin 29) := [1,8,12,16,19,22,27]
private noncomputable def box178 : List (Fin 29) := [1,8,10,16,19,22,28]
private noncomputable def box179 : List (Fin 29) := [1,7,10,14,19,24,28]
private noncomputable def box180 : List (Fin 29) := [5,8,13,14,15,19,24]
private noncomputable def box181 : List (Fin 29) := [3,5,12,14,17,19,28]
private noncomputable def box182 : List (Fin 29) := [1,9,12,14,18,22,28]
private noncomputable def box183 : List (Fin 29) := [3,7,11,14,17,22,24]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(29,box175),(319,box174),(29,box42),(174,box113),(58,box176),(29,box177),(58,box178),(29,box179),(29,box180),(29,box181),(29,box182),(29,box183)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box184 : List (Fin 29) := [1,4,9,13,18,22,26]
private noncomputable def pos33 := box184 :: pos31
private noncomputable def neg33 := box184 :: neg22
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask16 [1,4,7,12,16,20,27] [0,2,5,8,19,26,28] [1,5,7,13,17,23,24] [1,2,5,14,19,24,28] [0,2,5,14,22,26,27] [0,1,8,12,20,27,28] [2,4,6,10,16,23,26] [1,4,9,13,18,22,26]
private theorem cached33 : fullMask 1 box184 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box184 ||| a) eq31).trans cached33
private noncomputable def box185 : List (Fin 29) := [2,5,10,16,17,23,27]
private noncomputable def box186 : List (Fin 29) := [3,7,11,14,16,22,24]
private noncomputable def box187 : List (Fin 29) := [3,7,13,15,18,19,24]
private noncomputable def box188 : List (Fin 29) := [2,7,10,14,18,20,27]
private noncomputable def box189 : List (Fin 29) := [3,8,10,15,17,20,24]
private noncomputable def box190 : List (Fin 29) := [2,6,11,15,18,19,28]
private noncomputable def box191 : List (Fin 29) := [5,7,10,14,16,19,24]
private noncomputable def box192 : List (Fin 29) := [3,7,11,12,15,20,27]
private noncomputable def box193 : List (Fin 29) := [3,5,11,14,17,20,27]
private noncomputable def box194 : List (Fin 29) := [3,7,12,16,18,20,23]
private noncomputable def box195 : List (Fin 29) := [2,7,11,15,20,23,24]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(232,box185),(348,box42),(406,box184),(58,box113),(87,box186),(87,box187),(29,box188),(58,box189),(58,box190),(58,box191),(29,box192),(116,box193),(29,box194),(87,box195)] [] 406
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box196 : List (Fin 29) := [1,4,7,11,17,24,28]
private noncomputable def pos35 := box196 :: pos33
private noncomputable def neg35 := box196 :: neg22
private noncomputable def mask35 := fullMask 1 box196 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box196 ||| a) eq33
private noncomputable def box197 : List (Fin 29) := [3,6,12,14,16,19,26]
private noncomputable def box198 : List (Fin 29) := [3,6,10,14,18,19,26]
private noncomputable def box199 : List (Fin 29) := [3,5,8,15,18,23,26]
private noncomputable def box200 : List (Fin 29) := [2,5,9,16,18,23,27]
private noncomputable def box201 : List (Fin 29) := [2,6,11,14,17,23,26]
private noncomputable def box202 : List (Fin 29) := [2,5,10,14,22,23,26]
private noncomputable def box203 : List (Fin 29) := [3,5,8,14,19,21,27]
private noncomputable def box204 : List (Fin 29) := [5,8,10,14,16,19,23]
private noncomputable def box205 : List (Fin 29) := [2,8,10,12,19,22,26]
private noncomputable def box206 : List (Fin 29) := [2,6,8,15,19,22,27]
private noncomputable def box207 : List (Fin 29) := [3,6,8,12,17,22,27]
private noncomputable def box208 : List (Fin 29) := [3,5,10,12,19,23,26]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(406,box196),(406,box113),(116,box197),(29,box198),(29,box199),(145,box200),(58,box201),(87,box202),(58,box203),(58,box204),(58,box205),(58,box206),(145,box207),(29,box208)] [] 406
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box209 : List (Fin 29) := [1,4,7,15,20,22,27]
private noncomputable def pos37 := box209 :: pos35
private noncomputable def neg37 := box209 :: neg22
private noncomputable def mask37 := fullMask 1 box209 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box209 ||| a) eq35
private noncomputable def box210 : List (Fin 29) := [3,8,12,14,17,18,24]
private noncomputable def box211 : List (Fin 29) := [3,6,11,14,17,20,24]
private noncomputable def box212 : List (Fin 29) := [1,5,10,14,19,26,28]
private noncomputable def box213 : List (Fin 29) := [4,7,11,13,17,18,24]
private noncomputable def box214 : List (Fin 29) := [2,5,10,13,18,23,27]
private noncomputable def box215 : List (Fin 29) := [2,5,10,16,18,23,26]
private noncomputable def box216 : List (Fin 29) := [3,8,11,13,16,19,24]
private noncomputable def box217 : List (Fin 29) := [2,6,10,13,17,24,26]
private noncomputable def box218 : List (Fin 29) := [2,9,12,13,17,19,26]
private noncomputable def box219 : List (Fin 29) := [3,9,10,14,16,19,24]
private noncomputable def box220 : List (Fin 29) := [3,6,10,13,17,19,26]
private noncomputable def box221 : List (Fin 29) := [2,5,11,14,16,22,28]
private noncomputable def box222 : List (Fin 29) := [2,5,10,14,16,23,28]
private noncomputable def box223 : List (Fin 29) := [3,5,11,14,18,23,24]
private noncomputable def box224 : List (Fin 29) := [2,5,9,14,16,24,28]
private noncomputable def box225 : List (Fin 29) := [5,6,10,13,17,18,25]
private noncomputable def box226 : List (Fin 29) := [2,9,13,14,17,19,25]
private noncomputable def box227 : List (Fin 29) := [2,9,11,13,16,18,28]
private noncomputable def box228 : List (Fin 29) := [5,9,11,14,15,17,24]
private noncomputable def box229 : List (Fin 29) := [1,9,11,14,17,24,27]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(1073,box42),(58,box210),(290,box11),(58,box113),(1334,box209),(29,box211),(58,box212),(87,box213),(58,box214),(551,box215),(290,box216),(29,box217),(290,box218),(377,box219),(203,box220),(87,box221),(58,box222),(464,box223),(29,box224),(87,box225),(203,box226),(116,box227),(29,box228),(29,box229)] [] 1421
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box230 : List (Fin 29) := [0,1,14,18,23,26,28]
private noncomputable def pos39 := box230 :: pos37
private noncomputable def neg39 := box230 :: neg22
private noncomputable def mask39 := fullMask 1 box230 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box230 ||| a) eq37
private noncomputable def box231 : List (Fin 29) := [4,7,8,12,16,22,24]
private noncomputable def box232 : List (Fin 29) := [2,5,10,13,18,22,27]
private noncomputable def box233 : List (Fin 29) := [4,6,8,11,17,19,27]
private noncomputable def box234 : List (Fin 29) := [4,7,9,11,17,19,25]
private noncomputable def box235 : List (Fin 29) := [5,6,8,13,17,20,24]
private noncomputable def box236 : List (Fin 29) := [2,5,11,15,16,22,27]
private noncomputable def box237 : List (Fin 29) := [2,7,9,15,19,21,25]
private noncomputable def box238 : List (Fin 29) := [2,7,10,12,16,21,27]
private noncomputable def box239 : List (Fin 29) := [2,7,11,14,19,21,24]
private noncomputable def box240 : List (Fin 29) := [3,7,10,12,17,20,24]
private noncomputable def box241 : List (Fin 29) := [3,5,8,13,19,24,25]
private noncomputable def box242 : List (Fin 29) := [3,6,11,12,16,20,25]
private noncomputable def box243 : List (Fin 29) := [4,6,8,11,15,20,27]
private noncomputable def box244 : List (Fin 29) := [4,6,9,13,17,19,24]
private noncomputable def box245 : List (Fin 29) := [4,6,9,12,16,21,24]
private noncomputable def box246 : List (Fin 29) := [4,6,9,11,17,20,25]
private noncomputable def box247 : List (Fin 29) := [3,6,8,11,16,22,27]
private noncomputable def box248 : List (Fin 29) := [3,5,10,15,17,20,25]
private noncomputable def box249 : List (Fin 29) := [2,5,8,16,20,22,27]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(1015,box230),(174,box231),(319,box232),(116,box233),(290,box113),(87,box234),(87,box235),(261,box236),(116,box237),(174,box238),(58,box239),(58,box42),(406,box240),(145,box241),(174,box242),(174,box243),(174,box244),(319,box245),(29,box246),(174,box247),(116,box248),(87,box249)] [(290,box1),(58,box0)] 1015
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box250 : List (Fin 29) := [2,4,13,16,18,22,24]
private noncomputable def pos41 := box250 :: pos39
private noncomputable def neg41 := box250 :: neg22
private noncomputable def mask41 := fullMask 1 box250 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box250 ||| a) eq39
private noncomputable def box251 : List (Fin 29) := [1,5,11,15,19,23,28]
private noncomputable def box252 : List (Fin 29) := [1,5,10,15,19,26,27]
private noncomputable def box253 : List (Fin 29) := [3,6,10,13,17,20,23]
private noncomputable def box254 : List (Fin 29) := [3,5,9,11,17,22,26]
private noncomputable def box255 : List (Fin 29) := [4,7,9,11,15,20,24]
private noncomputable def box256 : List (Fin 29) := [3,7,9,12,17,19,24]
private noncomputable def box257 : List (Fin 29) := [1,7,9,16,19,23,27]
private noncomputable def box258 : List (Fin 29) := [1,7,11,14,20,23,26]
private noncomputable def box259 : List (Fin 29) := [3,5,10,13,16,18,27]
private noncomputable def box260 : List (Fin 29) := [3,7,10,14,15,20,23]
private noncomputable def box261 : List (Fin 29) := [2,7,10,11,17,20,27]
private noncomputable def box262 : List (Fin 29) := [2,4,10,15,18,23,27]
private noncomputable def box263 : List (Fin 29) := [3,5,9,14,17,19,26]
private noncomputable def box264 : List (Fin 29) := [1,8,11,14,17,22,27]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(174,box42),(145,box250),(29,box251),(58,box252),(29,box253),(29,box254),(29,box113),(29,box255),(29,box256),(29,box257),(58,box258),(29,box259),(29,box260),(29,box261),(29,box262),(58,box263),(29,box264)] [] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box265 : List (Fin 29) := [1,5,12,15,18,19,28]
private noncomputable def box266 : List (Fin 29) := [1,5,11,16,19,24,25]
private noncomputable def box267 : List (Fin 29) := [1,5,11,15,21,23,25]
private noncomputable def box268 : List (Fin 29) := [1,5,14,15,17,23,26]
private noncomputable def box269 : List (Fin 29) := [2,4,8,14,20,24,26]
private noncomputable def box270 : List (Fin 29) := [4,6,8,12,13,18,23]
private noncomputable def box271 : List (Fin 29) := [2,6,9,10,12,22,28]
private noncomputable def box272 : List (Fin 29) := [5,8,10,12,13,17,20]
private noncomputable def box273 : List (Fin 29) := [0,3,16,19,22,25,27]
private noncomputable def box274 : List (Fin 29) := [0,3,16,20,21,26,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(29,box265),(116,box266),(29,box267),(29,box268),(29,box269),(174,box270),(174,box271),(58,box272),(58,box273),(145,box274)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask41 pos41 neg22 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq41 checked43
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg22 := SignCertificate.splitExcludes box250 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg22 := SignCertificate.splitExcludes box230 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg22 := SignCertificate.splitExcludes box209 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg22 := SignCertificate.splitExcludes box196 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg22 := SignCertificate.splitExcludes box184 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg22 := SignCertificate.splitExcludes box174 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg22 := SignCertificate.splitExcludes box153 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg22 := SignCertificate.splitExcludes box138 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg22 := SignCertificate.splitExcludes box122 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.splitExcludes box114 (by decide) ok25 ok24
private noncomputable def box275 : List (Fin 29) := [1,7,11,13,16,19,23]
private noncomputable def pos44 := box275 :: pos22
private noncomputable def neg44 := box275 :: neg7
private noncomputable def mask44 := fullMask 1 box275 ||| mask22
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box275 ||| a) eq22
private noncomputable def box276 : List (Fin 29) := [3,5,10,15,17,22,26]
private noncomputable def box277 : List (Fin 29) := [3,4,9,14,18,25,27]
private noncomputable def box278 : List (Fin 29) := [2,4,10,15,20,24,27]
private noncomputable def box279 : List (Fin 29) := [2,5,10,14,20,22,27]
private noncomputable def box280 : List (Fin 29) := [2,5,9,15,18,24,27]
private noncomputable def box281 : List (Fin 29) := [2,4,9,18,20,22,28]
private noncomputable def box282 : List (Fin 29) := [2,4,14,18,20,23,26]
private noncomputable def box283 : List (Fin 29) := [3,4,9,15,18,24,27]
private noncomputable def box284 : List (Fin 29) := [4,6,9,14,17,20,26]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(116,box276),(232,box275),(29,box11),(174,box42),(29,box277),(29,box278),(58,box279),(29,box280),(29,box281),(29,box282),(58,box283),(29,box284)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask22 pos22 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos22 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq22 checked45
private noncomputable def box285 : List (Fin 29) := [1,3,5,13,15,22,28]
private noncomputable def pos46 := box285 :: pos44
private noncomputable def neg46 := box285 :: neg7
private noncomputable def mask46 := fullMask 1 box285 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box285 ||| a) eq44
private noncomputable def box286 : List (Fin 29) := [4,7,9,13,16,19,27]
private noncomputable def box287 : List (Fin 29) := [6,7,10,15,18,19,24]
private noncomputable def box288 : List (Fin 29) := [2,7,10,14,19,24,25]
private noncomputable def box289 : List (Fin 29) := [2,7,8,12,18,25,27]
private noncomputable def box290 : List (Fin 29) := [4,6,10,14,18,20,25]
private noncomputable def box291 : List (Fin 29) := [4,6,11,16,18,20,24]
private noncomputable def box292 : List (Fin 29) := [4,8,10,14,17,20,24]
private noncomputable def box293 : List (Fin 29) := [2,6,12,16,19,20,27]
private noncomputable def box294 : List (Fin 29) := [2,6,8,14,19,23,27]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(203,box11),(203,box285),(29,box286),(29,box287),(29,box288),(116,box289),(58,box290),(58,box291),(58,box292),(29,box293),(29,box294)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box295 : List (Fin 29) := [2,7,10,11,14,17,22]
private noncomputable def pos48 := box295 :: pos46
private noncomputable def neg48 := box295 :: neg7
private noncomputable def mask48 := fullMask 1 box295 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box295 ||| a) eq46
private noncomputable def box296 : List (Fin 29) := [1,6,14,18,20,24,26]
private noncomputable def box297 : List (Fin 29) := [1,4,13,16,23,25,27]
private noncomputable def box298 : List (Fin 29) := [1,4,14,16,21,24,28]
private noncomputable def box299 : List (Fin 29) := [4,5,12,13,19,20,26]
private noncomputable def box300 : List (Fin 29) := [1,5,15,18,19,24,27]
private noncomputable def box301 : List (Fin 29) := [1,5,12,15,20,26,27]
private noncomputable def box302 : List (Fin 29) := [3,4,9,13,19,24,27]
private noncomputable def box303 : List (Fin 29) := [3,4,9,16,20,23,26]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box296),(754,box295),(580,box42),(29,box11),(29,box297),(29,box298),(87,box299),(464,box300),(58,box301),(58,box302),(406,box303)] [] 609
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box304 : List (Fin 29) := [4,6,7,11,13,16,19]
private noncomputable def pos50 := box304 :: pos48
private noncomputable def neg50 := box304 :: neg7
private noncomputable def mask50 := fullMask 1 box304 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box304 ||| a) eq48
private noncomputable def box305 : List (Fin 29) := [2,5,9,15,19,24,26]
private noncomputable def box306 : List (Fin 29) := [1,3,13,20,22,24,28]
private noncomputable def box307 : List (Fin 29) := [1,3,10,18,21,26,28]
private noncomputable def box308 : List (Fin 29) := [1,3,15,19,22,25,27]
private noncomputable def box309 : List (Fin 29) := [1,8,9,16,20,24,27]
private noncomputable def box310 : List (Fin 29) := [2,8,14,15,18,23,24]
private noncomputable def box311 : List (Fin 29) := [1,8,9,15,18,24,28]
private noncomputable def box312 : List (Fin 29) := [3,5,10,14,18,23,25]
private noncomputable def box313 : List (Fin 29) := [2,5,10,15,18,22,27]
private noncomputable def box314 : List (Fin 29) := [2,5,9,15,17,24,27]
private noncomputable def box315 : List (Fin 29) := [2,5,9,14,18,23,27]
private noncomputable def box316 : List (Fin 29) := [2,5,10,15,23,24,25]
private noncomputable def box317 : List (Fin 29) := [2,8,10,13,20,23,25]
private noncomputable def box318 : List (Fin 29) := [2,3,10,15,19,25,28]
private noncomputable def box319 : List (Fin 29) := [1,3,14,18,20,25,28]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(87,box305),(319,box42),(1102,box304),(696,box11),(261,box306),(232,box307),(290,box308),(58,box309),(58,box310),(29,box311),(58,box312),(232,box313),(174,box314),(261,box315),(116,box316),(58,box317),(29,box318),(145,box319)] [] 1015
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box320 : List (Fin 29) := [3,5,10,11,14,18,22]
private noncomputable def pos52 := box320 :: pos50
private noncomputable def neg52 := box320 :: neg7
private noncomputable def mask52 : Nat := unionDigits% 29 1 1 mask16 [1,4,7,12,16,20,27] [0,2,5,8,19,26,28] [0,9,13,15,20,21,25] [1,7,11,13,16,19,23] [1,3,5,13,15,22,28] [2,7,10,11,14,17,22] [4,6,7,11,13,16,19] [3,5,10,11,14,18,22]
private theorem cached52 : fullMask 1 box320 ||| mask50 = mask52 := by decide +kernel
private theorem eq52 : fullUnion 1 pos52 = mask52 := (congrArg (fun a => fullMask 1 box320 ||| a) eq50).trans cached52
private noncomputable def box321 : List (Fin 29) := [1,6,12,14,19,25,27]
private noncomputable def box322 : List (Fin 29) := [2,4,13,16,19,23,26]
private noncomputable def box323 : List (Fin 29) := [1,7,9,17,20,24,27]
private noncomputable def box324 : List (Fin 29) := [2,8,10,14,16,20,28]
private noncomputable def box325 : List (Fin 29) := [2,7,12,14,17,20,27]
private noncomputable def box326 : List (Fin 29) := [1,7,9,15,17,25,28]
private noncomputable def box327 : List (Fin 29) := [1,8,12,15,19,24,26]
private noncomputable def box328 : List (Fin 29) := [1,9,14,15,17,23,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(29,box321),(522,box322),(551,box42),(696,box320),(58,box11),(464,box323),(29,box324),(58,box325),(29,box326),(29,box327),(58,box328)] [] 609
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box329 : List (Fin 29) := [1,5,8,11,18,23,24]
private noncomputable def pos54 := box329 :: pos52
private noncomputable def neg54 := box329 :: neg7
private noncomputable def mask54 := fullMask 1 box329 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box329 ||| a) eq52
private noncomputable def box330 : List (Fin 29) := [2,4,15,17,19,20,28]
private noncomputable def box331 : List (Fin 29) := [2,4,14,16,19,21,27]
private noncomputable def box332 : List (Fin 29) := [3,6,12,15,17,19,26]
private noncomputable def box333 : List (Fin 29) := [2,5,13,16,17,22,26]
private noncomputable def box334 : List (Fin 29) := [2,4,11,15,17,22,28]
private noncomputable def box335 : List (Fin 29) := [3,4,10,16,17,22,27]
private noncomputable def box336 : List (Fin 29) := [1,10,13,16,17,22,27]
private noncomputable def box337 : List (Fin 29) := [4,9,13,15,18,20,22]
private noncomputable def box338 : List (Fin 29) := [4,10,13,14,19,20,22]
private noncomputable def box339 : List (Fin 29) := [3,7,10,14,16,20,26]
private noncomputable def box340 : List (Fin 29) := [2,7,13,17,19,20,25]
private noncomputable def box341 : List (Fin 29) := [2,10,13,15,17,19,26]
private noncomputable def box342 : List (Fin 29) := [2,4,10,15,20,22,27]
private noncomputable def box343 : List (Fin 29) := [2,7,10,15,17,20,27]
private noncomputable def box344 : List (Fin 29) := [4,7,12,14,16,19,25]
private noncomputable def box345 : List (Fin 29) := [3,7,11,14,17,19,26]
private noncomputable def box346 : List (Fin 29) := [3,4,12,14,17,22,27]
private noncomputable def box347 : List (Fin 29) := [3,7,12,15,16,19,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29,box330),(145,box331),(58,box11),(551,box42),(580,box329),(58,box332),(29,box333),(29,box334),(29,box335),(29,box336),(29,box337),(29,box338),(174,box339),(29,box340),(29,box341),(203,box342),(116,box343),(29,box344),(145,box345),(87,box346),(116,box347)] [] 609
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box348 : List (Fin 29) := [2,4,11,14,17,20,23]
private noncomputable def pos56 := box348 :: pos54
private noncomputable def neg56 := box348 :: neg7
private noncomputable def mask56 := fullMask 1 box348 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box348 ||| a) eq54
private noncomputable def box349 : List (Fin 29) := [1,6,10,15,19,25,27]
private noncomputable def box350 : List (Fin 29) := [3,5,9,13,16,24,26]
private noncomputable def box351 : List (Fin 29) := [3,5,10,13,16,21,27]
private noncomputable def box352 : List (Fin 29) := [1,7,14,16,18,22,27]
private noncomputable def box353 : List (Fin 29) := [5,7,11,15,16,19,24]
private noncomputable def box354 : List (Fin 29) := [1,7,10,15,19,24,27]
private noncomputable def box355 : List (Fin 29) := [3,5,9,13,18,22,26]
private noncomputable def box356 : List (Fin 29) := [3,8,9,15,17,19,26]
private noncomputable def box357 : List (Fin 29) := [1,7,10,16,18,22,28]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(29,box349),(203,box348),(29,box11),(174,box42),(29,box350),(29,box351),(29,box352),(29,box353),(116,box354),(116,box355),(29,box356),(29,box357)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box358 : List (Fin 29) := [0,3,7,12,19,25,28]
private noncomputable def pos58 := box358 :: pos56
private noncomputable def neg58 := box358 :: neg7
private noncomputable def mask58 := fullMask 1 box358 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box358 ||| a) eq56
private noncomputable def box359 : List (Fin 29) := [2,6,9,13,18,23,26]
private noncomputable def box360 : List (Fin 29) := [1,5,13,17,18,24,27]
private noncomputable def box361 : List (Fin 29) := [2,6,9,16,17,22,26]
private noncomputable def box362 : List (Fin 29) := [5,9,10,14,16,20,23]
private noncomputable def box363 : List (Fin 29) := [4,7,11,14,16,20,24]
private noncomputable def box364 : List (Fin 29) := [4,6,11,13,17,21,24]
private noncomputable def box365 : List (Fin 29) := [5,8,9,14,17,21,23]
private noncomputable def box366 : List (Fin 29) := [1,8,12,15,20,22,26]
private noncomputable def box367 : List (Fin 29) := [1,6,11,16,20,22,27]
private noncomputable def box368 : List (Fin 29) := [2,5,10,15,18,21,27]
private noncomputable def box369 : List (Fin 29) := [2,5,11,15,18,22,26]
private noncomputable def box370 : List (Fin 29) := [4,8,10,14,15,21,24]
private noncomputable def box371 : List (Fin 29) := [1,4,15,17,20,23,27]
private noncomputable def box372 : List (Fin 29) := [1,8,14,16,18,22,26]
private noncomputable def box373 : List (Fin 29) := [1,6,12,16,18,23,27]
private noncomputable def box374 : List (Fin 29) := [1,5,11,17,20,23,27]
private noncomputable def box375 : List (Fin 29) := [4,9,10,13,15,21,24]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(609,box358),(203,box359),(29,box360),(174,box361),(58,box362),(116,box363),(87,box364),(58,box365),(58,box366),(116,box367),(87,box232),(87,box368),(58,box369),(261,box370),(29,box371),(116,box372),(29,box373),(232,box374),(116,box375)] [] 609
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box376 : List (Fin 29) := [1,4,9,14,17,22,27]
private noncomputable def pos60 := box376 :: pos58
private noncomputable def neg60 := box376 :: neg7
private noncomputable def mask60 := fullMask 1 box376 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box376 ||| a) eq58
private noncomputable def box377 : List (Fin 29) := [3,7,10,16,18,20,24]
private noncomputable def box378 : List (Fin 29) := [2,5,10,13,19,23,26]
private noncomputable def box379 : List (Fin 29) := [2,8,11,14,15,19,28]
private noncomputable def box380 : List (Fin 29) := [3,7,13,14,15,19,26]
private noncomputable def box381 : List (Fin 29) := [5,7,11,12,16,20,24]
private noncomputable def box382 : List (Fin 29) := [2,6,13,15,19,23,24]
private noncomputable def box383 : List (Fin 29) := [2,5,13,15,18,23,25]
private noncomputable def box384 : List (Fin 29) := [3,5,11,15,17,20,26]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(29,box11),(174,box42),(203,box376),(145,box377),(116,box378),(29,box379),(29,box380),(29,box381),(29,box382),(29,box383),(29,box384)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box385 : List (Fin 29) := [0,1,9,18,24,26,28]
private noncomputable def pos62 := box385 :: pos60
private noncomputable def neg62 := box385 :: neg7
private noncomputable def mask62 := fullMask 1 box385 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box385 ||| a) eq60
private noncomputable def box386 : List (Fin 29) := [4,10,12,14,15,21,22]
private noncomputable def box387 : List (Fin 29) := [5,8,12,13,14,21,23]
private noncomputable def box388 : List (Fin 29) := [2,5,11,13,20,23,25]
private noncomputable def box389 : List (Fin 29) := [2,5,7,15,19,22,27]
private noncomputable def box390 : List (Fin 29) := [2,6,11,13,17,20,27]
private noncomputable def box391 : List (Fin 29) := [2,6,12,15,17,21,25]
private noncomputable def box392 : List (Fin 29) := [3,7,12,13,16,19,25]
private noncomputable def box393 : List (Fin 29) := [3,8,13,15,16,20,23]
private noncomputable def box394 : List (Fin 29) := [3,7,11,12,16,20,25]
private noncomputable def box395 : List (Fin 29) := [4,8,10,14,17,19,23]
private noncomputable def box396 : List (Fin 29) := [3,4,8,14,17,23,27]
private noncomputable def box397 : List (Fin 29) := [5,8,11,14,16,19,22]
private noncomputable def box398 : List (Fin 29) := [4,5,8,14,17,22,25]
private noncomputable def box399 : List (Fin 29) := [3,6,8,12,15,21,27]
private noncomputable def box400 : List (Fin 29) := [4,6,10,14,17,21,23]
private noncomputable def box401 : List (Fin 29) := [2,4,11,13,21,22,27]
private noncomputable def box402 : List (Fin 29) := [3,5,10,13,17,22,25]
private noncomputable def box403 : List (Fin 29) := [4,8,10,13,16,20,23]
private noncomputable def box404 : List (Fin 29) := [2,5,12,14,19,22,25]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(3857,box385),(348,box386),(87,box387),(435,box388),(1769,box389),(609,box390),(493,box391),(319,box392),(29,box393),(1769,box394),(667,box395),(87,box396),(725,box397),(29,box398),(1218,box399),(1537,box400),(174,box401),(435,box402),(1015,box403),(377,box404)] [] 3857
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box405 : List (Fin 29) := [2,4,7,14,18,22,28]
private noncomputable def box406 : List (Fin 29) := [1,6,10,15,18,23,27]
private noncomputable def box407 : List (Fin 29) := [2,7,13,16,17,20,24]
private noncomputable def box408 : List (Fin 29) := [3,7,10,14,17,19,24]
private noncomputable def box409 : List (Fin 29) := [1,5,10,13,20,24,27]
private noncomputable def box410 : List (Fin 29) := [1,4,11,17,20,23,27]
private noncomputable def box411 : List (Fin 29) := [2,5,9,13,19,23,25]
private noncomputable def box412 : List (Fin 29) := [2,5,9,13,17,21,27]
private noncomputable def box413 : List (Fin 29) := [2,5,9,15,19,22,25]
private noncomputable def box414 : List (Fin 29) := [4,7,10,12,15,19,24]
private noncomputable def box415 : List (Fin 29) := [4,6,9,14,16,19,24]
private noncomputable def box416 : List (Fin 29) := [1,6,12,15,18,23,26]
private noncomputable def box417 : List (Fin 29) := [3,5,8,13,17,19,27]
private noncomputable def box418 : List (Fin 29) := [1,8,13,15,18,22,25]
private noncomputable def box419 : List (Fin 29) := [2,4,8,15,19,23,26]
private noncomputable def box420 : List (Fin 29) := [1,3,11,15,20,24,28]
private noncomputable def box421 : List (Fin 29) := [2,6,12,15,17,20,25]
private noncomputable def box422 : List (Fin 29) := [3,5,8,12,16,20,27]
private noncomputable def box423 : List (Fin 29) := [2,7,10,15,17,20,25]
private noncomputable def box424 : List (Fin 29) := [3,5,10,13,17,19,26]
private noncomputable def box425 : List (Fin 29) := [2,4,9,13,18,23,27]
private noncomputable def box426 : List (Fin 29) := [3,5,7,11,16,22,27]
private noncomputable def box427 : List (Fin 29) := [1,7,11,14,18,22,27]
private noncomputable def box428 : List (Fin 29) := [3,6,10,13,15,20,25]
private noncomputable def box429 : List (Fin 29) := [2,4,11,15,18,22,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(1160,box42),(986,box405),(87,box406),(87,box407),(783,box408),(638,box409),(377,box410),(1276,box11),(116,box411),(290,box412),(203,box413),(174,box414),(464,box415),(377,box416),(145,box417),(464,box418),(116,box419),(290,box420),(174,box421),(551,box422),(145,box423),(435,box424),(87,box425),(58,box426),(203,box427),(174,box428),(232,box429)] [] 2436
private theorem checked64 : leaf64.checkCount tally 6 376740 mask62 pos62 neg7 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq62 checked64
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg7 := SignCertificate.splitExcludes box385 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg7 := SignCertificate.splitExcludes box376 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg7 := SignCertificate.splitExcludes box358 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg7 := SignCertificate.splitExcludes box348 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg7 := SignCertificate.splitExcludes box329 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg7 := SignCertificate.splitExcludes box320 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg7 := SignCertificate.splitExcludes box304 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg7 := SignCertificate.splitExcludes box295 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg7 := SignCertificate.splitExcludes box285 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos22 neg7 := SignCertificate.splitExcludes box275 (by decide) ok46 ok45
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg7 := SignCertificate.splitExcludes box113 (by decide) ok44 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg7 := SignCertificate.splitExcludes box97 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg7 := SignCertificate.splitExcludes box87 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box79 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box70 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box62 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box53 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box43 (by decide) ok10 ok9
private noncomputable def box430 : List (Fin 29) := [1,4,7,12,15,20,27]
private noncomputable def pos65 := box430 :: pos7
private noncomputable def neg65 := box430 :: neg0
private noncomputable def mask65 := fullMask 1 box430 ||| mask7
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box430 ||| a) eq7
private noncomputable def box431 : List (Fin 29) := [5,7,11,15,18,19,25]
private noncomputable def box432 : List (Fin 29) := [3,6,10,16,17,23,25]
private noncomputable def box433 : List (Fin 29) := [3,6,11,16,19,23,24]
private noncomputable def box434 : List (Fin 29) := [3,6,10,13,19,23,25]
private noncomputable def box435 : List (Fin 29) := [3,10,13,15,18,19,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(406,box430),(203,box11),(29,box431),(29,box432),(29,box433),(116,box434),(29,box435)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask7 pos7 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos7 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq7 checked66
private noncomputable def box436 : List (Fin 29) := [2,5,7,12,14,19,24]
private noncomputable def pos67 := box436 :: pos65
private noncomputable def neg67 := box436 :: neg0
private noncomputable def mask67 := fullMask 1 box436 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box436 ||| a) eq65
private noncomputable def box437 : List (Fin 29) := [1,4,9,18,22,27,28]
private noncomputable def box438 : List (Fin 29) := [4,7,12,14,17,18,27]
private noncomputable def box439 : List (Fin 29) := [1,10,14,15,17,22,28]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(203,box11),(406,box436),(174,box437),(29,box438),(29,box439)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box440 : List (Fin 29) := [3,4,7,12,14,17,22]
private noncomputable def pos69 := box440 :: pos67
private noncomputable def neg69 := box440 :: neg0
private noncomputable def mask69 := fullMask 1 box440 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box440 ||| a) eq67
private noncomputable def box441 : List (Fin 29) := [2,7,8,13,20,25,27]
private noncomputable def box442 : List (Fin 29) := [1,6,10,15,19,25,28]
private noncomputable def box443 : List (Fin 29) := [1,6,10,17,19,24,28]
private noncomputable def box444 : List (Fin 29) := [2,8,12,15,17,20,27]
private noncomputable def box445 : List (Fin 29) := [2,5,10,13,20,24,27]
private noncomputable def box446 : List (Fin 29) := [2,5,8,18,20,24,27]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(29,box441),(232,box440),(145,box442),(58,box443),(203,box11),(29,box444),(58,box445),(87,box446)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box447 : List (Fin 29) := [1,4,6,10,13,20,28]
private noncomputable def pos71 := box447 :: pos69
private noncomputable def neg71 := box447 :: neg0
private noncomputable def mask71 : Nat := unionDigits% 29 1 1 seedMask [2,4,7,13,15,18,24] [1,5,6,8,13,19,27] [1,4,8,13,17,19,25] [0,6,8,12,21,25,28] [1,4,7,12,15,20,27] [2,5,7,12,14,19,24] [3,4,7,12,14,17,22] [1,4,6,10,13,20,28]
private theorem cached71 : fullMask 1 box447 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box447 ||| a) eq69).trans cached71
private noncomputable def box448 : List (Fin 29) := [2,6,11,14,17,22,27]
private noncomputable def box449 : List (Fin 29) := [3,5,8,15,18,23,27]
private noncomputable def box450 : List (Fin 29) := [3,8,11,15,17,19,26]
private noncomputable def box451 : List (Fin 29) := [3,5,7,17,19,24,27]
private noncomputable def box452 : List (Fin 29) := [5,7,12,16,18,19,24]
private noncomputable def box453 : List (Fin 29) := [2,8,12,14,18,22,25]
private noncomputable def box454 : List (Fin 29) := [3,5,11,16,19,22,25]
private noncomputable def box455 : List (Fin 29) := [2,7,13,15,17,24,25]
private noncomputable def box456 : List (Fin 29) := [2,7,11,15,19,22,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(29,box448),(203,box447),(203,box11),(87,box449),(29,box450),(58,box451),(29,box452),(87,box453),(29,box454),(29,box455),(58,box456)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box457 : List (Fin 29) := [0,8,14,18,20,21,24]
private noncomputable def pos73 := box457 :: pos71
private noncomputable def neg73 := box457 :: neg0
private noncomputable def mask73 := fullMask 1 box457 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box457 ||| a) eq71
private noncomputable def box458 : List (Fin 29) := [1,6,9,11,15,19,23]
private noncomputable def pos74 := box458 :: pos71
private noncomputable def neg74 := box458 :: neg73
private noncomputable def mask74 := fullMask 1 box458 ||| mask71
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box458 ||| a) eq71
private noncomputable def box459 : List (Fin 29) := [3,5,10,13,16,22,28]
private noncomputable def box460 : List (Fin 29) := [3,5,10,13,18,22,27]
private noncomputable def box461 : List (Fin 29) := [3,5,11,13,18,21,27]
private noncomputable def box462 : List (Fin 29) := [4,5,11,13,17,22,26]
private noncomputable def box463 : List (Fin 29) := [2,4,7,17,20,26,28]
private noncomputable def box464 : List (Fin 29) := [2,4,7,15,22,26,28]
private noncomputable def box465 : List (Fin 29) := [3,5,7,14,21,24,27]
private noncomputable def box466 : List (Fin 29) := [4,5,8,13,17,24,27]
private noncomputable def box467 : List (Fin 29) := [2,4,12,14,17,25,28]
private noncomputable def box468 : List (Fin 29) := [3,5,8,12,16,27,28]
private noncomputable def box469 : List (Fin 29) := [3,7,8,13,17,22,27]
private noncomputable def box470 : List (Fin 29) := [3,4,7,12,25,26,28]
private noncomputable def box471 : List (Fin 29) := [2,5,11,13,18,24,27]
private noncomputable def box472 : List (Fin 29) := [3,5,9,13,17,24,27]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(29,box459),(58,box460),(29,box461),(29,box462),(116,box11),(290,box457),(464,box458),(58,box463),(174,box464),(29,box465),(29,box466),(87,box467),(29,box468),(58,box469),(29,box470),(29,box471),(145,box472)] [] 406
private theorem checked75 : leaf75.checkCount tally 6 376740 mask71 pos71 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos71 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq71 checked75
private noncomputable def box473 : List (Fin 29) := [1,3,5,13,15,23,28]
private noncomputable def pos76 := box473 :: pos74
private noncomputable def neg76 := box473 :: neg73
private noncomputable def mask76 := fullMask 1 box473 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box473 ||| a) eq74
private noncomputable def box474 : List (Fin 29) := [2,6,10,15,17,22,27]
private noncomputable def box475 : List (Fin 29) := [2,6,10,14,19,23,26]
private noncomputable def box476 : List (Fin 29) := [4,7,9,12,17,20,27]
private noncomputable def box477 : List (Fin 29) := [4,7,11,12,17,20,26]
private noncomputable def box478 : List (Fin 29) := [4,7,11,16,17,19,25]
private noncomputable def box479 : List (Fin 29) := [2,6,8,12,22,25,27]
private noncomputable def box480 : List (Fin 29) := [4,7,9,12,18,22,25]
private noncomputable def box481 : List (Fin 29) := [5,8,10,12,18,19,26]
private noncomputable def box482 : List (Fin 29) := [2,5,10,12,19,26,27]
private noncomputable def box483 : List (Fin 29) := [2,7,10,13,17,22,27]
private noncomputable def box484 : List (Fin 29) := [4,6,9,11,17,22,27]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(58,box474),(58,box475),(203,box473),(87,box11),(145,box457),(29,box476),(29,box477),(58,box478),(29,box479),(58,box480),(29,box481),(29,box482),(29,box483),(29,box484)] [(29,box3)] 203
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box485 : List (Fin 29) := [3,5,7,10,12,16,27]
private noncomputable def pos78 := box485 :: pos76
private noncomputable def neg78 := box485 :: neg73
private noncomputable def mask78 := fullMask 1 box485 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box485 ||| a) eq76
private noncomputable def box486 : List (Fin 29) := [2,6,9,17,18,23,26]
private noncomputable def box487 : List (Fin 29) := [1,4,9,17,22,26,28]
private noncomputable def box488 : List (Fin 29) := [1,4,11,16,22,25,28]
private noncomputable def box489 : List (Fin 29) := [1,4,12,15,22,25,28]
private noncomputable def box490 : List (Fin 29) := [1,6,13,15,19,23,28]
private noncomputable def box491 : List (Fin 29) := [2,6,11,15,19,23,25]
private noncomputable def box492 : List (Fin 29) := [1,4,13,17,20,25,28]
private noncomputable def box493 : List (Fin 29) := [2,6,11,13,20,22,26]
private noncomputable def box494 : List (Fin 29) := [2,4,13,15,21,24,26]
private noncomputable def box495 : List (Fin 29) := [2,4,9,14,19,24,28]
private noncomputable def box496 : List (Fin 29) := [2,6,12,14,19,24,25]
private noncomputable def box497 : List (Fin 29) := [2,9,12,13,18,22,25]
private noncomputable def box498 : List (Fin 29) := [1,8,13,15,19,24,26]
private noncomputable def box499 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(58,box486),(522,box457),(174,box11),(696,box485),(232,box487),(29,box488),(58,box489),(116,box490),(261,box491),(116,box492),(58,box493),(29,box494),(58,box495),(29,box496),(29,box497),(58,box498),(87,box499)] [(87,box1)] 609
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box500 : List (Fin 29) := [1,3,5,10,19,25,28]
private noncomputable def pos80 := box500 :: pos78
private noncomputable def neg80 := box500 :: neg73
private noncomputable def mask80 := fullMask 1 box500 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box500 ||| a) eq78
private noncomputable def box501 : List (Fin 29) := [4,7,13,15,16,22,23]
private noncomputable def box502 : List (Fin 29) := [2,7,9,13,17,23,27]
private noncomputable def box503 : List (Fin 29) := [2,7,8,15,17,24,27]
private noncomputable def box504 : List (Fin 29) := [4,6,11,14,15,20,27]
private noncomputable def box505 : List (Fin 29) := [5,8,12,14,16,17,27]
private noncomputable def box506 : List (Fin 29) := [6,9,12,14,16,18,24]
private noncomputable def box507 : List (Fin 29) := [2,7,12,15,16,22,26]
private noncomputable def box508 : List (Fin 29) := [2,7,11,13,16,22,27]
private noncomputable def box509 : List (Fin 29) := [4,6,11,13,17,23,24]
private noncomputable def box510 : List (Fin 29) := [4,7,11,13,17,18,27]
private noncomputable def box511 : List (Fin 29) := [2,6,11,13,17,22,27]
private noncomputable def box512 : List (Fin 29) := [6,8,12,13,15,18,26]
private noncomputable def box513 : List (Fin 29) := [4,8,11,15,17,20,23]
private noncomputable def box514 : List (Fin 29) := [4,7,9,12,15,23,26]
private noncomputable def box515 : List (Fin 29) := [4,6,9,12,16,23,26]
private noncomputable def box516 : List (Fin 29) := [4,7,11,14,17,20,24]
private noncomputable def box517 : List (Fin 29) := [4,9,13,15,16,17,27]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(696,box11),(4379,box457),(5075,box500),(493,box501),(435,box502),(58,box503),(174,box504),(319,box505),(377,box506),(1218,box507),(377,box508),(29,box509),(290,box510),(2987,box511),(29,box512),(290,box513),(1972,box514),(1160,box515),(232,box516),(435,box517)] [] 5075
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box518 : List (Fin 29) := [0,1,7,13,23,27,28]
private noncomputable def pos82 := box518 :: pos80
private noncomputable def neg82 := box518 :: neg73
private noncomputable def mask82 := fullMask 1 box518 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box518 ||| a) eq80
private noncomputable def box519 : List (Fin 29) := [2,5,11,14,17,21,28]
private noncomputable def box520 : List (Fin 29) := [2,5,11,13,19,24,26]
private noncomputable def box521 : List (Fin 29) := [3,6,10,12,18,21,26]
private noncomputable def box522 : List (Fin 29) := [3,8,12,15,18,20,23]
private noncomputable def box523 : List (Fin 29) := [4,6,9,15,17,22,24]
private noncomputable def box524 : List (Fin 29) := [4,6,11,14,18,19,25]
private noncomputable def box525 : List (Fin 29) := [4,6,11,15,17,19,25]
private noncomputable def box526 : List (Fin 29) := [2,5,12,15,20,21,26]
private noncomputable def box527 : List (Fin 29) := [2,5,12,17,19,22,25]
private noncomputable def box528 : List (Fin 29) := [4,8,10,12,16,20,25]
private noncomputable def box529 : List (Fin 29) := [2,8,11,15,19,20,25]
private noncomputable def box530 : List (Fin 29) := [3,6,9,12,16,22,27]
private noncomputable def box531 : List (Fin 29) := [3,5,11,14,17,21,26]
private noncomputable def box532 : List (Fin 29) := [3,8,9,12,16,22,26]
private noncomputable def box533 : List (Fin 29) := [3,9,12,14,16,20,24]
private noncomputable def box534 : List (Fin 29) := [3,9,11,15,16,20,24]
private noncomputable def box535 : List (Fin 29) := [5,6,9,12,16,21,26]
private noncomputable def box536 : List (Fin 29) := [4,6,10,12,16,21,26]
private noncomputable def box537 : List (Fin 29) := [2,5,10,15,18,23,26]
private noncomputable def box538 : List (Fin 29) := [2,5,9,16,19,23,26]
private noncomputable def box539 : List (Fin 29) := [2,6,10,16,18,21,26]
private noncomputable def box540 : List (Fin 29) := [5,6,10,14,16,19,26]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(174,box519),(290,box520),(2436,box518),(551,box521),(29,box522),(928,box523),(203,box524),(232,box525),(29,box526),(783,box527),(1131,box457),(957,box528),(435,box529),(667,box530),(609,box531),(58,box532),(29,box533),(493,box534),(58,box535),(116,box536),(290,box537),(203,box538),(232,box539),(290,box540)] [(174,box42),(667,box1),(290,box3)] 2436
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box541 : List (Fin 29) := [1,2,7,10,17,27,28]
private noncomputable def pos84 := box541 :: pos82
private noncomputable def neg84 := box541 :: neg73
private noncomputable def mask84 := fullMask 1 box541 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box541 ||| a) eq82
private noncomputable def box542 : List (Fin 29) := [4,5,11,13,15,24,26]
private noncomputable def box543 : List (Fin 29) := [3,7,10,12,15,23,26]
private noncomputable def box544 : List (Fin 29) := [3,5,11,15,18,20,26]
private noncomputable def box545 : List (Fin 29) := [4,6,10,13,15,23,25]
private noncomputable def box546 : List (Fin 29) := [4,9,13,14,16,19,23]
private noncomputable def box547 : List (Fin 29) := [4,6,13,15,16,19,25]
private noncomputable def box548 : List (Fin 29) := [5,8,9,13,16,21,24]
private noncomputable def box549 : List (Fin 29) := [3,8,11,13,16,22,24]
private noncomputable def box550 : List (Fin 29) := [3,6,9,12,19,23,25]
private noncomputable def box551 : List (Fin 29) := [4,6,9,12,16,22,26]
private noncomputable def box552 : List (Fin 29) := [4,5,9,12,18,22,26]
private noncomputable def box553 : List (Fin 29) := [5,6,12,15,16,22,23]
private noncomputable def box554 : List (Fin 29) := [3,5,11,14,16,22,26]
private noncomputable def box555 : List (Fin 29) := [3,5,12,13,18,22,25]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(29,box542),(609,box541),(29,box543),(87,box11),(87,box544),(522,box457),(203,box545),(87,box546),(87,box547),(29,box548),(29,box549),(174,box550),(116,box551),(116,box552),(29,box553),(145,box554),(145,box555)] [] 609
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box556 : List (Fin 29) := [1,3,10,13,14,22,27]
private noncomputable def pos86 := box556 :: pos84
private noncomputable def neg86 := box556 :: neg73
private noncomputable def mask86 := fullMask 1 box556 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box556 ||| a) eq84
private noncomputable def box557 : List (Fin 29) := [2,5,8,16,19,25,26]
private noncomputable def box558 : List (Fin 29) := [2,5,9,16,18,23,26]
private noncomputable def box559 : List (Fin 29) := [4,6,9,12,18,20,26]
private noncomputable def box560 : List (Fin 29) := [4,6,11,14,17,19,25]
private noncomputable def box561 : List (Fin 29) := [2,6,11,16,17,19,28]
private noncomputable def box562 : List (Fin 29) := [4,7,10,12,16,19,26]
private noncomputable def box563 : List (Fin 29) := [2,6,7,15,17,25,28]
private noncomputable def box564 : List (Fin 29) := [4,6,10,11,17,23,25]
private noncomputable def box565 : List (Fin 29) := [2,6,9,12,17,22,28]
private noncomputable def box566 : List (Fin 29) := [2,6,9,11,17,24,28]
private noncomputable def box567 : List (Fin 29) := [5,6,8,12,17,24,25]
private noncomputable def box568 : List (Fin 29) := [4,5,7,12,19,22,28]
private noncomputable def box569 : List (Fin 29) := [4,7,9,12,18,20,25]
private noncomputable def box570 : List (Fin 29) := [2,5,11,15,19,23,25]
private noncomputable def box571 : List (Fin 29) := [4,5,11,16,17,20,25]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(319,box557),(261,box558),(1073,box457),(1624,box556),(232,box559),(116,box560),(87,box561),(261,box562),(522,box563),(551,box11),(58,box564),(58,box565),(319,box566),(232,box567),(638,box568),(203,box569),(58,box570),(116,box571)] [] 1624
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box572 : List (Fin 29) := [3,4,7,9,13,23,26]
private noncomputable def pos88 := box572 :: pos86
private noncomputable def neg88 := box572 :: neg73
private noncomputable def mask88 : Nat := unionDigits% 29 1 1 mask71 [1,6,9,11,15,19,23] [1,3,5,13,15,23,28] [3,5,7,10,12,16,27] [1,3,5,10,19,25,28] [0,1,7,13,23,27,28] [1,2,7,10,17,27,28] [1,3,10,13,14,22,27] [3,4,7,9,13,23,26]
private theorem cached88 : fullMask 1 box572 ||| mask86 = mask88 := by decide +kernel
private theorem eq88 : fullUnion 1 pos88 = mask88 := (congrArg (fun a => fullMask 1 box572 ||| a) eq86).trans cached88
private noncomputable def box573 : List (Fin 29) := [1,6,12,16,18,22,28]
private noncomputable def box574 : List (Fin 29) := [2,9,12,16,17,19,25]
private noncomputable def box575 : List (Fin 29) := [1,10,11,15,17,22,27]
private noncomputable def box576 : List (Fin 29) := [1,9,11,16,17,22,27]
private noncomputable def box577 : List (Fin 29) := [2,8,11,15,16,19,27]
private noncomputable def box578 : List (Fin 29) := [2,5,11,12,17,25,27]
private noncomputable def box579 : List (Fin 29) := [2,6,10,15,19,21,25]
private noncomputable def box580 : List (Fin 29) := [1,6,11,15,17,25,28]
private noncomputable def box581 : List (Fin 29) := [2,6,11,14,16,20,28]
private noncomputable def box582 : List (Fin 29) := [2,5,10,14,16,22,28]
private noncomputable def box583 : List (Fin 29) := [1,5,11,17,19,25,27]
private noncomputable def box584 : List (Fin 29) := [5,6,11,12,15,19,27]
private noncomputable def box585 : List (Fin 29) := [2,6,10,12,17,21,28]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(406,box573),(1218,box572),(29,box11),(1189,box457),(145,box574),(58,box575),(116,box576),(29,box577),(377,box578),(58,box579),(203,box580),(29,box581),(464,box582),(203,box583),(232,box349),(174,box584),(116,box585)] [] 1218
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box586 : List (Fin 29) := [3,6,9,12,13,17,22]
private noncomputable def pos90 := box586 :: pos88
private noncomputable def neg90 := box586 :: neg73
private noncomputable def mask90 := fullMask 1 box586 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box586 ||| a) eq88
private noncomputable def box587 : List (Fin 29) := [2,4,11,16,18,24,26]
private noncomputable def box588 : List (Fin 29) := [1,5,10,15,18,25,28]
private noncomputable def box589 : List (Fin 29) := [2,4,7,15,19,26,28]
private noncomputable def box590 : List (Fin 29) := [1,5,11,15,20,24,27]
private noncomputable def box591 : List (Fin 29) := [1,5,8,16,23,26,27]
private noncomputable def box592 : List (Fin 29) := [1,7,10,13,19,25,27]
private noncomputable def box593 : List (Fin 29) := [2,7,10,11,16,25,27]
private noncomputable def box594 : List (Fin 29) := [1,4,10,16,23,25,27]
private noncomputable def box595 : List (Fin 29) := [2,4,7,16,22,25,27]
private noncomputable def box596 : List (Fin 29) := [3,5,8,11,19,22,28]
private noncomputable def box597 : List (Fin 29) := [4,5,8,11,17,24,27]
private noncomputable def box598 : List (Fin 29) := [2,5,10,11,19,23,28]
private noncomputable def box599 : List (Fin 29) := [2,5,8,11,20,24,28]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(58,box587),(870,box586),(232,box11),(580,box457),(290,box588),(377,box589),(203,box590),(145,box591),(116,box592),(58,box593),(58,box594),(203,box595),(29,box596),(29,box597),(87,box598),(29,box599)] [] 812
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box600 : List (Fin 29) := [0,9,11,14,16,21,25]
private noncomputable def pos92 := box600 :: pos90
private noncomputable def neg92 := box600 :: neg73
private noncomputable def mask92 := fullMask 1 box600 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box600 ||| a) eq90
private noncomputable def box601 : List (Fin 29) := [3,5,10,13,17,20,27]
private noncomputable def box602 : List (Fin 29) := [2,5,8,12,18,23,28]
private noncomputable def box603 : List (Fin 29) := [3,6,10,15,18,20,24]
private noncomputable def box604 : List (Fin 29) := [4,6,7,12,18,23,26]
private noncomputable def box605 : List (Fin 29) := [1,5,10,18,20,24,26]
private noncomputable def box606 : List (Fin 29) := [3,5,7,12,18,23,28]
private noncomputable def box607 : List (Fin 29) := [1,4,12,15,19,24,28]
private noncomputable def box608 : List (Fin 29) := [3,6,8,13,17,22,26]
private noncomputable def box609 : List (Fin 29) := [2,6,8,13,19,23,26]
private noncomputable def box610 : List (Fin 29) := [1,7,10,14,19,22,27]
private noncomputable def box611 : List (Fin 29) := [2,4,10,15,18,22,27]
private noncomputable def box612 : List (Fin 29) := [2,5,7,15,19,24,27]
private noncomputable def box613 : List (Fin 29) := [2,4,8,15,19,22,28]
private noncomputable def box614 : List (Fin 29) := [2,5,7,13,20,23,28]
private noncomputable def box615 : List (Fin 29) := [1,4,12,17,20,24,27]
private noncomputable def box616 : List (Fin 29) := [1,4,10,16,20,24,28]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(203,box600),(29,box601),(29,box602),(29,box603),(29,box604),(29,box605),(58,box606),(29,box607),(87,box608),(58,box609),(58,box610),(29,box611),(29,box612),(29,box613),(29,box614),(58,box615),(29,box616)] [] 203
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box617 : List (Fin 29) := [2,3,5,12,16,26,28]
private noncomputable def pos94 := box617 :: pos92
private noncomputable def neg94 := box617 :: neg73
private noncomputable def mask94 := fullMask 1 box617 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box617 ||| a) eq92
private noncomputable def box618 : List (Fin 29) := [1,8,11,13,17,23,27]
private noncomputable def box619 : List (Fin 29) := [4,7,9,14,17,19,24]
private noncomputable def box620 : List (Fin 29) := [1,6,10,14,19,23,27]
private noncomputable def box621 : List (Fin 29) := [1,7,10,14,18,22,27]
private noncomputable def box622 : List (Fin 29) := [1,6,11,14,19,22,27]
private noncomputable def box623 : List (Fin 29) := [2,7,10,13,17,22,25]
private noncomputable def box624 : List (Fin 29) := [1,4,10,15,19,25,28]
private noncomputable def box625 : List (Fin 29) := [4,7,10,11,15,22,25]
private noncomputable def box626 : List (Fin 29) := [4,7,11,13,17,19,23]
private noncomputable def box627 : List (Fin 29) := [5,6,9,13,17,22,23]
private noncomputable def box628 : List (Fin 29) := [1,6,9,15,18,25,27]
private noncomputable def box629 : List (Fin 29) := [4,6,9,13,16,20,25]
private noncomputable def box630 : List (Fin 29) := [1,7,9,13,19,25,27]
private noncomputable def box631 : List (Fin 29) := [3,6,9,13,17,21,25]
private noncomputable def box632 : List (Fin 29) := [2,6,9,12,17,22,27]
private noncomputable def box633 : List (Fin 29) := [4,6,9,12,17,22,24]
private noncomputable def box634 : List (Fin 29) := [1,8,9,13,19,22,28]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(203,box11),(203,box618),(1276,box617),(87,box619),(1218,box457),(551,box620),(116,box621),(87,box622),(58,box623),(87,box624),(609,box625),(319,box626),(145,box627),(87,box628),(203,box629),(232,box630),(145,box631),(87,box632),(116,box633),(58,box634)] [] 1421
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box635 : List (Fin 29) := [1,5,8,12,17,24,27]
private noncomputable def pos96 := box635 :: pos94
private noncomputable def neg96 := box635 :: neg73
private noncomputable def mask96 := fullMask 1 box635 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box635 ||| a) eq94
private noncomputable def box636 : List (Fin 29) := [4,6,7,14,16,20,27]
private noncomputable def box637 : List (Fin 29) := [3,4,10,15,17,21,26]
private noncomputable def box638 : List (Fin 29) := [2,6,10,12,18,22,25]
private noncomputable def box639 : List (Fin 29) := [1,7,10,13,16,23,28]
private noncomputable def box640 : List (Fin 29) := [3,6,7,13,16,23,27]
private noncomputable def box641 : List (Fin 29) := [3,5,7,13,16,23,28]
private noncomputable def box642 : List (Fin 29) := [3,6,10,13,16,19,26]
private noncomputable def box643 : List (Fin 29) := [2,4,7,14,20,25,27]
private noncomputable def box644 : List (Fin 29) := [2,5,7,13,19,22,28]
private noncomputable def box645 : List (Fin 29) := [2,4,7,13,19,25,28]
private noncomputable def box646 : List (Fin 29) := [4,6,10,14,16,20,23]
private noncomputable def box647 : List (Fin 29) := [3,7,12,13,16,20,23]
private noncomputable def box648 : List (Fin 29) := [2,4,11,14,18,20,28]
private noncomputable def box649 : List (Fin 29) := [1,4,11,15,20,22,28]
private noncomputable def box650 : List (Fin 29) := [3,7,10,11,15,19,28]
private noncomputable def box651 : List (Fin 29) := [3,6,9,13,15,19,28]
private noncomputable def box652 : List (Fin 29) := [1,4,12,14,19,23,28]
private noncomputable def box653 : List (Fin 29) := [3,6,10,15,16,19,25]
private noncomputable def box654 : List (Fin 29) := [3,7,11,14,15,19,25]
private noncomputable def box655 : List (Fin 29) := [3,6,7,13,18,22,26]
private noncomputable def box656 : List (Fin 29) := [3,4,9,14,20,22,25]
private noncomputable def box657 : List (Fin 29) := [2,4,10,15,18,22,26]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(522,box636),(8323,box457),(870,box637),(4959,box638),(13688,box635),(1479,box639),(2465,box640),(1740,box641),(2523,box642),(10759,box11),(2407,box643),(3654,box644),(2552,box645),(2204,box646),(87,box647),(870,box648),(3567,box649),(580,box650),(4292,box651),(348,box652),(1827,box653),(3306,box654),(290,box655),(1102,box656),(4640,box657)] [] 19082
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box658 : List (Fin 29) := [0,7,15,18,19,24,28]
private noncomputable def box659 : List (Fin 29) := [3,7,10,11,13,21,27]
private noncomputable def box660 : List (Fin 29) := [1,6,7,14,21,23,28]
private noncomputable def box661 : List (Fin 29) := [2,4,10,14,18,22,25]
private noncomputable def box662 : List (Fin 29) := [3,4,7,15,19,24,25]
private noncomputable def box663 : List (Fin 29) := [0,3,12,18,24,26,28]
private noncomputable def box664 : List (Fin 29) := [2,4,8,13,19,21,28]
private noncomputable def box665 : List (Fin 29) := [3,6,8,13,17,21,24]
private noncomputable def box666 : List (Fin 29) := [2,5,8,14,17,21,27]
private noncomputable def box667 : List (Fin 29) := [2,5,8,13,19,22,26]
private noncomputable def box668 : List (Fin 29) := [1,5,10,15,19,22,27]
private noncomputable def box669 : List (Fin 29) := [1,6,11,14,17,22,27]
private noncomputable def box670 : List (Fin 29) := [1,7,11,13,17,22,27]
private noncomputable def box671 : List (Fin 29) := [3,7,8,10,16,19,28]
private noncomputable def box672 : List (Fin 29) := [4,7,8,11,16,20,24]
private noncomputable def box673 : List (Fin 29) := [2,6,8,12,17,20,28]
private noncomputable def box674 : List (Fin 29) := [4,7,10,12,15,18,23]
private noncomputable def box675 : List (Fin 29) := [4,6,8,12,15,20,25]
private noncomputable def box676 : List (Fin 29) := [3,7,9,12,16,19,25]
private noncomputable def box677 : List (Fin 29) := [3,5,9,13,16,20,26]
private noncomputable def box678 : List (Fin 29) := [2,5,7,13,17,23,28]
private noncomputable def box679 : List (Fin 29) := [1,6,9,13,18,23,28]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(7424,box658),(5452,box659),(6670,box660),(30769,box661),(6554,box662),(17255,box663),(10498,box664),(8294,box665),(2610,box666),(29,box667),(34858,box668),(21170,box669),(11832,box670),(36540,box11),(667,box671),(725,box672),(15689,box673),(4379,box674),(22707,box675),(14703,box457),(15892,box676),(22098,box677),(16327,box678),(1392,box679)] [] 75922
private theorem checked98 : leaf98.checkCount tally 6 376740 mask96 pos96 neg73 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq96 checked98
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg73 := SignCertificate.splitExcludes box635 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg73 := SignCertificate.splitExcludes box617 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg73 := SignCertificate.splitExcludes box600 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg73 := SignCertificate.splitExcludes box586 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg73 := SignCertificate.splitExcludes box572 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg73 := SignCertificate.splitExcludes box556 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg73 := SignCertificate.splitExcludes box541 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg73 := SignCertificate.splitExcludes box518 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg73 := SignCertificate.splitExcludes box500 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg73 := SignCertificate.splitExcludes box485 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg73 := SignCertificate.splitExcludes box473 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.splitExcludes box458 (by decide) ok76 ok75
private noncomputable def box680 : List (Fin 29) := [3,6,8,12,13,15,19]
private noncomputable def pos99 := box680 :: pos73
private noncomputable def neg99 := box680 :: neg0
private noncomputable def mask99 := fullMask 1 box680 ||| mask73
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box680 ||| a) eq73
private noncomputable def box681 : List (Fin 29) := [1,7,10,13,22,25,27]
private noncomputable def box682 : List (Fin 29) := [2,4,7,16,21,25,28]
private noncomputable def box683 : List (Fin 29) := [2,5,7,18,22,24,27]
private noncomputable def box684 : List (Fin 29) := [2,5,7,15,20,24,28]
private noncomputable def box685 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box686 : List (Fin 29) := [2,4,9,16,20,24,27]
private noncomputable def box687 : List (Fin 29) := [1,5,11,17,20,25,27]
private noncomputable def box688 : List (Fin 29) := [1,4,9,18,22,25,28]
private noncomputable def box689 : List (Fin 29) := [1,4,13,18,20,24,28]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(29,box681),(232,box680),(203,box11),(29,box682),(58,box683),(58,box684),(29,box685),(29,box686),(58,box687),(87,box688),(29,box689)] [] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask73 pos73 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos73 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq73 checked100
private noncomputable def box690 : List (Fin 29) := [1,5,10,12,15,19,24]
private noncomputable def pos101 := box690 :: pos99
private noncomputable def neg101 := box690 :: neg0
private noncomputable def mask101 := fullMask 1 box690 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box690 ||| a) eq99
private noncomputable def box691 : List (Fin 29) := [2,6,7,14,18,25,28]
private noncomputable def box692 : List (Fin 29) := [2,6,7,13,20,24,28]
private noncomputable def box693 : List (Fin 29) := [2,4,8,13,19,26,28]
private noncomputable def box694 : List (Fin 29) := [3,4,10,16,18,22,27]
private noncomputable def box695 : List (Fin 29) := [3,4,8,16,19,22,28]
private noncomputable def box696 : List (Fin 29) := [3,4,8,14,17,25,28]
private noncomputable def box697 : List (Fin 29) := [4,6,7,13,17,22,28]
private noncomputable def box698 : List (Fin 29) := [3,6,8,14,18,21,27]
private noncomputable def box699 : List (Fin 29) := [4,6,8,14,18,20,27]
private noncomputable def box700 : List (Fin 29) := [2,7,8,16,18,22,27]
private noncomputable def box701 : List (Fin 29) := [3,4,7,14,20,24,28]
private noncomputable def box702 : List (Fin 29) := [2,4,7,17,21,24,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(58,box691),(29,box692),(58,box693),(406,box11),(58,box694),(522,box690),(29,box695),(29,box696),(29,box697),(145,box698),(29,box699),(116,box700),(145,box701),(29,box702)] [] 406
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box703 : List (Fin 29) := [2,4,6,8,13,19,28]
private noncomputable def pos103 := box703 :: pos101
private noncomputable def neg103 := box703 :: neg0
private noncomputable def mask103 := fullMask 1 box703 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box703 ||| a) eq101
private noncomputable def box704 : List (Fin 29) := [3,5,11,15,18,22,25]
private noncomputable def box705 : List (Fin 29) := [3,10,12,14,17,20,24]
private noncomputable def box706 : List (Fin 29) := [3,7,11,15,17,20,25]
private noncomputable def box707 : List (Fin 29) := [1,7,12,15,18,24,27]
private noncomputable def box708 : List (Fin 29) := [1,7,10,16,20,23,27]
private noncomputable def box709 : List (Fin 29) := [1,5,12,16,20,25,27]
private noncomputable def box710 : List (Fin 29) := [1,7,14,18,21,24,25]
private noncomputable def box711 : List (Fin 29) := [1,9,14,18,21,22,25]
private noncomputable def box712 : List (Fin 29) := [5,7,9,14,15,22,25]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(87,box704),(261,box703),(261,box11),(29,box705),(29,box706),(58,box707),(58,box708),(29,box709),(29,box710),(29,box711),(29,box712)] [(58,box42)] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box713 : List (Fin 29) := [1,4,6,13,18,22,25]
private noncomputable def pos105 := box713 :: pos103
private noncomputable def neg105 := box713 :: neg0
private noncomputable def mask105 := fullMask 1 box713 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box713 ||| a) eq103
private noncomputable def box714 : List (Fin 29) := [3,5,9,14,18,20,28]
private noncomputable def box715 : List (Fin 29) := [3,8,10,14,17,22,24]
private noncomputable def box716 : List (Fin 29) := [3,5,10,12,15,24,28]
private noncomputable def box717 : List (Fin 29) := [4,7,8,12,17,20,28]
private noncomputable def box718 : List (Fin 29) := [3,7,11,12,17,19,28]
private noncomputable def box719 : List (Fin 29) := [3,8,10,14,15,20,27]
private noncomputable def box720 : List (Fin 29) := [2,8,11,14,17,20,27]
private noncomputable def box721 : List (Fin 29) := [2,8,9,15,17,20,28]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(29,box714),(203,box11),(319,box713),(29,box715),(29,box716),(29,box717),(58,box718),(58,box719),(29,box720),(58,box721)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box722 : List (Fin 29) := [1,2,5,10,15,27,28]
private noncomputable def pos107 := box722 :: pos105
private noncomputable def neg107 := box722 :: neg0
private noncomputable def mask107 := fullMask 1 box722 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box722 ||| a) eq105
private noncomputable def box723 : List (Fin 29) := [1,6,13,18,19,21,28]
private noncomputable def box724 : List (Fin 29) := [4,7,8,14,20,22,24]
private noncomputable def box725 : List (Fin 29) := [2,4,11,16,20,22,27]
private noncomputable def box726 : List (Fin 29) := [3,7,9,12,19,22,25]
private noncomputable def box727 : List (Fin 29) := [4,8,12,13,17,19,24]
private noncomputable def box728 : List (Fin 29) := [3,6,13,15,19,20,24]
private noncomputable def box729 : List (Fin 29) := [5,8,12,14,17,20,22]
private noncomputable def box730 : List (Fin 29) := [3,7,12,14,18,19,25]
private noncomputable def box731 : List (Fin 29) := [4,7,8,13,18,22,25]
private noncomputable def box732 : List (Fin 29) := [3,6,8,15,18,24,25]
private noncomputable def box733 : List (Fin 29) := [3,7,8,15,18,22,25]
private noncomputable def box734 : List (Fin 29) := [4,6,8,14,18,22,25]
private noncomputable def box735 : List (Fin 29) := [4,6,12,14,17,20,24]
private noncomputable def box736 : List (Fin 29) := [3,6,11,14,18,22,24]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box723),(290,box724),(29,box725),(2030,box11),(145,box726),(2001,box722),(261,box727),(957,box728),(290,box729),(696,box730),(783,box731),(29,box732),(116,box733),(261,box734),(406,box735),(87,box736)] [] 2030
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box737 : List (Fin 29) := [3,5,7,10,13,17,25]
private noncomputable def pos109 := box737 :: pos107
private noncomputable def neg109 := box737 :: neg0
private noncomputable def mask109 := fullMask 1 box737 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box737 ||| a) eq107
private noncomputable def box738 : List (Fin 29) := [1,6,12,16,18,24,27]
private noncomputable def box739 : List (Fin 29) := [1,6,12,17,20,22,27]
private noncomputable def box740 : List (Fin 29) := [1,6,11,14,20,24,27]
private noncomputable def box741 : List (Fin 29) := [2,4,8,15,20,23,28]
private noncomputable def box742 : List (Fin 29) := [2,4,11,15,19,21,28]
private noncomputable def box743 : List (Fin 29) := [2,7,12,14,19,22,24]
private noncomputable def box744 : List (Fin 29) := [1,8,14,15,19,20,28]
private noncomputable def box745 : List (Fin 29) := [2,6,8,14,19,21,28]
private noncomputable def box746 : List (Fin 29) := [1,4,15,18,20,24,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(29,box738),(29,box739),(29,box740),(232,box737),(203,box11),(29,box741),(58,box742),(29,box743),(29,box744),(87,box745),(87,box746)] [] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box747 : List (Fin 29) := [0,1,11,13,20,27,28]
private noncomputable def pos111 := box747 :: pos109
private noncomputable def neg111 := box747 :: neg0
private noncomputable def mask111 : Nat := unionDigits% 29 1 1 mask71 [0,8,14,18,20,21,24] [3,6,8,12,13,15,19] [1,5,10,12,15,19,24] [2,4,6,8,13,19,28] [1,4,6,13,18,22,25] [1,2,5,10,15,27,28] [3,5,7,10,13,17,25] [0,1,11,13,20,27,28]
private theorem cached111 : fullMask 1 box747 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box747 ||| a) eq109).trans cached111
private noncomputable def box748 : List (Fin 29) := [4,7,9,12,18,22,24]
private noncomputable def box749 : List (Fin 29) := [3,5,10,14,17,21,26]
private noncomputable def box750 : List (Fin 29) := [3,6,9,15,17,20,26]
private noncomputable def box751 : List (Fin 29) := [3,6,10,14,17,21,25]
private noncomputable def box752 : List (Fin 29) := [5,7,12,15,16,19,23]
private noncomputable def box753 : List (Fin 29) := [2,6,9,15,19,23,25]
private noncomputable def box754 : List (Fin 29) := [2,5,12,16,18,23,25]
private noncomputable def box755 : List (Fin 29) := [3,6,8,12,17,24,26]
private noncomputable def box756 : List (Fin 29) := [4,6,8,15,18,23,24]
private noncomputable def box757 : List (Fin 29) := [4,6,8,12,16,23,26]
private noncomputable def box758 : List (Fin 29) := [2,6,8,17,19,22,26]
private noncomputable def box759 : List (Fin 29) := [3,5,8,16,19,24,25]
private noncomputable def box760 : List (Fin 29) := [4,7,8,12,18,22,25]
private noncomputable def box761 : List (Fin 29) := [2,6,12,14,16,22,26]
private noncomputable def box762 : List (Fin 29) := [3,7,10,16,18,21,23]
private noncomputable def box763 : List (Fin 29) := [4,7,9,14,16,21,24]
private noncomputable def box764 : List (Fin 29) := [4,8,10,15,16,19,24]
private noncomputable def box765 : List (Fin 29) := [5,8,10,12,15,22,24]
private noncomputable def box766 : List (Fin 29) := [3,5,8,14,18,23,26]
private noncomputable def box767 : List (Fin 29) := [3,6,10,15,18,21,24]
private noncomputable def box768 : List (Fin 29) := [2,8,12,15,17,22,24]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(11165,box747),(2349,box748),(5916,box749),(551,box750),(609,box751),(1218,box752),(4872,box753),(2378,box754),(522,box755),(319,box756),(203,box757),(2726,box758),(377,box759),(2929,box760),(348,box761),(1276,box762),(3393,box763),(1972,box764),(377,box765),(899,box766),(1015,box767),(841,box768)] [] 11165
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box769 : List (Fin 29) := [0,1,6,19,23,26,28]
private noncomputable def pos113 := box769 :: pos111
private noncomputable def neg113 := box769 :: neg0
private noncomputable def mask113 := fullMask 1 box769 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box769 ||| a) eq111
private noncomputable def box770 : List (Fin 29) := [4,8,10,14,16,19,24]
private noncomputable def box771 : List (Fin 29) := [2,7,11,13,15,22,27]
private noncomputable def box772 : List (Fin 29) := [3,5,11,12,16,22,27]
private noncomputable def box773 : List (Fin 29) := [3,5,9,14,18,20,27]
private noncomputable def box774 : List (Fin 29) := [5,9,11,13,16,18,24]
private noncomputable def box775 : List (Fin 29) := [4,7,11,14,17,18,25]
private noncomputable def box776 : List (Fin 29) := [3,8,12,14,15,18,27]
private noncomputable def box777 : List (Fin 29) := [4,8,9,13,15,21,25]
private noncomputable def box778 : List (Fin 29) := [3,5,12,15,17,21,25]
private noncomputable def box779 : List (Fin 29) := [4,8,12,13,16,20,23]
private noncomputable def box780 : List (Fin 29) := [3,8,10,13,16,22,24]
private noncomputable def box781 : List (Fin 29) := [4,9,12,13,18,20,22]
private noncomputable def box782 : List (Fin 29) := [4,7,9,12,16,21,25]
private noncomputable def box783 : List (Fin 29) := [4,7,10,12,16,20,25]
private noncomputable def box784 : List (Fin 29) := [2,8,12,14,18,21,24]
private noncomputable def box785 : List (Fin 29) := [2,8,11,13,18,21,25]
private noncomputable def box786 : List (Fin 29) := [2,5,10,14,17,22,27]
private noncomputable def box787 : List (Fin 29) := [2,5,11,15,17,21,27]
private noncomputable def box788 : List (Fin 29) := [2,7,9,15,18,22,25]
private noncomputable def box789 : List (Fin 29) := [3,7,10,15,17,20,24]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(2030,box769),(261,box770),(174,box771),(348,box772),(319,box773),(290,box774),(116,box775),(174,box776),(522,box777),(58,box778),(29,box779),(290,box780),(290,box781),(522,box782),(290,box783),(319,box784),(435,box785),(841,box786),(174,box787),(87,box788),(841,box789)] [] 2030
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box790 : List (Fin 29) := [3,4,10,12,15,18,22]
private noncomputable def pos115 := box790 :: pos113
private noncomputable def neg115 := box790 :: neg0
private noncomputable def mask115 := fullMask 1 box790 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box790 ||| a) eq113
private noncomputable def box791 : List (Fin 29) := [2,5,7,14,19,23,28]
private noncomputable def box792 : List (Fin 29) := [2,5,7,13,17,26,28]
private noncomputable def box793 : List (Fin 29) := [1,6,11,14,20,23,27]
private noncomputable def box794 : List (Fin 29) := [1,6,8,17,20,25,27]
private noncomputable def box795 : List (Fin 29) := [1,7,8,13,20,25,28]
private noncomputable def box796 : List (Fin 29) := [2,7,11,14,19,20,25]
private noncomputable def box797 : List (Fin 29) := [2,6,8,13,17,23,27]
private noncomputable def box798 : List (Fin 29) := [1,6,8,14,19,25,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(116,box791),(29,box792),(29,box793),(232,box790),(203,box11),(116,box794),(29,box795),(29,box796),(29,box797),(29,box798)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box799 : List (Fin 29) := [1,4,5,8,20,24,28]
private noncomputable def pos117 := box799 :: pos115
private noncomputable def neg117 := box799 :: neg0
private noncomputable def mask117 := fullMask 1 box799 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box799 ||| a) eq115
private noncomputable def box800 : List (Fin 29) := [2,4,12,14,18,24,26]
private noncomputable def box801 : List (Fin 29) := [3,11,12,15,17,18,24]
private noncomputable def box802 : List (Fin 29) := [3,8,13,15,16,17,27]
private noncomputable def box803 : List (Fin 29) := [3,6,10,14,17,19,26]
private noncomputable def box804 : List (Fin 29) := [3,5,13,14,17,19,27]
private noncomputable def box805 : List (Fin 29) := [2,6,10,14,18,22,25]
private noncomputable def box806 : List (Fin 29) := [6,7,11,14,18,19,22]
private noncomputable def box807 : List (Fin 29) := [3,7,11,13,18,19,25]
private noncomputable def box808 : List (Fin 29) := [2,7,9,14,17,19,28]
private noncomputable def box809 : List (Fin 29) := [2,6,11,14,17,19,28]
private noncomputable def box810 : List (Fin 29) := [3,7,11,13,15,21,25]
private noncomputable def box811 : List (Fin 29) := [3,6,12,15,17,19,25]
private noncomputable def box812 : List (Fin 29) := [2,6,10,14,17,20,27]
private noncomputable def box813 : List (Fin 29) := [3,7,9,13,15,20,27]
private noncomputable def box814 : List (Fin 29) := [2,7,10,13,15,22,27]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(87,box800),(1218,box11),(58,box801),(145,box802),(1073,box799),(58,box803),(232,box804),(493,box805),(145,box427),(116,box806),(319,box807),(116,box808),(29,box809),(58,box810),(348,box811),(87,box812),(58,box813),(406,box814)] [] 1218
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box815 : List (Fin 29) := [2,4,7,14,15,22,25]
private noncomputable def pos119 := box815 :: pos117
private noncomputable def neg119 := box815 :: neg0
private noncomputable def mask119 := fullMask 1 box815 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box815 ||| a) eq117
private noncomputable def box816 : List (Fin 29) := [1,6,9,13,19,24,28]
private noncomputable def box817 : List (Fin 29) := [3,6,8,13,17,19,28]
private noncomputable def box818 : List (Fin 29) := [1,8,11,12,18,24,27]
private noncomputable def box819 : List (Fin 29) := [1,5,8,18,20,23,28]
private noncomputable def box820 : List (Fin 29) := [1,6,12,16,19,20,28]
private noncomputable def box821 : List (Fin 29) := [3,6,10,12,17,19,27]
private noncomputable def box822 : List (Fin 29) := [5,6,10,13,18,19,24]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(29,box816),(203,box11),(203,box815),(58,box817),(58,box818),(87,box601),(87,box819),(29,box820),(58,box821),(29,box822)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box823 : List (Fin 29) := [1,3,7,14,19,22,28]
private noncomputable def pos121 := box823 :: pos119
private noncomputable def neg121 := box823 :: neg0
private noncomputable def mask121 := fullMask 1 box823 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box823 ||| a) eq119
private noncomputable def box824 : List (Fin 29) := [2,4,8,13,19,25,27]
private noncomputable def box825 : List (Fin 29) := [2,6,12,14,18,20,25]
private noncomputable def box826 : List (Fin 29) := [4,7,8,12,17,18,27]
private noncomputable def box827 : List (Fin 29) := [2,6,10,13,17,24,25]
private noncomputable def box828 : List (Fin 29) := [1,5,11,15,17,25,27]
private noncomputable def box829 : List (Fin 29) := [5,6,8,13,15,19,27]
private noncomputable def box830 : List (Fin 29) := [2,4,8,15,18,24,27]
private noncomputable def box831 : List (Fin 29) := [4,5,10,15,18,20,24]
private noncomputable def box832 : List (Fin 29) := [3,5,10,12,17,20,27]
private noncomputable def box833 : List (Fin 29) := [2,5,8,12,18,22,28]
private noncomputable def box834 : List (Fin 29) := [4,6,10,12,17,19,25]
private noncomputable def box835 : List (Fin 29) := [4,8,12,13,15,18,24]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(29,box824),(203,box11),(174,box823),(29,box825),(29,box826),(87,box827),(29,box828),(58,box829),(29,box830),(58,box831),(29,box832),(29,box833),(29,box834),(29,box835)] [] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box836 : List (Fin 29) := [0,2,11,17,23,27,28]
private noncomputable def pos123 := box836 :: pos121
private noncomputable def neg123 := box836 :: neg0
private noncomputable def mask123 := fullMask 1 box836 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box836 ||| a) eq121
private noncomputable def box837 : List (Fin 29) := [4,8,9,13,16,20,22]
private noncomputable def box838 : List (Fin 29) := [3,6,9,15,18,20,23]
private noncomputable def box839 : List (Fin 29) := [3,6,11,13,15,20,25]
private noncomputable def box840 : List (Fin 29) := [3,6,10,13,16,19,25]
private noncomputable def box841 : List (Fin 29) := [1,7,13,14,20,21,25]
private noncomputable def box842 : List (Fin 29) := [4,5,8,14,19,21,24]
private noncomputable def box843 : List (Fin 29) := [1,7,10,16,18,20,27]
private noncomputable def box844 : List (Fin 29) := [1,5,12,16,19,22,26]
private noncomputable def box845 : List (Fin 29) := [4,7,8,12,15,20,25]
private noncomputable def box846 : List (Fin 29) := [1,8,10,14,18,21,26]
private noncomputable def box847 : List (Fin 29) := [1,7,10,14,18,22,26]
private noncomputable def box848 : List (Fin 29) := [1,5,10,15,18,22,28]
private noncomputable def box849 : List (Fin 29) := [1,5,9,15,20,23,27]
private noncomputable def box850 : List (Fin 29) := [4,6,8,12,16,22,24]
private noncomputable def box851 : List (Fin 29) := [4,5,9,13,17,21,24]
private noncomputable def box852 : List (Fin 29) := [1,6,12,15,18,21,26]
private noncomputable def box853 : List (Fin 29) := [4,6,8,13,16,21,24]
private noncomputable def box854 : List (Fin 29) := [3,7,8,13,19,20,24]
private noncomputable def box855 : List (Fin 29) := [3,5,9,12,15,20,28]
private noncomputable def box856 : List (Fin 29) := [3,5,9,13,19,22,24]
private noncomputable def box857 : List (Fin 29) := [2,5,9,14,18,21,26]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(29,box837),(348,box836),(29,box838),(29,box839),(174,box840),(29,box841),(58,box842),(29,box843),(29,box844),(174,box845),(58,box11),(29,box846),(145,box847),(29,box848),(29,box849),(58,box850),(58,box851),(87,box852),(29,box853),(29,box854),(29,box855),(116,box856),(58,box857)] [] 406
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box858 : List (Fin 29) := [1,8,9,15,18,20,26]
private noncomputable def box859 : List (Fin 29) := [1,8,10,13,18,19,27]
private noncomputable def box860 : List (Fin 29) := [2,6,9,14,17,20,24]
private noncomputable def box861 : List (Fin 29) := [0,8,10,17,25,26,27]
private noncomputable def box862 : List (Fin 29) := [0,8,11,14,21,27,28]
private noncomputable def box863 : List (Fin 29) := [3,5,7,11,19,22,26]
private noncomputable def box864 : List (Fin 29) := [4,7,10,13,15,17,23]
private noncomputable def box865 : List (Fin 29) := [3,4,9,12,19,23,25]
private noncomputable def box866 : List (Fin 29) := [3,4,11,13,17,21,25]
private noncomputable def box867 : List (Fin 29) := [0,3,15,18,25,27,28]
private noncomputable def box868 : List (Fin 29) := [0,10,12,16,19,24,28]
private noncomputable def box869 : List (Fin 29) := [0,11,13,15,18,24,28]
private noncomputable def box870 : List (Fin 29) := [0,12,13,15,17,25,28]
private noncomputable def box871 : List (Fin 29) := [3,5,6,14,18,21,27]
private noncomputable def box872 : List (Fin 29) := [1,5,11,15,18,23,25]
private noncomputable def box873 : List (Fin 29) := [1,6,12,14,18,21,25]
private noncomputable def box874 : List (Fin 29) := [1,6,10,12,20,21,27]
private noncomputable def box875 : List (Fin 29) := [1,5,10,15,18,21,27]
private noncomputable def box876 : List (Fin 29) := [2,6,8,10,16,21,28]
private noncomputable def box877 : List (Fin 29) := [2,7,8,12,16,23,25]
private noncomputable def box878 : List (Fin 29) := [3,4,8,13,16,22,27]
private noncomputable def box879 : List (Fin 29) := [1,7,9,13,17,21,27]
private noncomputable def box880 : List (Fin 29) := [0,4,12,20,23,26,28]
private noncomputable def box881 : List (Fin 29) := [0,4,13,20,22,26,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(5104,box858),(2523,box859),(35989,box860),(4959,box861),(3074,box862),(27434,box863),(10324,box864),(11165,box865),(638,box866),(1189,box867),(14268,box868),(13688,box869),(319,box870),(3190,box871),(14152,box872),(13485,box873),(1363,box874),(19169,box875),(9918,box876),(18038,box877),(20329,box878),(8149,box879),(5307,box880),(16182,box881),(4959,box11)] [] 63945
private theorem checked125 : leaf125.checkCount tally 6 376740 mask123 pos123 neg0 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq123 checked125
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg0 := SignCertificate.splitExcludes box836 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg0 := SignCertificate.splitExcludes box823 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg0 := SignCertificate.splitExcludes box815 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg0 := SignCertificate.splitExcludes box799 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg0 := SignCertificate.splitExcludes box790 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg0 := SignCertificate.splitExcludes box769 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg0 := SignCertificate.splitExcludes box747 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg0 := SignCertificate.splitExcludes box737 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.splitExcludes box722 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box713 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box703 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box690 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box680 (by decide) ok101 ok100
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box457 (by decide) ok99 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box447 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box440 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box436 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box430 (by decide) ok67 ok66
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box42 (by decide) ok65 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box34 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box22 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box12 (by decide) ok3 ok2
private noncomputable def box882 : List (Fin 29) := [0,5,9,12,22,26,27]
private noncomputable def pos126 := box882 :: pos0
private noncomputable def neg126 := box882 :: seedNeg
private noncomputable def mask126 := fullMask 1 box882 ||| mask0
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box882 ||| a) eq0
private noncomputable def box883 : List (Fin 29) := [1,6,8,14,16,20,24]
private noncomputable def pos127 := box883 :: pos0
private noncomputable def neg127 := box883 :: neg126
private noncomputable def mask127 := fullMask 1 box883 ||| mask0
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box883 ||| a) eq0
private noncomputable def box884 : List (Fin 29) := [3,4,11,13,18,23,28]
private noncomputable def box885 : List (Fin 29) := [3,10,13,18,19,21,23]
private noncomputable def box886 : List (Fin 29) := [3,9,14,17,18,19,25]
private noncomputable def box887 : List (Fin 29) := [2,4,13,16,19,22,28]
private noncomputable def box888 : List (Fin 29) := [4,7,10,15,18,19,26]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(203,box882),(377,box883),(145,box884),(29,box885),(29,box886),(29,box887),(29,box888)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask0 pos0 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos0 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq0 checked128
private noncomputable def box889 : List (Fin 29) := [1,7,11,13,15,18,23]
private noncomputable def pos129 := box889 :: pos127
private noncomputable def neg129 := box889 :: neg126
private noncomputable def mask129 := fullMask 1 box889 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box889 ||| a) eq127
private noncomputable def box890 : List (Fin 29) := [4,6,9,15,19,21,25]
private noncomputable def box891 : List (Fin 29) := [3,6,10,17,19,21,25]
private noncomputable def box892 : List (Fin 29) := [3,4,7,15,21,24,28]
private noncomputable def box893 : List (Fin 29) := [2,4,8,14,20,25,28]
private noncomputable def box894 : List (Fin 29) := [3,4,11,14,20,21,28]
private noncomputable def box895 : List (Fin 29) := [2,4,10,15,18,24,28]
private noncomputable def box896 : List (Fin 29) := [2,4,8,17,20,24,28]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(232,box882),(290,box889),(29,box890),(145,box891),(29,box892),(29,box893),(29,box894),(29,box895),(58,box896)] [(29,box11)] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box897 : List (Fin 29) := [1,3,6,8,13,21,28]
private noncomputable def pos131 := box897 :: pos129
private noncomputable def neg131 := box897 :: neg126
private noncomputable def mask131 := fullMask 1 box897 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box897 ||| a) eq129
private noncomputable def box898 : List (Fin 29) := [2,7,14,17,18,22,25]
private noncomputable def box899 : List (Fin 29) := [4,7,11,14,17,23,24]
private noncomputable def box900 : List (Fin 29) := [4,8,13,15,17,20,24]
private noncomputable def box901 : List (Fin 29) := [2,11,16,17,19,20,25]
private noncomputable def box902 : List (Fin 29) := [2,7,11,15,20,23,25]
private noncomputable def box903 : List (Fin 29) := [4,9,13,16,18,19,24]
private noncomputable def box904 : List (Fin 29) := [7,10,11,15,17,20,23]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(203,box882),(203,box897),(58,box898),(29,box899),(29,box900),(58,box901),(87,box902),(145,box903),(29,box904)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box905 : List (Fin 29) := [3,6,8,10,14,17,20]
private noncomputable def pos133 := box905 :: pos131
private noncomputable def neg133 := box905 :: neg126
private noncomputable def mask133 := fullMask 1 box905 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box905 ||| a) eq131
private noncomputable def box906 : List (Fin 29) := [1,4,13,19,21,24,28]
private noncomputable def box907 : List (Fin 29) := [2,7,11,15,19,23,25]
private noncomputable def box908 : List (Fin 29) := [2,7,11,16,18,23,25]
private noncomputable def box909 : List (Fin 29) := [1,13,14,15,16,25,28]
private noncomputable def box910 : List (Fin 29) := [2,13,14,16,18,22,24]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(203,box882),(232,box905),(174,box906),(29,box907),(145,box908),(29,box909),(29,box910)] [] 203
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box911 : List (Fin 29) := [0,11,15,16,20,21,24]
private noncomputable def pos135 := box911 :: pos133
private noncomputable def neg135 := box911 :: neg126
private noncomputable def mask135 := fullMask 1 box911 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box911 ||| a) eq133
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(29,box882),(29,box911)] [(29,box11),(29,box1)] 0
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box912 : List (Fin 29) := [2,4,7,13,17,19,24]
private noncomputable def pos137 := box912 :: pos135
private noncomputable def neg137 := box912 :: neg126
private noncomputable def mask137 := fullMask 1 box912 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box912 ||| a) eq135
private noncomputable def box913 : List (Fin 29) := [3,8,14,15,16,20,25]
private noncomputable def box914 : List (Fin 29) := [7,10,11,15,16,20,23]
private noncomputable def box915 : List (Fin 29) := [1,9,13,16,18,21,28]
private noncomputable def box916 : List (Fin 29) := [1,10,11,15,17,23,28]
private noncomputable def box917 : List (Fin 29) := [1,6,11,16,21,22,28]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(203,box882),(58,box913),(348,box912),(29,box914),(29,box915),(116,box916),(58,box917)] [] 203
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box918 : List (Fin 29) := [1,3,10,13,18,21,25]
private noncomputable def pos139 := box918 :: pos137
private noncomputable def neg139 := box918 :: neg126
private noncomputable def mask139 : Nat := unionDigits% 29 1 1 seedMask [0,9,11,16,21,23,26] [1,6,8,14,16,20,24] [1,7,11,13,15,18,23] [1,3,6,8,13,21,28] [3,6,8,10,14,17,20] [0,11,15,16,20,21,24] [2,4,7,13,17,19,24] [1,3,10,13,18,21,25]
private theorem cached139 : fullMask 1 box918 ||| mask137 = mask139 := by decide +kernel
private theorem eq139 : fullUnion 1 pos139 = mask139 := (congrArg (fun a => fullMask 1 box918 ||| a) eq137).trans cached139
private noncomputable def box919 : List (Fin 29) := [5,7,11,15,19,20,23]
private noncomputable def box920 : List (Fin 29) := [2,7,9,15,17,20,28]
private noncomputable def box921 : List (Fin 29) := [2,4,8,15,19,23,28]
private noncomputable def box922 : List (Fin 29) := [4,7,11,16,17,20,24]
private noncomputable def box923 : List (Fin 29) := [2,5,10,13,16,23,28]
private noncomputable def box924 : List (Fin 29) := [2,5,8,13,17,24,28]
private noncomputable def box925 : List (Fin 29) := [6,8,13,14,16,19,24]
private noncomputable def box926 : List (Fin 29) := [6,7,13,15,17,20,23]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(406,box882),(406,box918),(87,box919),(58,box920),(203,box921),(203,box922),(58,box923),(87,box924),(116,box925),(58,box926)] [] 406
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box927 : List (Fin 29) := [1,3,8,11,16,21,28]
private noncomputable def pos141 := box927 :: pos139
private noncomputable def neg141 := box927 :: neg126
private noncomputable def mask141 := fullMask 1 box927 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box927 ||| a) eq139
private noncomputable def box928 : List (Fin 29) := [4,9,10,15,19,20,23]
private noncomputable def box929 : List (Fin 29) := [4,9,11,14,17,19,24]
private noncomputable def box930 : List (Fin 29) := [2,7,12,16,19,23,24]
private noncomputable def box931 : List (Fin 29) := [2,10,13,15,19,20,25]
private noncomputable def box932 : List (Fin 29) := [4,6,13,14,19,20,24]
private noncomputable def box933 : List (Fin 29) := [4,7,10,16,17,20,24]
private noncomputable def box934 : List (Fin 29) := [4,6,11,16,18,19,25]
private noncomputable def box935 : List (Fin 29) := [4,7,12,15,18,20,23]
private noncomputable def box936 : List (Fin 29) := [2,6,10,15,19,24,25]
private noncomputable def box937 : List (Fin 29) := [2,6,12,15,18,23,25]
private noncomputable def box938 : List (Fin 29) := [2,6,12,14,19,23,25]
private noncomputable def box939 : List (Fin 29) := [2,7,11,14,18,23,25]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(58,box928),(29,box929),(609,box927),(609,box882),(58,box930),(87,box931),(145,box932),(232,box933),(58,box934),(87,box935),(87,box287),(58,box936),(232,box937),(29,box938),(145,box939)] [] 609
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box940 : List (Fin 29) := [0,4,7,12,18,25,27]
private noncomputable def pos143 := box940 :: pos141
private noncomputable def neg143 := box940 :: neg126
private noncomputable def mask143 := fullMask 1 box940 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box940 ||| a) eq141
private noncomputable def box941 : List (Fin 29) := [2,8,10,14,17,21,26]
private noncomputable def box942 : List (Fin 29) := [2,8,13,15,20,21,24]
private noncomputable def box943 : List (Fin 29) := [3,6,11,15,17,22,24]
private noncomputable def box944 : List (Fin 29) := [3,9,10,13,17,22,24]
private noncomputable def box945 : List (Fin 29) := [3,9,11,14,16,21,24]
private noncomputable def box946 : List (Fin 29) := [1,5,11,15,20,23,28]
private noncomputable def box947 : List (Fin 29) := [1,5,9,17,21,23,28]
private noncomputable def box948 : List (Fin 29) := [2,5,9,14,19,23,26]
private noncomputable def box949 : List (Fin 29) := [1,6,12,15,19,22,28]
private noncomputable def box950 : List (Fin 29) := [1,6,10,14,20,23,28]
private noncomputable def box951 : List (Fin 29) := [4,6,10,15,16,22,24]
private noncomputable def box952 : List (Fin 29) := [2,8,11,15,19,22,24]
private noncomputable def box953 : List (Fin 29) := [3,9,13,16,17,20,23]
private noncomputable def box954 : List (Fin 29) := [2,8,11,15,16,21,26]
private noncomputable def box955 : List (Fin 29) := [2,6,11,14,17,22,26]
private noncomputable def box956 : List (Fin 29) := [1,5,9,16,20,24,28]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(3219,box940),(145,box941),(783,box942),(609,box943),(290,box944),(609,box945),(319,box946),(87,box947),(116,box948),(435,box949),(986,box950),(319,box951),(203,box952),(725,box953),(493,box539),(116,box954),(377,box955),(406,box956)] [(986,box1)] 2233
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box957 : List (Fin 29) := [0,1,9,18,21,26,28]
private noncomputable def pos145 := box957 :: pos143
private noncomputable def neg145 := box957 :: neg126
private noncomputable def mask145 := fullMask 1 box957 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box957 ||| a) eq143
private noncomputable def box958 : List (Fin 29) := [4,8,11,14,16,19,24]
private noncomputable def box959 : List (Fin 29) := [3,7,10,14,17,22,24]
private noncomputable def box960 : List (Fin 29) := [2,6,11,13,15,23,27]
private noncomputable def box961 : List (Fin 29) := [4,8,12,14,16,20,23]
private noncomputable def box962 : List (Fin 29) := [4,8,11,15,16,20,23]
private noncomputable def box963 : List (Fin 29) := [5,8,11,13,16,20,23]
private noncomputable def box964 : List (Fin 29) := [2,5,7,16,19,23,27]
private noncomputable def box965 : List (Fin 29) := [2,8,12,15,16,22,25]
private noncomputable def box966 : List (Fin 29) := [2,6,10,15,19,22,25]
private noncomputable def box967 : List (Fin 29) := [3,7,10,12,16,22,25]
private noncomputable def box968 : List (Fin 29) := [2,6,10,12,16,23,27]
private noncomputable def box969 : List (Fin 29) := [5,7,10,13,17,21,23]
private noncomputable def box970 : List (Fin 29) := [3,7,11,13,17,20,25]
private noncomputable def box971 : List (Fin 29) := [3,7,11,14,16,20,25]
private noncomputable def box972 : List (Fin 29) := [3,8,10,14,17,21,24]
private noncomputable def box973 : List (Fin 29) := [3,8,12,15,17,21,23]
private noncomputable def box974 : List (Fin 29) := [3,6,10,13,16,23,25]
private noncomputable def box975 : List (Fin 29) := [2,7,8,13,17,23,27]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(3248,box957),(928,box958),(783,box959),(58,box960),(580,box961),(870,box962),(29,box963),(290,box964),(116,box965),(638,box966),(87,box967),(870,box968),(1624,box882),(435,box969),(870,box364),(522,box728),(870,box570),(435,box970),(812,box971),(145,box972),(174,box973),(290,box974),(406,box975)] [(1624,box11)] 3248
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box976 : List (Fin 29) := [3,6,8,11,17,19,21]
private noncomputable def pos147 := box976 :: pos145
private noncomputable def neg147 := box976 :: neg126
private noncomputable def mask147 := fullMask 1 box976 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box976 ||| a) eq145
private noncomputable def box977 : List (Fin 29) := [2,4,14,15,20,24,25]
private noncomputable def box978 : List (Fin 29) := [1,10,12,16,18,20,28]
private noncomputable def box979 : List (Fin 29) := [1,7,12,14,16,24,28]
private noncomputable def box980 : List (Fin 29) := [2,7,13,14,18,23,24]
private noncomputable def box981 : List (Fin 29) := [2,9,10,14,16,23,25]
private noncomputable def box982 : List (Fin 29) := [1,7,10,14,18,23,28]
private noncomputable def box983 : List (Fin 29) := [1,4,14,16,19,23,28]
private noncomputable def box984 : List (Fin 29) := [1,4,13,17,18,24,28]
private noncomputable def box985 : List (Fin 29) := [1,4,9,18,20,24,28]
private noncomputable def box986 : List (Fin 29) := [4,6,10,13,16,20,25]
private noncomputable def box987 : List (Fin 29) := [2,7,11,15,16,23,25]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(87,box977),(203,box976),(203,box882),(29,box978),(29,box979),(29,box980),(29,box981),(58,box982),(29,box983),(29,box984),(29,box985),(29,box986),(58,box987)] [] 203
private theorem checked148 : leaf148.checkCount tally 6 376740 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box988 : List (Fin 29) := [1,4,13,14,18,23,24]
private noncomputable def pos149 := box988 :: pos147
private noncomputable def neg149 := box988 :: neg126
private noncomputable def mask149 := fullMask 1 box988 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box988 ||| a) eq147
private noncomputable def box989 : List (Fin 29) := [2,8,10,14,18,21,25]
private noncomputable def box990 : List (Fin 29) := [3,6,10,13,19,20,25]
private noncomputable def box991 : List (Fin 29) := [3,6,11,15,16,20,25]
private noncomputable def box992 : List (Fin 29) := [3,6,9,14,17,21,25]
private noncomputable def box993 : List (Fin 29) := [3,7,10,14,16,20,25]
private noncomputable def box994 : List (Fin 29) := [4,6,8,11,17,19,28]
private noncomputable def box995 : List (Fin 29) := [2,7,8,14,17,20,28]
private noncomputable def box996 : List (Fin 29) := [2,7,11,15,17,21,25]
private noncomputable def box997 : List (Fin 29) := [2,6,10,11,17,21,28]
private noncomputable def box998 : List (Fin 29) := [2,8,10,16,19,21,24]
private noncomputable def box999 : List (Fin 29) := [1,8,10,15,18,21,28]
private noncomputable def box1000 : List (Fin 29) := [6,8,11,16,19,20,21]
private noncomputable def box1001 : List (Fin 29) := [3,6,8,16,18,21,25]
private noncomputable def box1002 : List (Fin 29) := [3,8,11,15,18,20,23]
private noncomputable def box1003 : List (Fin 29) := [3,7,9,11,16,19,28]
private noncomputable def leaf150 : SignCertificate.Tree 29 := .leaf [(609,box882),(29,box989),(580,box988),(145,box990),(58,box991),(29,box992),(58,box993),(29,box994),(261,box995),(145,box996),(145,box997),(29,box998),(29,box999),(58,box1000),(145,box1001),(29,box1002),(145,box1003)] [] 609
private theorem checked150 : leaf150.checkCount tally 6 376740 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 28 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf150 thresholdOK eq147 checked150
private noncomputable def box1004 : List (Fin 29) := [2,6,11,15,16,20,24]
private noncomputable def pos151 := box1004 :: pos149
private noncomputable def neg151 := box1004 :: neg126
private noncomputable def mask151 := fullMask 1 box1004 ||| mask149
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box1004 ||| a) eq149
private noncomputable def box1005 : List (Fin 29) := [3,8,10,14,18,19,24]
private noncomputable def box1006 : List (Fin 29) := [3,7,10,14,18,21,23]
private noncomputable def box1007 : List (Fin 29) := [4,6,12,13,16,18,25]
private noncomputable def box1008 : List (Fin 29) := [1,4,8,14,20,25,28]
private noncomputable def box1009 : List (Fin 29) := [1,4,8,15,21,24,28]
private noncomputable def box1010 : List (Fin 29) := [3,7,8,13,17,21,25]
private noncomputable def box1011 : List (Fin 29) := [1,7,11,14,18,21,28]
private noncomputable def box1012 : List (Fin 29) := [1,4,10,17,19,23,28]
private noncomputable def box1013 : List (Fin 29) := [3,7,12,14,15,19,25]
private noncomputable def box1014 : List (Fin 29) := [3,8,13,14,18,19,23]
private noncomputable def box1015 : List (Fin 29) := [2,7,10,13,18,21,25]
private noncomputable def leaf152 : SignCertificate.Tree 29 := .leaf [(406,box882),(348,box1004),(29,box1005),(58,box1006),(58,box1007),(58,box1008),(29,box1009),(203,box1010),(58,box1011),(261,box1012),(29,box1013),(87,box1014),(58,box1015)] [] 406
private theorem checked152 : leaf152.checkCount tally 6 376740 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 28 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box1016 : List (Fin 29) := [1,7,10,15,19,23,25]
private noncomputable def box1017 : List (Fin 29) := [1,7,10,14,19,24,25]
private noncomputable def box1018 : List (Fin 29) := [1,7,10,12,16,21,28]
private noncomputable def box1019 : List (Fin 29) := [3,4,5,13,16,23,28]
private noncomputable def box1020 : List (Fin 29) := [0,7,10,14,23,25,28]
private noncomputable def box1021 : List (Fin 29) := [0,9,14,18,22,23,27]
private noncomputable def box1022 : List (Fin 29) := [0,9,16,17,19,23,28]
private noncomputable def box1023 : List (Fin 29) := [0,9,16,20,21,24,26]
private noncomputable def box1024 : List (Fin 29) := [3,10,12,14,15,21,22]
private noncomputable def box1025 : List (Fin 29) := [2,8,13,16,17,18,25]
private noncomputable def box1026 : List (Fin 29) := [2,3,9,17,18,23,26]
private noncomputable def box1027 : List (Fin 29) := [1,5,6,14,20,24,27]
private noncomputable def box1028 : List (Fin 29) := [1,6,8,15,20,22,26]
private noncomputable def box1029 : List (Fin 29) := [4,6,10,13,16,19,24]
private noncomputable def box1030 : List (Fin 29) := [3,4,7,17,19,21,25]
private noncomputable def box1031 : List (Fin 29) := [2,4,7,11,18,21,28]
private noncomputable def box1032 : List (Fin 29) := [2,4,6,10,16,24,28]
private noncomputable def box1033 : List (Fin 29) := [2,4,6,12,19,21,28]
private noncomputable def box1034 : List (Fin 29) := [3,8,11,13,15,17,25]
private noncomputable def box1035 : List (Fin 29) := [3,8,10,13,17,20,23]
private noncomputable def box1036 : List (Fin 29) := [3,7,12,14,15,20,24]
private noncomputable def box1037 : List (Fin 29) := [3,7,11,13,16,20,24]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(1218,box1016),(696,box1017),(232,box1018),(435,box1019),(145,box1020),(435,box1021),(928,box1022),(696,box1023),(812,box1024),(1189,box1025),(551,box1026),(2668,box882),(1769,box1027),(957,box1028),(1131,box1029),(58,box1030),(2117,box1031),(174,box1032),(841,box1033),(1566,box1034),(1160,box1035),(319,box1036),(87,box1037)] [] 4872
private theorem checked153 : leaf153.checkCount tally 6 376740 mask151 pos151 neg126 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos151 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq151 checked153
private theorem ok151 : SignCertificate.Excludes 28 6 pos149 neg126 := SignCertificate.splitExcludes box1004 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 28 6 pos147 neg126 := SignCertificate.splitExcludes box988 (by decide) ok151 ok150
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg126 := SignCertificate.splitExcludes box976 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg126 := SignCertificate.splitExcludes box957 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg126 := SignCertificate.splitExcludes box940 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg126 := SignCertificate.splitExcludes box927 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg126 := SignCertificate.splitExcludes box918 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg126 := SignCertificate.splitExcludes box912 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg126 := SignCertificate.splitExcludes box911 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg126 := SignCertificate.splitExcludes box905 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg126 := SignCertificate.splitExcludes box897 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg126 := SignCertificate.splitExcludes box889 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos0 neg126 := SignCertificate.splitExcludes box883 (by decide) ok129 ok128
private theorem ok126 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box882 (by decide) region51 ok127
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box11 (by decide) ok126 ok1

theorem region52 : SignCertificate.Excludes 28 6 [[0,4,11,16,20,24,28],[0,6,12,16,20,24,27],[0,5,8,10,20,24,28],[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [] := ok0

end MMSConjecture.N29K7
