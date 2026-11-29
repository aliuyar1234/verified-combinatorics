import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00045
import MMSConjecture.Certificates.N29K7.Part00049
import MMSConjecture.Certificates.N29K7.Part00050
import MMSConjecture.Certificates.N29K7.Part00052

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box1 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box2 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box3 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box4 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box5 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box6 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box7 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7]
private noncomputable def seedNeg : List (List (Fin 29)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box8 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def pos0 := box8 :: seedPos
private noncomputable def neg0 := box8 :: seedNeg
private noncomputable def mask0 := fullMask 1 box8 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box8 ||| a) seedEq
private noncomputable def box9 : List (Fin 29) := [2,4,11,13,15,18,19]
private noncomputable def pos1 := box9 :: seedPos
private noncomputable def neg1 := box9 :: neg0
private noncomputable def mask1 := fullMask 1 box9 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box9 ||| a) seedEq
private noncomputable def box10 : List (Fin 29) := [1,7,15,16,21,25,27]
private noncomputable def box11 : List (Fin 29) := [5,6,9,16,18,23,26]
private noncomputable def box12 : List (Fin 29) := [3,6,9,14,22,25,26]
private noncomputable def box13 : List (Fin 29) := [1,7,12,16,23,25,27]
private noncomputable def box14 : List (Fin 29) := [3,8,9,14,21,23,26]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box8),(290,box9),(87,box10),(29,box11),(58,box12),(116,box13),(58,box14)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box15 : List (Fin 29) := [1,4,6,12,16,21,26]
private noncomputable def pos3 := box15 :: pos1
private noncomputable def neg3 := box15 :: neg0
private noncomputable def mask3 := fullMask 1 box15 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box15 ||| a) eq1
private noncomputable def box16 : List (Fin 29) := [3,9,12,15,18,22,25]
private noncomputable def box17 : List (Fin 29) := [3,9,14,15,19,21,25]
private noncomputable def box18 : List (Fin 29) := [3,10,14,16,18,19,27]
private noncomputable def box19 : List (Fin 29) := [2,10,14,17,19,23,25]
private noncomputable def box20 : List (Fin 29) := [9,11,14,15,19,21,23]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(203,box8),(348,box15),(87,box16),(58,box17),(58,box18),(58,box19),(29,box20)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box21 : List (Fin 29) := [1,6,9,12,15,17,25]
private noncomputable def pos5 := box21 :: pos3
private noncomputable def neg5 := box21 :: neg0
private noncomputable def mask5 := fullMask 1 box21 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box21 ||| a) eq3
private noncomputable def box22 : List (Fin 29) := [3,9,10,15,19,20,27]
private noncomputable def box23 : List (Fin 29) := [4,9,14,18,21,22,23]
private noncomputable def box24 : List (Fin 29) := [3,4,14,18,22,23,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(29,box22),(203,box8),(406,box21),(29,box23),(174,box24)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box25 : List (Fin 29) := [0,4,8,10,19,23,28]
private noncomputable def pos7 := box25 :: pos5
private noncomputable def neg7 := box25 :: neg0
private noncomputable def mask7 := fullMask 1 box25 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box25 ||| a) eq5
private noncomputable def box26 : List (Fin 29) := [1,5,9,13,16,20,26]
private noncomputable def pos8 := box26 :: pos5
private noncomputable def neg8 := box26 :: neg7
private noncomputable def mask8 := fullMask 1 box26 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box26 ||| a) eq5
private noncomputable def box27 : List (Fin 29) := [3,8,12,17,20,23,24]
private noncomputable def box28 : List (Fin 29) := [4,7,11,14,19,22,25]
private noncomputable def box29 : List (Fin 29) := [8,11,12,14,15,24,25]
private noncomputable def box30 : List (Fin 29) := [3,7,12,16,19,22,25]
private noncomputable def box31 : List (Fin 29) := [3,7,15,17,18,22,25]
private noncomputable def box32 : List (Fin 29) := [3,7,10,18,19,24,25]
private noncomputable def box33 : List (Fin 29) := [3,7,13,15,18,24,25]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(58,box27),(406,box25),(812,box26),(29,box28),(29,box29),(58,box30),(29,box31),(116,box32),(145,box33)] [] 406
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box34 : List (Fin 29) := [2,6,9,12,14,17,24]
private noncomputable def pos10 := box34 :: pos8
private noncomputable def neg10 := box34 :: neg7
private noncomputable def mask10 := fullMask 1 box34 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box34 ||| a) eq8
private noncomputable def box35 : List (Fin 29) := [1,11,14,20,21,22,27]
private noncomputable def box36 : List (Fin 29) := [1,5,16,19,22,26,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(203,box25),(435,box34),(29,box35),(174,box36)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box37 : List (Fin 29) := [3,5,7,11,14,18,22]
private noncomputable def pos12 := box37 :: pos10
private noncomputable def neg12 := box37 :: neg7
private noncomputable def mask12 := fullMask 1 box37 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box37 ||| a) eq10
private noncomputable def box38 : List (Fin 29) := [1,10,14,17,21,25,26]
private noncomputable def box39 : List (Fin 29) := [2,6,12,16,21,24,26]
private noncomputable def box40 : List (Fin 29) := [2,12,14,16,17,21,27]
private noncomputable def box41 : List (Fin 29) := [2,9,14,15,17,25,26]
private noncomputable def box42 : List (Fin 29) := [1,9,12,15,20,25,27]
private noncomputable def box43 : List (Fin 29) := [1,9,12,16,19,25,27]
private noncomputable def box44 : List (Fin 29) := [1,9,14,16,19,24,27]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(203,box25),(232,box37),(29,box38),(145,box39),(29,box40),(29,box41),(29,box42),(116,box43),(29,box44)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box45 : List (Fin 29) := [1,3,6,12,20,22,25]
private noncomputable def pos14 := box45 :: pos12
private noncomputable def neg14 := box45 :: neg7
private noncomputable def mask14 := fullMask 1 box45 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box45 ||| a) eq12
private noncomputable def box46 : List (Fin 29) := [5,9,11,14,16,21,26]
private noncomputable def box47 : List (Fin 29) := [2,9,13,16,17,24,26]
private noncomputable def box48 : List (Fin 29) := [4,5,10,15,17,24,27]
private noncomputable def box49 : List (Fin 29) := [2,9,12,15,18,21,27]
private noncomputable def box50 : List (Fin 29) := [2,10,11,16,18,21,27]
private noncomputable def box51 : List (Fin 29) := [5,7,13,15,17,20,26]
private noncomputable def box52 : List (Fin 29) := [2,7,11,17,18,22,27]
private noncomputable def box53 : List (Fin 29) := [7,10,13,14,17,18,27]
private noncomputable def box54 : List (Fin 29) := [7,11,14,15,16,18,27]
private noncomputable def box55 : List (Fin 29) := [5,9,13,15,17,21,24]
private noncomputable def box56 : List (Fin 29) := [4,5,9,15,18,24,27]
private noncomputable def box57 : List (Fin 29) := [2,9,11,17,18,23,26]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(1015,box45),(812,box25),(116,box46),(319,box47),(29,box48),(145,box49),(87,box50),(145,box51),(29,box52),(145,box53),(290,box54),(116,box55),(87,box56),(29,box57)] [] 812
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box58 : List (Fin 29) := [0,5,9,10,16,24,28]
private noncomputable def pos16 := box58 :: pos14
private noncomputable def neg16 := box58 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,4,11,13,15,18,19] [1,4,6,12,16,21,26] [1,6,9,12,15,17,25] [1,5,9,13,16,20,26] [2,6,9,12,14,17,24] [3,5,7,11,14,18,22] [1,3,6,12,20,22,25] [0,5,9,10,16,24,28]
private theorem cached16 : fullMask 1 box58 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box58 ||| a) eq14).trans cached16
private noncomputable def box59 : List (Fin 29) := [0,8,12,13,19,20,27]
private noncomputable def pos17 := box59 :: pos14
private noncomputable def neg17 := box59 :: neg16
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [2,4,11,13,15,18,19] [1,4,6,12,16,21,26] [1,6,9,12,15,17,25] [1,5,9,13,16,20,26] [2,6,9,12,14,17,24] [3,5,7,11,14,18,22] [1,3,6,12,20,22,25] [0,8,12,13,19,20,27]
private theorem cached17 : fullMask 1 box59 ||| mask14 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box59 ||| a) eq14).trans cached17
private noncomputable def box60 : List (Fin 29) := [1,6,11,13,16,21,25]
private noncomputable def pos18 := box60 :: pos14
private noncomputable def neg18 := box60 :: neg17
private noncomputable def mask18 : Nat := unionDigits% 29 1 1 seedMask [2,4,11,13,15,18,19] [1,4,6,12,16,21,26] [1,6,9,12,15,17,25] [1,5,9,13,16,20,26] [2,6,9,12,14,17,24] [3,5,7,11,14,18,22] [1,3,6,12,20,22,25] [1,6,11,13,16,21,25]
private theorem cached18 : fullMask 1 box60 ||| mask14 = mask18 := by decide +kernel
private theorem eq18 : fullUnion 1 pos18 = mask18 := (congrArg (fun a => fullMask 1 box60 ||| a) eq14).trans cached18
private noncomputable def box61 : List (Fin 29) := [3,4,14,17,20,23,27]
private noncomputable def box62 : List (Fin 29) := [3,5,9,15,19,24,27]
private noncomputable def box63 : List (Fin 29) := [3,8,14,17,18,19,27]
private noncomputable def box64 : List (Fin 29) := [5,9,14,15,18,20,24]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(174,box25),(406,box60),(29,box61),(145,box62),(29,box63),(29,box64),(29,box58)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask14 pos14 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos14 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq14 checked19
private noncomputable def box65 : List (Fin 29) := [2,4,7,15,17,21,25]
private noncomputable def pos20 := box65 :: pos18
private noncomputable def neg20 := box65 :: neg17
private noncomputable def mask20 := fullMask 1 box65 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box65 ||| a) eq18
private noncomputable def box66 : List (Fin 29) := [6,13,14,19,20,21,22]
private noncomputable def box67 : List (Fin 29) := [8,10,12,14,16,22,24]
private noncomputable def box68 : List (Fin 29) := [6,10,13,14,16,23,24]
private noncomputable def box69 : List (Fin 29) := [1,11,14,17,20,22,27]
private noncomputable def box70 : List (Fin 29) := [3,10,13,14,17,23,25]
private noncomputable def box71 : List (Fin 29) := [1,11,12,14,18,23,28]
private noncomputable def box72 : List (Fin 29) := [3,6,12,13,20,24,26]
private noncomputable def box73 : List (Fin 29) := [3,6,10,14,22,23,26]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(319,box66),(5104,box65),(58,box67),(145,box68),(319,box69),(3335,box59),(232,box70),(232,box71),(3422,box58),(29,box72),(1943,box73)] [] 3654
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box74 : List (Fin 29) := [1,3,6,11,15,24,27]
private noncomputable def pos22 := box74 :: pos20
private noncomputable def neg22 := box74 :: neg17
private noncomputable def mask22 := fullMask 1 box74 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box74 ||| a) eq20
private noncomputable def box75 : List (Fin 29) := [5,7,13,15,18,20,25]
private noncomputable def box76 : List (Fin 29) := [3,7,13,15,18,21,26]
private noncomputable def box77 : List (Fin 29) := [2,7,12,17,21,22,26]
private noncomputable def box78 : List (Fin 29) := [2,10,12,16,18,22,26]
private noncomputable def box79 : List (Fin 29) := [2,9,14,17,20,22,25]
private noncomputable def box80 : List (Fin 29) := [5,9,12,14,16,21,25]
private noncomputable def box81 : List (Fin 29) := [5,8,13,14,17,22,24]
private noncomputable def box82 : List (Fin 29) := [5,9,12,13,17,21,25]
private noncomputable def box83 : List (Fin 29) := [2,9,12,18,20,21,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(203,box25),(87,box75),(29,box76),(203,box74),(87,box77),(58,box78),(29,box79),(29,box80),(29,box81),(58,box82),(29,box83),(29,box59)] [(29,box2)] 203
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box84 : List (Fin 29) := [1,4,6,14,21,23,26]
private noncomputable def pos24 := box84 :: pos22
private noncomputable def neg24 := box84 :: neg17
private noncomputable def mask24 := fullMask 1 box84 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box84 ||| a) eq22
private noncomputable def box85 : List (Fin 29) := [3,9,14,16,18,20,25]
private noncomputable def box86 : List (Fin 29) := [3,9,12,15,17,22,25]
private noncomputable def box87 : List (Fin 29) := [3,8,13,16,17,22,25]
private noncomputable def box88 : List (Fin 29) := [3,10,13,17,18,21,24]
private noncomputable def box89 : List (Fin 29) := [2,9,11,15,17,22,27]
private noncomputable def box90 : List (Fin 29) := [5,10,13,16,17,18,26]
private noncomputable def box91 : List (Fin 29) := [3,7,13,16,18,22,25]
private noncomputable def box92 : List (Fin 29) := [2,9,14,17,19,22,25]
private noncomputable def box93 : List (Fin 29) := [2,12,13,16,18,23,25]
private noncomputable def box94 : List (Fin 29) := [5,10,12,17,18,20,23]
private noncomputable def box95 : List (Fin 29) := [3,5,10,16,19,22,27]
private noncomputable def box96 : List (Fin 29) := [2,11,13,17,18,21,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(638,box84),(29,box25),(319,box59),(58,box85),(29,box86),(87,box87),(29,box88),(58,box89),(377,box58),(29,box90),(174,box91),(29,box92),(29,box93),(29,box94),(29,box95),(58,box96)] [(319,box0)] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box97 : List (Fin 29) := [1,2,6,11,14,21,28]
private noncomputable def pos26 := box97 :: pos24
private noncomputable def neg26 := box97 :: neg17
private noncomputable def mask26 := fullMask 1 box97 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box97 ||| a) eq24
private noncomputable def box98 : List (Fin 29) := [3,9,13,15,18,22,24]
private noncomputable def box99 : List (Fin 29) := [4,6,9,16,22,23,25]
private noncomputable def box100 : List (Fin 29) := [4,5,10,17,18,24,26]
private noncomputable def box101 : List (Fin 29) := [3,5,10,15,22,24,26]
private noncomputable def box102 : List (Fin 29) := [3,7,9,16,18,23,26]
private noncomputable def box103 : List (Fin 29) := [4,7,9,13,17,24,26]
private noncomputable def box104 : List (Fin 29) := [4,7,10,16,17,23,25]
private noncomputable def box105 : List (Fin 29) := [5,8,9,14,17,24,25]
private noncomputable def box106 : List (Fin 29) := [3,5,15,17,22,23,25]
private noncomputable def box107 : List (Fin 29) := [4,7,10,15,18,22,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(203,box97),(29,box98),(203,box59),(29,box99),(58,box100),(58,box101),(58,box102),(29,box103),(29,box104),(29,box105),(58,box106),(58,box107)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box108 : List (Fin 29) := [1,5,11,14,18,21,25]
private noncomputable def pos28 := box108 :: pos26
private noncomputable def neg28 := box108 :: neg17
private noncomputable def mask28 := fullMask 1 box108 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box108 ||| a) eq26
private noncomputable def box109 : List (Fin 29) := [2,7,12,15,17,22,27]
private noncomputable def box110 : List (Fin 29) := [3,8,12,15,17,20,26]
private noncomputable def box111 : List (Fin 29) := [3,7,9,13,16,24,27]
private noncomputable def box112 : List (Fin 29) := [3,6,12,14,17,24,26]
private noncomputable def box113 : List (Fin 29) := [5,9,13,15,17,19,24]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(203,box25),(348,box108),(58,box109),(29,box110),(145,box111),(29,box112),(29,box113)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box114 : List (Fin 29) := [1,4,6,13,19,21,27]
private noncomputable def pos30 := box114 :: pos28
private noncomputable def neg30 := box114 :: neg17
private noncomputable def mask30 := fullMask 1 box114 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box114 ||| a) eq28
private noncomputable def box115 : List (Fin 29) := [3,8,12,15,17,22,25]
private noncomputable def box116 : List (Fin 29) := [2,9,11,15,18,23,26]
private noncomputable def box117 : List (Fin 29) := [2,10,12,16,18,23,25]
private noncomputable def box118 : List (Fin 29) := [5,7,13,15,18,20,24]
private noncomputable def box119 : List (Fin 29) := [6,7,12,14,19,20,24]
private noncomputable def box120 : List (Fin 29) := [2,8,13,14,18,23,26]
private noncomputable def box121 : List (Fin 29) := [3,8,11,14,19,20,26]
private noncomputable def box122 : List (Fin 29) := [3,7,10,14,18,22,26]
private noncomputable def box123 : List (Fin 29) := [2,7,12,16,18,23,26]
private noncomputable def box124 : List (Fin 29) := [2,9,13,15,20,22,25]
private noncomputable def box125 : List (Fin 29) := [2,7,14,16,20,23,25]
private noncomputable def box126 : List (Fin 29) := [2,8,11,17,20,23,25]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(58,box25),(232,box115),(406,box114),(87,box116),(29,box117),(348,box58),(29,box118),(29,box119),(29,box120),(58,box121),(116,box122),(116,box123),(58,box124),(58,box125),(29,box126)] [] 406
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box127 : List (Fin 29) := [2,7,11,14,15,17,22]
private noncomputable def pos32 := box127 :: pos30
private noncomputable def neg32 := box127 :: neg17
private noncomputable def mask32 := fullMask 1 box127 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box127 ||| a) eq30
private noncomputable def box128 : List (Fin 29) := [1,6,13,16,20,25,27]
private noncomputable def box129 : List (Fin 29) := [1,5,12,19,21,25,27]
private noncomputable def box130 : List (Fin 29) := [5,6,9,16,18,21,26]
private noncomputable def box131 : List (Fin 29) := [3,5,9,13,18,25,27]
private noncomputable def box132 : List (Fin 29) := [3,6,11,13,18,24,26]
private noncomputable def box133 : List (Fin 29) := [1,9,12,17,21,24,26]
private noncomputable def box134 : List (Fin 29) := [3,5,9,16,21,24,26]
private noncomputable def box135 : List (Fin 29) := [3,6,11,17,18,24,25]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(203,box25),(203,box127),(87,box128),(58,box129),(29,box130),(29,box131),(58,box132),(29,box59),(29,box133),(87,box134),(29,box135)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box136 : List (Fin 29) := [3,6,7,14,16,18,23]
private noncomputable def pos34 := box136 :: pos32
private noncomputable def neg34 := box136 :: neg17
private noncomputable def mask34 : Nat := unionDigits% 29 1 1 mask18 [2,4,7,15,17,21,25] [1,3,6,11,15,24,27] [1,4,6,14,21,23,26] [1,2,6,11,14,21,28] [1,5,11,14,18,21,25] [1,4,6,13,19,21,27] [2,7,11,14,15,17,22] [3,6,7,14,16,18,23]
private theorem cached34 : fullMask 1 box136 ||| mask32 = mask34 := by decide +kernel
private theorem eq34 : fullUnion 1 pos34 = mask34 := (congrArg (fun a => fullMask 1 box136 ||| a) eq32).trans cached34
private noncomputable def box137 : List (Fin 29) := [2,5,10,17,22,25,26]
private noncomputable def box138 : List (Fin 29) := [2,11,12,15,19,22,25]
private noncomputable def box139 : List (Fin 29) := [2,4,10,15,21,26,27]
private noncomputable def box140 : List (Fin 29) := [2,5,14,15,22,24,26]
private noncomputable def box141 : List (Fin 29) := [1,11,15,17,20,22,26]
private noncomputable def box142 : List (Fin 29) := [4,8,11,13,17,21,25]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(174,box59),(145,box25),(58,box58),(203,box136),(87,box137),(29,box138),(29,box139),(58,box140),(29,box141),(29,box142)] [] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box143 : List (Fin 29) := [1,5,9,11,17,20,27]
private noncomputable def pos36 := box143 :: pos34
private noncomputable def neg36 := box143 :: neg17
private noncomputable def mask36 := fullMask 1 box143 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box143 ||| a) eq34
private noncomputable def box144 : List (Fin 29) := [2,10,12,15,18,21,26]
private noncomputable def box145 : List (Fin 29) := [2,7,14,16,20,21,26]
private noncomputable def box146 : List (Fin 29) := [3,6,13,15,19,22,25]
private noncomputable def box147 : List (Fin 29) := [3,7,13,14,18,22,25]
private noncomputable def box148 : List (Fin 29) := [2,6,11,15,20,24,26]
private noncomputable def box149 : List (Fin 29) := [2,6,14,16,21,24,25]
private noncomputable def box150 : List (Fin 29) := [3,7,11,13,16,24,26]
private noncomputable def box151 : List (Fin 29) := [3,5,14,16,18,22,26]
private noncomputable def box152 : List (Fin 29) := [2,7,12,15,18,23,26]
private noncomputable def box153 : List (Fin 29) := [3,8,12,15,18,22,24]
private noncomputable def box154 : List (Fin 29) := [4,7,12,14,16,22,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(29,box58),(203,box143),(29,box144),(29,box145),(174,box25),(29,box146),(87,box147),(58,box148),(58,box149),(29,box150),(29,box151),(29,box152),(29,box153),(29,box154)] [] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box155 : List (Fin 29) := [1,2,7,14,18,26,27]
private noncomputable def pos38 := box155 :: pos36
private noncomputable def neg38 := box155 :: neg17
private noncomputable def mask38 := fullMask 1 box155 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box155 ||| a) eq36
private noncomputable def box156 : List (Fin 29) := [3,9,12,14,16,22,25]
private noncomputable def box157 : List (Fin 29) := [5,6,11,16,19,21,24]
private noncomputable def box158 : List (Fin 29) := [5,9,12,13,16,21,24]
private noncomputable def box159 : List (Fin 29) := [5,11,13,15,17,21,22]
private noncomputable def box160 : List (Fin 29) := [3,6,12,15,19,22,25]
private noncomputable def box161 : List (Fin 29) := [3,10,12,15,17,20,25]
private noncomputable def box162 : List (Fin 29) := [3,9,13,15,17,20,25]
private noncomputable def box163 : List (Fin 29) := [5,8,11,13,17,21,24]
private noncomputable def box164 : List (Fin 29) := [3,8,13,16,17,22,24]
private noncomputable def box165 : List (Fin 29) := [4,6,11,16,17,22,25]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(203,box155),(203,box25),(29,box156),(58,box157),(58,box158),(29,box159),(87,box160),(29,box161),(29,box162),(58,box163),(29,box164),(29,box165)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box166 : List (Fin 29) := [3,5,7,11,14,20,26]
private noncomputable def pos40 := box166 :: pos38
private noncomputable def neg40 := box166 :: neg17
private noncomputable def mask40 := fullMask 1 box166 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box166 ||| a) eq38
private noncomputable def box167 : List (Fin 29) := [1,5,13,17,22,24,27]
private noncomputable def box168 : List (Fin 29) := [1,12,14,18,20,22,25]
private noncomputable def box169 : List (Fin 29) := [1,12,16,17,20,22,25]
private noncomputable def box170 : List (Fin 29) := [2,6,13,16,18,21,27]
private noncomputable def box171 : List (Fin 29) := [2,6,12,16,17,22,27]
private noncomputable def box172 : List (Fin 29) := [2,6,12,16,20,24,25]
private noncomputable def box173 : List (Fin 29) := [2,9,13,15,20,22,24]
private noncomputable def box174 : List (Fin 29) := [2,6,15,17,19,23,25]
private noncomputable def box175 : List (Fin 29) := [1,8,15,18,20,24,25]
private noncomputable def box176 : List (Fin 29) := [2,8,13,16,18,22,25]
private noncomputable def box177 : List (Fin 29) := [2,8,12,15,18,23,25]
private noncomputable def box178 : List (Fin 29) := [1,9,13,15,17,24,27]
private noncomputable def box179 : List (Fin 29) := [1,4,15,18,21,25,27]
private noncomputable def box180 : List (Fin 29) := [4,6,13,16,18,21,24]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(319,box25),(58,box59),(406,box166),(29,box167),(87,box168),(29,box169),(29,box170),(87,box58),(145,box171),(29,box172),(29,box173),(29,box174),(58,box175),(87,box176),(58,box177),(116,box178),(29,box179),(58,box180)] [] 406
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box181 : List (Fin 29) := [1,4,6,10,16,22,28]
private noncomputable def pos42 := box181 :: pos40
private noncomputable def neg42 := box181 :: neg17
private noncomputable def mask42 := fullMask 1 box181 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box181 ||| a) eq40
private noncomputable def box182 : List (Fin 29) := [3,8,12,14,17,21,25]
private noncomputable def box183 : List (Fin 29) := [3,9,11,16,17,21,24]
private noncomputable def box184 : List (Fin 29) := [2,7,9,15,18,25,26]
private noncomputable def box185 : List (Fin 29) := [2,7,14,15,18,23,25]
private noncomputable def box186 : List (Fin 29) := [2,5,9,18,21,24,26]
private noncomputable def box187 : List (Fin 29) := [2,5,11,17,21,23,26]
private noncomputable def box188 : List (Fin 29) := [2,5,11,15,21,24,26]
private noncomputable def box189 : List (Fin 29) := [3,7,10,14,17,24,25]
private noncomputable def box190 : List (Fin 29) := [3,5,11,15,18,23,26]
private noncomputable def box191 : List (Fin 29) := [3,7,9,14,19,23,25]
private noncomputable def box192 : List (Fin 29) := [5,7,9,14,17,23,24]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(203,box181),(203,box59),(29,box182),(29,box183),(29,box184),(58,box185),(58,box186),(29,box187),(29,box188),(58,box189),(58,box190),(29,box191),(29,box192)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box193 : List (Fin 29) := [1,3,13,17,20,22,26]
private noncomputable def pos44 := box193 :: pos42
private noncomputable def neg44 := box193 :: neg17
private noncomputable def mask44 := fullMask 1 box193 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box193 ||| a) eq42
private noncomputable def box194 : List (Fin 29) := [2,6,7,16,19,25,27]
private noncomputable def box195 : List (Fin 29) := [4,6,11,14,17,21,25]
private noncomputable def box196 : List (Fin 29) := [2,7,9,14,18,22,27]
private noncomputable def box197 : List (Fin 29) := [2,6,11,15,17,22,27]
private noncomputable def box198 : List (Fin 29) := [2,7,11,15,16,22,27]
private noncomputable def box199 : List (Fin 29) := [2,8,14,15,18,21,25]
private noncomputable def box200 : List (Fin 29) := [4,7,12,14,16,21,24]
private noncomputable def box201 : List (Fin 29) := [2,5,11,15,17,24,27]
private noncomputable def box202 : List (Fin 29) := [2,5,10,15,19,23,27]
private noncomputable def box203 : List (Fin 29) := [5,7,11,13,15,21,25]
private noncomputable def box204 : List (Fin 29) := [4,6,9,12,18,24,25]
private noncomputable def box205 : List (Fin 29) := [2,6,11,14,18,24,26]
private noncomputable def box206 : List (Fin 29) := [4,7,11,15,16,21,24]
private noncomputable def box207 : List (Fin 29) := [5,7,9,12,18,21,25]
private noncomputable def box208 : List (Fin 29) := [4,6,11,13,16,23,25]
private noncomputable def box209 : List (Fin 29) := [3,5,8,15,18,23,27]
private noncomputable def box210 : List (Fin 29) := [5,6,12,15,16,20,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(174,box59),(232,box58),(377,box25),(580,box193),(29,box194),(29,box195),(174,box196),(116,box197),(29,box198),(29,box199),(58,box200),(29,box201),(29,box202),(116,box203),(58,box204),(174,box205),(58,box206),(145,box207),(29,box208),(29,box209),(174,box210)] [(145,box0)] 609
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box211 : List (Fin 29) := [3,7,9,12,16,20,24]
private noncomputable def pos46 := box211 :: pos44
private noncomputable def neg46 := box211 :: neg17
private noncomputable def mask46 := fullMask 1 box211 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box211 ||| a) eq44
private noncomputable def box212 : List (Fin 29) := [1,5,14,16,18,26,27]
private noncomputable def box213 : List (Fin 29) := [2,6,13,14,17,21,27]
private noncomputable def box214 : List (Fin 29) := [2,5,11,15,18,25,26]
private noncomputable def box215 : List (Fin 29) := [2,6,10,14,17,22,27]
private noncomputable def box216 : List (Fin 29) := [1,10,13,15,18,22,26]
private noncomputable def box217 : List (Fin 29) := [1,12,13,15,20,22,25]
private noncomputable def box218 : List (Fin 29) := [1,6,13,15,21,25,26]
private noncomputable def box219 : List (Fin 29) := [1,6,13,17,21,22,27]
private noncomputable def box220 : List (Fin 29) := [4,5,10,14,18,22,25]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(29,box212),(203,box25),(203,box211),(58,box213),(116,box214),(29,box215),(29,box216),(29,box217),(29,box218),(87,box219),(29,box220)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box221 : List (Fin 29) := [1,10,12,13,15,23,27]
private noncomputable def box222 : List (Fin 29) := [1,10,11,17,20,21,25]
private noncomputable def box223 : List (Fin 29) := [2,4,14,15,17,22,27]
private noncomputable def box224 : List (Fin 29) := [3,5,7,13,18,23,27]
private noncomputable def box225 : List (Fin 29) := [3,6,8,16,18,21,26]
private noncomputable def box226 : List (Fin 29) := [1,8,14,16,19,21,25]
private noncomputable def box227 : List (Fin 29) := [3,7,12,14,16,21,25]
private noncomputable def box228 : List (Fin 29) := [3,8,12,16,18,20,22]
private noncomputable def box229 : List (Fin 29) := [2,6,10,15,18,23,25]
private noncomputable def box230 : List (Fin 29) := [2,6,7,14,17,24,27]
private noncomputable def box231 : List (Fin 29) := [2,5,7,12,20,24,27]
private noncomputable def box232 : List (Fin 29) := [2,7,8,12,15,25,27]
private noncomputable def box233 : List (Fin 29) := [1,11,13,15,17,20,26]
private noncomputable def box234 : List (Fin 29) := [1,9,11,14,18,22,26]
private noncomputable def box235 : List (Fin 29) := [2,7,11,13,18,21,26]
private noncomputable def box236 : List (Fin 29) := [1,7,13,15,18,23,26]
private noncomputable def box237 : List (Fin 29) := [4,7,9,12,15,21,26]
private noncomputable def box238 : List (Fin 29) := [1,9,13,14,18,21,26]
private noncomputable def box239 : List (Fin 29) := [5,6,12,15,17,20,22]
private noncomputable def box240 : List (Fin 29) := [4,6,10,13,17,20,25]
private noncomputable def box241 : List (Fin 29) := [3,6,12,15,17,22,24]
private noncomputable def box242 : List (Fin 29) := [3,6,9,13,19,22,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(13862,box221),(27231,box222),(37845,box223),(10962,box224),(50663,box58),(58551,box25),(34510,box225),(14761,box226),(8468,box227),(812,box228),(3944,box229),(1160,box230),(44805,box231),(580,box232),(15254,box233),(13311,box234),(20880,box235),(21895,box236),(464,box237),(2900,box238),(2784,box239),(12354,box240),(12586,box241),(41876,box242)] [] 109214
private theorem checked48 : leaf48.checkCount tally 6 376740 mask46 pos46 neg17 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq46 checked48
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg17 := SignCertificate.splitExcludes box211 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg17 := SignCertificate.splitExcludes box193 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg17 := SignCertificate.splitExcludes box181 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg17 := SignCertificate.splitExcludes box166 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg17 := SignCertificate.splitExcludes box155 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg17 := SignCertificate.splitExcludes box143 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg17 := SignCertificate.splitExcludes box136 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg17 := SignCertificate.splitExcludes box127 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg17 := SignCertificate.splitExcludes box114 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg17 := SignCertificate.splitExcludes box108 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg17 := SignCertificate.splitExcludes box97 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg17 := SignCertificate.splitExcludes box84 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg17 := SignCertificate.splitExcludes box74 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg17 := SignCertificate.splitExcludes box65 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos14 neg17 := SignCertificate.splitExcludes box60 (by decide) ok20 ok19
private noncomputable def box243 : List (Fin 29) := [1,3,6,13,17,23,27]
private noncomputable def pos49 := box243 :: pos17
private noncomputable def neg49 := box243 :: neg16
private noncomputable def mask49 := fullMask 1 box243 ||| mask17
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box243 ||| a) eq17
private noncomputable def box244 : List (Fin 29) := [2,8,12,15,20,22,26]
private noncomputable def box245 : List (Fin 29) := [2,9,11,15,20,22,26]
private noncomputable def box246 : List (Fin 29) := [4,7,11,15,18,21,25]
private noncomputable def box247 : List (Fin 29) := [5,7,12,15,18,20,25]
private noncomputable def box248 : List (Fin 29) := [5,8,11,14,19,20,25]
private noncomputable def box249 : List (Fin 29) := [2,11,14,16,18,21,26]
private noncomputable def box250 : List (Fin 29) := [2,8,14,16,18,22,26]
private noncomputable def box251 : List (Fin 29) := [4,7,11,14,20,21,25]
private noncomputable def box252 : List (Fin 29) := [4,7,12,14,19,21,25]
private noncomputable def box253 : List (Fin 29) := [7,11,14,17,19,21,22]
private noncomputable def box254 : List (Fin 29) := [5,8,11,12,18,21,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(406,box243),(145,box25),(145,box244),(116,box245),(87,box246),(87,box247),(261,box58),(29,box248),(29,box92),(58,box249),(58,box250),(29,box251),(145,box252),(58,box253),(29,box254)] [] 406
private theorem checked50 : leaf50.checkCount tally 6 376740 mask17 pos17 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos17 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq17 checked50
private noncomputable def pos51 := box60 :: pos49
private noncomputable def neg51 := box60 :: neg16
private noncomputable def mask51 := fullMask 1 box60 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box60 ||| a) eq49
private noncomputable def box255 : List (Fin 29) := [2,5,13,16,18,24,27]
private noncomputable def box256 : List (Fin 29) := [3,8,10,15,18,20,27]
private noncomputable def box257 : List (Fin 29) := [5,7,9,14,18,20,27]
private noncomputable def box258 : List (Fin 29) := [3,5,9,16,19,23,27]
private noncomputable def box259 : List (Fin 29) := [3,5,14,18,20,23,25]
private noncomputable def box260 : List (Fin 29) := [3,5,9,15,20,23,27]
private noncomputable def box261 : List (Fin 29) := [3,8,14,16,18,22,24]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(203,box25),(29,box255),(377,box60),(29,box256),(29,box257),(29,box258),(29,box259),(87,box260),(29,box261)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box262 : List (Fin 29) := [0,1,6,10,16,23,28]
private noncomputable def pos53 := box262 :: pos51
private noncomputable def neg53 := box262 :: neg16
private noncomputable def mask53 := fullMask 1 box262 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box262 ||| a) eq51
private noncomputable def box263 : List (Fin 29) := [2,7,12,17,19,22,26]
private noncomputable def box264 : List (Fin 29) := [3,5,11,14,17,24,27]
private noncomputable def box265 : List (Fin 29) := [3,7,11,16,18,22,25]
private noncomputable def box266 : List (Fin 29) := [4,8,9,14,18,21,26]
private noncomputable def box267 : List (Fin 29) := [3,8,11,13,17,21,27]
private noncomputable def box268 : List (Fin 29) := [2,8,11,15,19,21,27]
private noncomputable def box269 : List (Fin 29) := [5,7,12,13,17,22,25]
private noncomputable def box270 : List (Fin 29) := [2,9,13,15,21,22,25]
private noncomputable def box271 : List (Fin 29) := [2,5,11,15,18,25,27]
private noncomputable def box272 : List (Fin 29) := [2,8,13,14,20,22,26]
private noncomputable def box273 : List (Fin 29) := [5,9,12,14,18,20,24]
private noncomputable def box274 : List (Fin 29) := [4,9,11,14,18,20,25]
private noncomputable def box275 : List (Fin 29) := [2,8,13,18,19,22,25]
private noncomputable def box276 : List (Fin 29) := [4,9,12,14,18,21,24]
private noncomputable def box277 : List (Fin 29) := [2,5,12,18,20,24,26]
private noncomputable def box278 : List (Fin 29) := [3,8,12,14,18,22,25]
private noncomputable def box279 : List (Fin 29) := [2,5,9,18,20,24,27]
private noncomputable def box280 : List (Fin 29) := [3,7,13,15,19,21,25]
private noncomputable def box281 : List (Fin 29) := [4,7,9,13,19,22,26]
private noncomputable def box282 : List (Fin 29) := [4,8,12,15,17,20,25]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(87,box263),(812,box262),(377,box264),(58,box265),(116,box266),(29,box267),(290,box268),(58,box269),(58,box270),(29,box271),(29,box272),(58,box273),(29,box274),(29,box275),(87,box276),(203,box277),(116,box278),(87,box279),(232,box280),(377,box281),(203,box282)] [] 812
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box283 : List (Fin 29) := [1,6,11,13,18,21,23]
private noncomputable def pos55 := box283 :: pos53
private noncomputable def neg55 := box283 :: neg16
private noncomputable def mask55 := fullMask 1 box283 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box283 ||| a) eq53
private noncomputable def box284 : List (Fin 29) := [2,7,12,14,16,26,27]
private noncomputable def box285 : List (Fin 29) := [3,5,11,16,19,21,27]
private noncomputable def box286 : List (Fin 29) := [3,5,9,14,17,26,27]
private noncomputable def box287 : List (Fin 29) := [3,5,9,16,20,24,26]
private noncomputable def box288 : List (Fin 29) := [3,8,13,15,17,20,26]
private noncomputable def box289 : List (Fin 29) := [3,5,13,16,17,25,26]
private noncomputable def box290 : List (Fin 29) := [4,7,9,14,16,22,27]
private noncomputable def box291 : List (Fin 29) := [2,5,14,16,17,25,27]
private noncomputable def box292 : List (Fin 29) := [2,4,12,17,19,25,27]
private noncomputable def box293 : List (Fin 29) := [3,4,15,16,20,22,27]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(58,box284),(435,box25),(1073,box283),(29,box285),(319,box286),(29,box287),(174,box288),(29,box289),(87,box290),(174,box58),(29,box291),(58,box292),(29,box293)] [] 609
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box294 : List (Fin 29) := [1,7,9,12,14,22,25]
private noncomputable def pos57 := box294 :: pos55
private noncomputable def neg57 := box294 :: neg16
private noncomputable def mask57 := fullMask 1 box294 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box294 ||| a) eq55
private noncomputable def box295 : List (Fin 29) := [3,6,14,15,18,21,26]
private noncomputable def box296 : List (Fin 29) := [3,6,12,16,18,20,27]
private noncomputable def box297 : List (Fin 29) := [2,5,12,16,18,24,27]
private noncomputable def box298 : List (Fin 29) := [2,5,11,17,19,23,27]
private noncomputable def box299 : List (Fin 29) := [2,5,11,14,20,24,27]
private noncomputable def box300 : List (Fin 29) := [2,5,13,17,20,24,26]
private noncomputable def box301 : List (Fin 29) := [2,11,15,16,17,20,27]
private noncomputable def box302 : List (Fin 29) := [5,6,12,16,17,20,26]
private noncomputable def box303 : List (Fin 29) := [3,5,10,17,20,21,27]
private noncomputable def box304 : List (Fin 29) := [4,10,11,15,17,21,24]
private noncomputable def box305 : List (Fin 29) := [3,11,12,16,18,21,24]
private noncomputable def box306 : List (Fin 29) := [2,6,11,15,18,23,27]
private noncomputable def box307 : List (Fin 29) := [2,6,11,16,17,24,27]
private noncomputable def box308 : List (Fin 29) := [2,6,13,17,20,21,27]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(899,box25),(1131,box294),(522,box295),(232,box296),(145,box297),(116,box298),(29,box299),(348,box300),(29,box301),(29,box302),(116,box58),(232,box303),(116,box304),(29,box305),(87,box306),(29,box307),(116,box308)] [] 1015
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box309 : List (Fin 29) := [1,5,6,14,16,22,27]
private noncomputable def pos59 := box309 :: pos57
private noncomputable def neg59 := box309 :: neg16
private noncomputable def mask59 := fullMask 1 box309 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box309 ||| a) eq57
private noncomputable def box310 : List (Fin 29) := [2,10,13,15,18,21,26]
private noncomputable def box311 : List (Fin 29) := [3,8,13,16,18,20,25]
private noncomputable def box312 : List (Fin 29) := [7,10,12,13,17,20,24]
private noncomputable def box313 : List (Fin 29) := [3,7,12,17,18,21,25]
private noncomputable def box314 : List (Fin 29) := [3,7,11,13,17,24,26]
private noncomputable def box315 : List (Fin 29) := [2,9,11,15,20,24,25]
private noncomputable def box316 : List (Fin 29) := [2,9,12,15,20,21,26]
private noncomputable def box317 : List (Fin 29) := [3,9,11,13,18,24,25]
private noncomputable def box318 : List (Fin 29) := [2,7,13,15,18,23,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(203,box309),(203,box25),(29,box310),(29,box311),(29,box312),(87,box313),(58,box314),(58,box315),(87,box316),(29,box317),(29,box318)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box319 : List (Fin 29) := [3,5,7,11,15,17,25]
private noncomputable def pos61 := box319 :: pos59
private noncomputable def neg61 := box319 :: neg16
private noncomputable def mask61 := fullMask 1 box319 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box319 ||| a) eq59
private noncomputable def box320 : List (Fin 29) := [1,6,14,17,21,24,27]
private noncomputable def box321 : List (Fin 29) := [1,11,14,16,20,22,27]
private noncomputable def box322 : List (Fin 29) := [2,9,13,16,18,21,26]
private noncomputable def box323 : List (Fin 29) := [2,12,13,16,19,20,26]
private noncomputable def box324 : List (Fin 29) := [1,9,12,18,21,24,26]
private noncomputable def box325 : List (Fin 29) := [1,11,13,17,22,23,26]
private noncomputable def box326 : List (Fin 29) := [2,6,12,14,21,22,27]
private noncomputable def box327 : List (Fin 29) := [2,6,12,18,20,22,26]
private noncomputable def box328 : List (Fin 29) := [2,6,13,16,21,22,26]
private noncomputable def box329 : List (Fin 29) := [2,9,12,14,19,22,26]
private noncomputable def box330 : List (Fin 29) := [2,9,14,17,21,22,24]
private noncomputable def box331 : List (Fin 29) := [1,9,12,16,19,24,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(290,box320),(957,box25),(1160,box319),(145,box321),(87,box322),(174,box323),(145,box324),(116,box325),(261,box326),(87,box327),(87,box328),(174,box329),(145,box330),(319,box331),(58,box58)] [] 1015
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box332 : List (Fin 29) := [3,7,9,12,14,18,21]
private noncomputable def pos63 := box332 :: pos61
private noncomputable def neg63 := box332 :: neg16
private noncomputable def mask63 : Nat := unionDigits% 29 1 1 mask17 [1,3,6,13,17,23,27] [1,6,11,13,16,21,25] [0,1,6,10,16,23,28] [1,6,11,13,18,21,23] [1,7,9,12,14,22,25] [1,5,6,14,16,22,27] [3,5,7,11,15,17,25] [3,7,9,12,14,18,21]
private theorem cached63 : fullMask 1 box332 ||| mask61 = mask63 := by decide +kernel
private theorem eq63 : fullUnion 1 pos63 = mask63 := (congrArg (fun a => fullMask 1 box332 ||| a) eq61).trans cached63
private noncomputable def box333 : List (Fin 29) := [1,6,12,16,20,26,27]
private noncomputable def box334 : List (Fin 29) := [2,5,11,15,21,25,26]
private noncomputable def box335 : List (Fin 29) := [1,5,14,16,22,25,27]
private noncomputable def box336 : List (Fin 29) := [2,6,13,17,20,24,25]
private noncomputable def box337 : List (Fin 29) := [2,5,12,16,19,25,26]
private noncomputable def box338 : List (Fin 29) := [1,6,13,16,22,24,27]
private noncomputable def box339 : List (Fin 29) := [1,9,15,16,20,24,26]
private noncomputable def box340 : List (Fin 29) := [2,6,11,16,20,23,26]
private noncomputable def box341 : List (Fin 29) := [2,5,13,15,17,25,27]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(29,box333),(174,box25),(232,box332),(29,box334),(87,box335),(29,box58),(29,box336),(29,box337),(58,box338),(29,box339),(87,box340),(29,box341)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box342 : List (Fin 29) := [2,5,6,12,16,21,26]
private noncomputable def pos65 := box342 :: pos63
private noncomputable def neg65 := box342 :: neg16
private noncomputable def mask65 := fullMask 1 box342 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box342 ||| a) eq63
private noncomputable def box343 : List (Fin 29) := [1,6,11,17,20,25,27]
private noncomputable def box344 : List (Fin 29) := [3,11,13,14,18,20,25]
private noncomputable def box345 : List (Fin 29) := [3,9,13,15,18,21,24]
private noncomputable def box346 : List (Fin 29) := [1,11,13,15,18,24,27]
private noncomputable def box347 : List (Fin 29) := [3,8,11,14,18,22,25]
private noncomputable def box348 : List (Fin 29) := [1,9,14,18,22,24,25]
private noncomputable def box349 : List (Fin 29) := [6,8,11,14,17,20,24]
private noncomputable def box350 : List (Fin 29) := [1,8,14,17,18,24,27]
private noncomputable def box351 : List (Fin 29) := [1,9,11,15,20,24,27]
private noncomputable def box352 : List (Fin 29) := [1,7,14,17,20,23,27]
private noncomputable def box353 : List (Fin 29) := [3,7,13,15,17,22,25]
private noncomputable def box354 : List (Fin 29) := [1,8,14,18,20,22,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(29,box343),(406,box25),(435,box342),(87,box344),(29,box345),(58,box346),(58,box347),(29,box348),(58,box349),(58,box350),(116,box351),(58,box352),(203,box353),(58,box354)] [] 406
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box355 : List (Fin 29) := [1,3,7,9,15,26,27]
private noncomputable def pos67 := box355 :: pos65
private noncomputable def neg67 := box355 :: neg16
private noncomputable def mask67 := fullMask 1 box355 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box355 ||| a) eq65
private noncomputable def box356 : List (Fin 29) := [2,5,13,18,21,24,25]
private noncomputable def box357 : List (Fin 29) := [2,10,13,18,20,21,24]
private noncomputable def box358 : List (Fin 29) := [2,8,14,17,19,21,25]
private noncomputable def box359 : List (Fin 29) := [2,10,12,16,19,21,25]
private noncomputable def box360 : List (Fin 29) := [5,6,14,17,20,21,23]
private noncomputable def box361 : List (Fin 29) := [5,6,11,15,18,22,24]
private noncomputable def box362 : List (Fin 29) := [5,6,13,16,17,22,24]
private noncomputable def box363 : List (Fin 29) := [4,6,13,17,18,21,24]
private noncomputable def box364 : List (Fin 29) := [4,6,11,14,18,22,25]
private noncomputable def box365 : List (Fin 29) := [5,6,11,14,17,22,25]
private noncomputable def box366 : List (Fin 29) := [2,11,14,16,17,22,25]
private noncomputable def box367 : List (Fin 29) := [6,12,13,14,16,20,23]
private noncomputable def box368 : List (Fin 29) := [5,10,13,16,18,20,22]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(1218,box355),(957,box25),(145,box58),(116,box8),(58,box356),(522,box357),(145,box358),(203,box359),(87,box360),(145,box361),(29,box362),(203,box363),(58,box364),(464,box365),(290,box366),(174,box367),(232,box368)] [] 1218
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box369 : List (Fin 29) := [0,4,5,10,13,21,28]
private noncomputable def pos69 := box369 :: pos67
private noncomputable def neg69 := box369 :: neg16
private noncomputable def mask69 := fullMask 1 box369 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box369 ||| a) eq67
private noncomputable def box370 : List (Fin 29) := [2,6,9,16,20,22,27]
private noncomputable def box371 : List (Fin 29) := [2,6,9,15,19,23,27]
private noncomputable def box372 : List (Fin 29) := [3,6,9,15,19,22,26]
private noncomputable def box373 : List (Fin 29) := [3,7,11,15,17,23,25]
private noncomputable def box374 : List (Fin 29) := [3,7,14,16,18,20,25]
private noncomputable def box375 : List (Fin 29) := [1,8,14,15,18,24,27]
private noncomputable def box376 : List (Fin 29) := [1,8,12,17,20,24,26]
private noncomputable def box377 : List (Fin 29) := [2,9,11,16,19,22,25]
private noncomputable def box378 : List (Fin 29) := [2,7,11,14,18,22,27]
private noncomputable def box379 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box380 : List (Fin 29) := [3,7,12,16,18,22,24]
private noncomputable def box381 : List (Fin 29) := [1,6,12,16,19,25,27]
private noncomputable def box382 : List (Fin 29) := [1,7,14,16,19,23,27]
private noncomputable def box383 : List (Fin 29) := [6,8,12,14,16,20,24]
private noncomputable def box384 : List (Fin 29) := [1,8,12,15,20,23,27]
private noncomputable def box385 : List (Fin 29) := [3,6,11,17,18,22,25]
private noncomputable def box386 : List (Fin 29) := [6,9,11,14,17,20,23]
private noncomputable def box387 : List (Fin 29) := [3,6,9,14,18,24,26]
private noncomputable def box388 : List (Fin 29) := [6,8,9,14,18,20,25]
private noncomputable def box389 : List (Fin 29) := [2,8,11,15,17,23,26]
private noncomputable def box390 : List (Fin 29) := [6,7,11,15,16,20,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(145,box370),(1421,box371),(580,box372),(5075,box369),(1131,box373),(725,box374),(145,box375),(2697,box376),(203,box176),(1363,box377),(1131,box378),(261,box379),(783,box380),(348,box381),(1102,box382),(203,box383),(783,box384),(609,box385),(87,box386),(1247,box387),(232,box388),(551,box389),(203,box390)] [] 5075
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box391 : List (Fin 29) := [0,11,14,16,18,20,25]
private noncomputable def pos71 := box391 :: pos69
private noncomputable def neg71 := box391 :: neg16
private noncomputable def mask71 := fullMask 1 box391 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box391 ||| a) eq69
private noncomputable def box392 : List (Fin 29) := [2,6,9,12,15,20,26]
private noncomputable def pos72 := box392 :: pos69
private noncomputable def neg72 := box392 :: neg71
private noncomputable def mask72 := fullMask 1 box392 ||| mask69
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box392 ||| a) eq69
private noncomputable def box393 : List (Fin 29) := [3,6,11,14,16,22,27]
private noncomputable def box394 : List (Fin 29) := [3,5,12,14,17,22,27]
private noncomputable def box395 : List (Fin 29) := [5,7,10,14,17,22,24]
private noncomputable def box396 : List (Fin 29) := [3,7,11,13,18,24,25]
private noncomputable def box397 : List (Fin 29) := [1,5,13,17,21,24,27]
private noncomputable def box398 : List (Fin 29) := [3,7,11,15,18,21,25]
private noncomputable def box399 : List (Fin 29) := [3,7,13,16,17,21,25]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(203,box25),(58,box391),(29,box393),(29,box394),(203,box392),(29,box395),(29,box396),(145,box397),(58,box398),(58,box399)] [] 203
private theorem checked73 : leaf73.checkCount tally 6 376740 mask69 pos69 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos69 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq69 checked73
private noncomputable def box400 : List (Fin 29) := [2,4,8,14,18,21,25]
private noncomputable def pos74 := box400 :: pos72
private noncomputable def neg74 := box400 :: neg71
private noncomputable def mask74 := fullMask 1 box400 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box400 ||| a) eq72
private noncomputable def box401 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def box402 : List (Fin 29) := [1,6,11,16,20,24,27]
private noncomputable def box403 : List (Fin 29) := [1,6,12,15,20,24,27]
private noncomputable def box404 : List (Fin 29) := [3,7,12,13,17,22,26]
private noncomputable def box405 : List (Fin 29) := [3,6,13,15,16,23,26]
private noncomputable def box406 : List (Fin 29) := [6,7,11,14,17,22,23]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(145,box25),(203,box400),(58,box401),(58,box402),(87,box403),(116,box404),(58,box391),(29,box405),(58,box58),(29,box406)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box407 : List (Fin 29) := [1,3,6,20,21,22,26]
private noncomputable def pos76 := box407 :: pos74
private noncomputable def neg76 := box407 :: neg71
private noncomputable def mask76 := fullMask 1 box407 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box407 ||| a) eq74
private noncomputable def box408 : List (Fin 29) := [2,5,10,14,18,25,27]
private noncomputable def box409 : List (Fin 29) := [6,9,11,14,15,17,27]
private noncomputable def box410 : List (Fin 29) := [6,7,11,14,15,23,24]
private noncomputable def box411 : List (Fin 29) := [4,7,13,14,15,22,25]
private noncomputable def box412 : List (Fin 29) := [4,8,11,15,18,19,24]
private noncomputable def box413 : List (Fin 29) := [5,9,11,13,17,19,24]
private noncomputable def box414 : List (Fin 29) := [2,8,12,15,17,24,25]
private noncomputable def box415 : List (Fin 29) := [2,8,12,14,17,21,27]
private noncomputable def box416 : List (Fin 29) := [2,7,12,13,17,23,27]
private noncomputable def box417 : List (Fin 29) := [5,7,11,13,15,19,27]
private noncomputable def box418 : List (Fin 29) := [4,8,11,13,14,23,26]
private noncomputable def box419 : List (Fin 29) := [4,9,12,14,15,19,26]
private noncomputable def box420 : List (Fin 29) := [5,9,12,13,17,18,25]
private noncomputable def box421 : List (Fin 29) := [5,7,12,14,16,19,25]
private noncomputable def box422 : List (Fin 29) := [4,8,14,15,17,18,25]
private noncomputable def box423 : List (Fin 29) := [5,8,11,15,17,18,25]
private noncomputable def box424 : List (Fin 29) := [3,7,11,14,15,22,27]
private noncomputable def box425 : List (Fin 29) := [5,9,10,14,15,18,27]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(1450,box408),(174,box409),(2552,box391),(6322,box58),(3625,box25),(9657,box407),(145,box410),(812,box411),(2494,box412),(232,box413),(754,box414),(290,box415),(7453,box416),(145,box417),(174,box418),(2378,box419),(696,box420),(1073,box421),(464,box422),(2146,box423),(290,box424),(145,box425)] [(2262,box0)] 9947
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box426 : List (Fin 29) := [1,3,7,14,20,25,27]
private noncomputable def pos78 := box426 :: pos76
private noncomputable def neg78 := box426 :: neg71
private noncomputable def mask78 := fullMask 1 box426 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box426 ||| a) eq76
private noncomputable def box427 : List (Fin 29) := [4,6,11,16,17,19,26]
private noncomputable def box428 : List (Fin 29) := [4,9,12,13,17,21,23]
private noncomputable def box429 : List (Fin 29) := [6,8,11,13,17,20,23]
private noncomputable def box430 : List (Fin 29) := [2,6,11,13,17,24,27]
private noncomputable def box431 : List (Fin 29) := [2,6,12,13,20,22,27]
private noncomputable def box432 : List (Fin 29) := [4,6,12,13,18,21,25]
private noncomputable def box433 : List (Fin 29) := [3,6,11,13,18,22,26]
private noncomputable def box434 : List (Fin 29) := [2,9,12,16,18,22,24]
private noncomputable def box435 : List (Fin 29) := [4,6,11,15,17,22,24]
private noncomputable def box436 : List (Fin 29) := [5,8,12,14,17,21,22]
private noncomputable def box437 : List (Fin 29) := [5,8,13,16,17,19,22]
private noncomputable def box438 : List (Fin 29) := [5,8,11,14,18,21,22]
private noncomputable def box439 : List (Fin 29) := [5,9,12,15,17,19,22]
private noncomputable def box440 : List (Fin 29) := [2,7,13,16,18,21,26]
private noncomputable def box441 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box442 : List (Fin 29) := [2,8,12,15,18,21,26]
private noncomputable def box443 : List (Fin 29) := [5,6,11,14,18,21,24]
private noncomputable def box444 : List (Fin 29) := [1,11,13,17,18,22,26]
private noncomputable def box445 : List (Fin 29) := [2,11,13,16,17,22,24]
private noncomputable def box446 : List (Fin 29) := [2,5,12,16,18,22,27]
private noncomputable def box447 : List (Fin 29) := [2,6,13,16,20,22,25]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(667,box58),(551,box25),(1073,box426),(58,box427),(290,box428),(58,box429),(29,box430),(87,box431),(87,box432),(145,box433),(87,box434),(232,box435),(58,box436),(116,box437),(29,box438),(174,box439),(145,box440),(319,box441),(406,box442),(145,box443),(145,box444),(58,box445),(29,box446),(58,box447)] [] 1218
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box448 : List (Fin 29) := [3,5,9,13,14,21,27]
private noncomputable def pos80 := box448 :: pos78
private noncomputable def neg80 := box448 :: neg71
private noncomputable def mask80 : Nat := unionDigits% 29 1 1 mask63 [2,5,6,12,16,21,26] [1,3,7,9,15,26,27] [0,4,5,10,13,21,28] [2,6,9,12,15,20,26] [2,4,8,14,18,21,25] [1,3,6,20,21,22,26] [1,3,7,14,20,25,27] [3,5,9,13,14,21,27]
private theorem cached80 : fullMask 1 box448 ||| mask78 = mask80 := by decide +kernel
private theorem eq80 : fullUnion 1 pos80 = mask80 := (congrArg (fun a => fullMask 1 box448 ||| a) eq78).trans cached80
private noncomputable def box449 : List (Fin 29) := [2,8,13,16,18,21,24]
private noncomputable def box450 : List (Fin 29) := [2,6,14,16,17,22,26]
private noncomputable def box451 : List (Fin 29) := [2,6,12,15,18,22,26]
private noncomputable def box452 : List (Fin 29) := [2,6,11,17,20,22,25]
private noncomputable def box453 : List (Fin 29) := [1,7,11,17,19,24,26]
private noncomputable def box454 : List (Fin 29) := [1,7,12,15,19,24,26]
private noncomputable def box455 : List (Fin 29) := [2,7,12,15,18,22,25]
private noncomputable def box456 : List (Fin 29) := [4,6,11,15,17,20,24]
private noncomputable def box457 : List (Fin 29) := [1,6,11,17,20,25,26]
private noncomputable def box458 : List (Fin 29) := [3,6,12,16,17,22,24]
private noncomputable def box459 : List (Fin 29) := [1,7,11,16,18,23,27]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(29,box391),(174,box25),(29,box58),(174,box448),(29,box449),(29,box450),(29,box451),(29,box452),(29,box453),(58,box454),(87,box455),(29,box456),(58,box457),(29,box458),(29,box459)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box460 : List (Fin 29) := [1,11,13,14,19,21,25]
private noncomputable def box461 : List (Fin 29) := [2,5,6,16,20,25,27]
private noncomputable def box462 : List (Fin 29) := [5,7,9,14,18,20,22]
private noncomputable def box463 : List (Fin 29) := [2,3,9,18,22,25,26]
private noncomputable def box464 : List (Fin 29) := [2,3,14,16,21,23,26]
private noncomputable def box465 : List (Fin 29) := [2,3,13,16,22,23,26]
private noncomputable def box466 : List (Fin 29) := [4,7,10,13,16,18,25]
private noncomputable def box467 : List (Fin 29) := [4,6,11,13,16,19,25]
private noncomputable def box468 : List (Fin 29) := [4,6,10,13,17,19,25]
private noncomputable def box469 : List (Fin 29) := [3,7,12,14,15,20,26]
private noncomputable def box470 : List (Fin 29) := [3,7,12,15,18,21,22]
private noncomputable def box471 : List (Fin 29) := [3,7,11,15,19,21,22]
private noncomputable def box472 : List (Fin 29) := [3,7,12,14,17,19,24]
private noncomputable def box473 : List (Fin 29) := [1,6,12,17,19,22,26]
private noncomputable def box474 : List (Fin 29) := [1,6,8,16,22,25,26]
private noncomputable def box475 : List (Fin 29) := [1,4,9,15,22,25,27]
private noncomputable def box476 : List (Fin 29) := [1,5,9,15,21,24,27]
private noncomputable def box477 : List (Fin 29) := [1,6,9,15,17,26,27]
private noncomputable def box478 : List (Fin 29) := [2,5,11,13,17,23,27]
private noncomputable def box479 : List (Fin 29) := [2,6,12,13,18,22,26]
private noncomputable def box480 : List (Fin 29) := [2,8,12,14,17,20,25]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(3741,box460),(1856,box461),(1740,box462),(261,box463),(3045,box464),(348,box465),(1914,box466),(1566,box467),(812,box468),(4466,box58),(12180,box25),(580,box469),(5597,box470),(2146,box471),(4669,box472),(1131,box473),(3451,box474),(174,box475),(2117,box476),(6032,box477),(6467,box478),(1798,box479),(2871,box480)] [] 16646
private theorem checked82 : leaf82.checkCount tally 6 376740 mask80 pos80 neg71 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq80 checked82
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg71 := SignCertificate.splitExcludes box448 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg71 := SignCertificate.splitExcludes box426 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg71 := SignCertificate.splitExcludes box407 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg71 := SignCertificate.splitExcludes box400 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.splitExcludes box392 (by decide) ok74 ok73
private noncomputable def box481 : List (Fin 29) := [3,5,6,13,16,20,26]
private noncomputable def pos83 := box481 :: pos71
private noncomputable def neg83 := box481 :: neg16
private noncomputable def mask83 := fullMask 1 box481 ||| mask71
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box481 ||| a) eq71
private noncomputable def box482 : List (Fin 29) := [4,7,11,16,17,20,24]
private noncomputable def box483 : List (Fin 29) := [4,7,11,14,17,21,24]
private noncomputable def box484 : List (Fin 29) := [1,7,12,17,21,22,27]
private noncomputable def box485 : List (Fin 29) := [2,9,11,14,18,24,25]
private noncomputable def box486 : List (Fin 29) := [2,8,11,17,20,21,25]
private noncomputable def box487 : List (Fin 29) := [2,7,10,15,20,24,25]
private noncomputable def box488 : List (Fin 29) := [2,9,14,15,17,22,25]
private noncomputable def box489 : List (Fin 29) := [2,9,12,15,17,21,26]
private noncomputable def box490 : List (Fin 29) := [1,9,11,15,18,24,27]
private noncomputable def box491 : List (Fin 29) := [6,7,12,14,18,19,24]
private noncomputable def box492 : List (Fin 29) := [7,9,12,15,18,19,22]
private noncomputable def box493 : List (Fin 29) := [2,7,12,15,18,20,27]
private noncomputable def box494 : List (Fin 29) := [1,10,14,18,19,24,25]
private noncomputable def box495 : List (Fin 29) := [3,7,12,15,18,20,25]
private noncomputable def box496 : List (Fin 29) := [2,11,12,14,18,22,25]
private noncomputable def box497 : List (Fin 29) := [1,7,14,18,22,24,25]
private noncomputable def box498 : List (Fin 29) := [1,9,13,17,21,24,25]
private noncomputable def box499 : List (Fin 29) := [1,7,12,14,20,24,27]
private noncomputable def box500 : List (Fin 29) := [1,7,12,15,20,23,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(638,box58),(7279,box25),(493,box482),(145,box483),(2668,box484),(7743,box481),(1247,box485),(638,box486),(522,box487),(2668,box488),(174,box489),(2784,box490),(261,box491),(232,box492),(725,box493),(145,box494),(174,box495),(1943,box496),(406,box497),(174,box498),(1102,box499),(638,box500)] [] 7917
private theorem checked84 : leaf84.checkCount tally 6 376740 mask71 pos71 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos71 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq71 checked84
private noncomputable def box501 : List (Fin 29) := [2,5,12,14,17,20,24]
private noncomputable def pos85 := box501 :: pos83
private noncomputable def neg85 := box501 :: neg16
private noncomputable def mask85 := fullMask 1 box501 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box501 ||| a) eq83
private noncomputable def box502 : List (Fin 29) := [3,6,11,15,16,21,27]
private noncomputable def box503 : List (Fin 29) := [1,8,11,16,20,22,27]
private noncomputable def box504 : List (Fin 29) := [1,7,9,14,22,25,27]
private noncomputable def box505 : List (Fin 29) := [4,7,10,12,16,22,26]
private noncomputable def box506 : List (Fin 29) := [3,7,9,15,18,21,26]
private noncomputable def box507 : List (Fin 29) := [1,6,12,16,21,25,26]
private noncomputable def box508 : List (Fin 29) := [3,7,11,13,18,21,26]
private noncomputable def box509 : List (Fin 29) := [1,6,9,16,22,24,27]
private noncomputable def box510 : List (Fin 29) := [1,9,12,15,18,23,27]
private noncomputable def box511 : List (Fin 29) := [1,6,11,15,19,25,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(174,box25),(232,box501),(29,box502),(29,box58),(29,box503),(29,box504),(29,box505),(58,box506),(29,box507),(87,box508),(58,box509),(29,box510),(29,box511)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box512 : List (Fin 29) := [1,5,9,13,19,22,27]
private noncomputable def pos87 := box512 :: pos85
private noncomputable def neg87 := box512 :: neg16
private noncomputable def mask87 := fullMask 1 box512 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box512 ||| a) eq85
private noncomputable def box513 : List (Fin 29) := [3,8,11,15,16,20,26]
private noncomputable def box514 : List (Fin 29) := [2,7,12,15,18,21,26]
private noncomputable def box515 : List (Fin 29) := [3,6,11,14,17,24,25]
private noncomputable def box516 : List (Fin 29) := [3,7,11,15,17,21,25]
private noncomputable def box517 : List (Fin 29) := [2,4,14,16,18,25,26]
private noncomputable def box518 : List (Fin 29) := [2,10,14,16,18,21,24]
private noncomputable def box519 : List (Fin 29) := [3,7,12,15,18,21,24]
private noncomputable def box520 : List (Fin 29) := [6,7,13,14,16,18,25]
private noncomputable def box521 : List (Fin 29) := [2,6,12,16,17,23,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(29,box513),(29,box58),(174,box25),(87,box514),(203,box512),(87,box515),(58,box516),(29,box517),(29,box518),(29,box519),(29,box520),(58,box521)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box522 : List (Fin 29) := [3,7,12,13,15,20,25]
private noncomputable def pos89 := box522 :: pos87
private noncomputable def neg89 := box522 :: neg16
private noncomputable def mask89 : Nat := unionDigits% 29 1 1 mask63 [2,5,6,12,16,21,26] [1,3,7,9,15,26,27] [0,4,5,10,13,21,28] [0,11,14,16,18,20,25] [3,5,6,13,16,20,26] [2,5,12,14,17,20,24] [1,5,9,13,19,22,27] [3,7,12,13,15,20,25]
private theorem cached89 : fullMask 1 box522 ||| mask87 = mask89 := by decide +kernel
private theorem eq89 : fullUnion 1 pos89 = mask89 := (congrArg (fun a => fullMask 1 box522 ||| a) eq87).trans cached89
private noncomputable def box523 : List (Fin 29) := [2,7,12,15,17,21,26]
private noncomputable def box524 : List (Fin 29) := [1,6,13,18,21,23,25]
private noncomputable def box525 : List (Fin 29) := [1,9,14,17,18,21,26]
private noncomputable def box526 : List (Fin 29) := [2,5,12,17,20,21,26]
private noncomputable def box527 : List (Fin 29) := [2,5,11,15,20,22,26]
private noncomputable def box528 : List (Fin 29) := [2,6,13,14,18,22,26]
private noncomputable def box529 : List (Fin 29) := [2,6,11,14,17,22,27]
private noncomputable def box530 : List (Fin 29) := [2,7,10,16,18,22,25]
private noncomputable def box531 : List (Fin 29) := [1,6,11,16,18,24,27]
private noncomputable def box532 : List (Fin 29) := [1,7,11,16,19,22,27]
private noncomputable def box533 : List (Fin 29) := [2,6,8,16,18,22,27]
private noncomputable def box534 : List (Fin 29) := [4,6,11,15,16,21,24]
private noncomputable def box535 : List (Fin 29) := [3,6,9,14,18,21,26]
private noncomputable def box536 : List (Fin 29) := [1,4,11,17,20,24,27]
private noncomputable def box537 : List (Fin 29) := [1,5,9,17,21,24,27]
private noncomputable def box538 : List (Fin 29) := [5,8,12,14,16,19,22]
private noncomputable def box539 : List (Fin 29) := [2,8,11,15,18,21,25]
private noncomputable def box540 : List (Fin 29) := [1,5,11,16,22,24,26]
private noncomputable def box541 : List (Fin 29) := [2,7,9,16,19,21,26]
private noncomputable def box542 : List (Fin 29) := [2,4,12,16,19,23,26]
private noncomputable def box543 : List (Fin 29) := [2,5,8,16,18,23,27]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(1711,box58),(6815,box25),(203,box523),(6844,box522),(580,box524),(1653,box525),(261,box526),(812,box527),(1421,box528),(2784,box529),(986,box530),(1160,box531),(29,box532),(348,box533),(551,box534),(1682,box535),(609,box536),(3016,box537),(667,box538),(116,box539),(1479,box540),(464,box541),(551,box542),(580,box543)] [] 8526
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box544 : List (Fin 29) := [1,6,12,16,19,22,25]
private noncomputable def box545 : List (Fin 29) := [1,6,12,15,20,21,26]
private noncomputable def box546 : List (Fin 29) := [1,6,12,14,20,21,27]
private noncomputable def box547 : List (Fin 29) := [1,6,11,17,19,22,25]
private noncomputable def box548 : List (Fin 29) := [2,6,8,10,13,21,28]
private noncomputable def box549 : List (Fin 29) := [2,4,5,14,21,24,27]
private noncomputable def box550 : List (Fin 29) := [2,4,5,12,15,24,28]
private noncomputable def box551 : List (Fin 29) := [7,8,13,14,15,17,20]
private noncomputable def box552 : List (Fin 29) := [7,8,12,14,17,18,19]
private noncomputable def box553 : List (Fin 29) := [7,9,10,13,15,18,20]
private noncomputable def box554 : List (Fin 29) := [0,9,12,16,17,20,28]
private noncomputable def box555 : List (Fin 29) := [5,6,7,10,12,23,27]
private noncomputable def box556 : List (Fin 29) := [4,7,8,11,12,24,26]
private noncomputable def box557 : List (Fin 29) := [0,7,10,11,23,26,27]
private noncomputable def box558 : List (Fin 29) := [2,3,9,16,18,24,26]
private noncomputable def box559 : List (Fin 29) := [2,3,12,14,21,24,25]
private noncomputable def box560 : List (Fin 29) := [1,4,8,17,20,23,27]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(638,box544),(1624,box545),(522,box546),(1305,box547),(87,box548),(2117,box549),(348,box550),(290,box551),(493,box552),(2146,box553),(2001,box554),(1015,box555),(580,box556),(435,box557),(2436,box558),(1363,box559),(986,box560),(2639,box25)] [] 5075
private theorem checked91 : leaf91.checkCount tally 6 376740 mask89 pos89 neg16 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq89 checked91
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg16 := SignCertificate.splitExcludes box522 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg16 := SignCertificate.splitExcludes box512 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg16 := SignCertificate.splitExcludes box501 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos71 neg16 := SignCertificate.splitExcludes box481 (by decide) ok85 ok84
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg16 := SignCertificate.splitExcludes box391 (by decide) ok83 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg16 := SignCertificate.splitExcludes box369 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg16 := SignCertificate.splitExcludes box355 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg16 := SignCertificate.splitExcludes box342 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg16 := SignCertificate.splitExcludes box332 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg16 := SignCertificate.splitExcludes box319 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg16 := SignCertificate.splitExcludes box309 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg16 := SignCertificate.splitExcludes box294 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg16 := SignCertificate.splitExcludes box283 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg16 := SignCertificate.splitExcludes box262 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg16 := SignCertificate.splitExcludes box60 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos17 neg16 := SignCertificate.splitExcludes box243 (by decide) ok51 ok50
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.splitExcludes box59 (by decide) ok49 ok18
private noncomputable def box561 : List (Fin 29) := [3,5,7,11,13,18,25]
private noncomputable def pos92 := box561 :: pos16
private noncomputable def neg92 := box561 :: neg7
private noncomputable def mask92 := fullMask 1 box561 ||| mask16
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box561 ||| a) eq16
private noncomputable def box562 : List (Fin 29) := [2,6,13,15,21,23,26]
private noncomputable def box563 : List (Fin 29) := [2,6,12,16,19,24,26]
private noncomputable def box564 : List (Fin 29) := [2,10,12,14,17,24,26]
private noncomputable def box565 : List (Fin 29) := [2,11,14,17,21,22,24]
private noncomputable def box566 : List (Fin 29) := [2,10,13,16,17,22,26]
private noncomputable def box567 : List (Fin 29) := [1,6,13,17,22,24,27]
private noncomputable def box568 : List (Fin 29) := [2,6,12,17,20,21,27]
private noncomputable def box569 : List (Fin 29) := [1,9,14,17,20,24,26]
private noncomputable def box570 : List (Fin 29) := [1,9,15,16,20,22,27]
private noncomputable def box571 : List (Fin 29) := [2,6,13,16,20,21,27]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(203,box25),(232,box561),(29,box562),(29,box563),(29,box564),(29,box565),(29,box566),(29,box567),(29,box568),(58,box569),(116,box570),(29,box571)] [] 203
private theorem checked93 : leaf93.checkCount tally 6 376740 mask16 pos16 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos16 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq16 checked93
private noncomputable def box572 : List (Fin 29) := [3,7,9,12,14,16,21]
private noncomputable def pos94 := box572 :: pos92
private noncomputable def neg94 := box572 :: neg7
private noncomputable def mask94 := fullMask 1 box572 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box572 ||| a) eq92
private noncomputable def box573 : List (Fin 29) := [2,5,14,17,20,24,26]
private noncomputable def box574 : List (Fin 29) := [2,6,11,15,19,25,26]
private noncomputable def box575 : List (Fin 29) := [1,5,13,17,23,25,27]
private noncomputable def box576 : List (Fin 29) := [1,5,13,19,21,25,27]
private noncomputable def box577 : List (Fin 29) := [1,5,14,18,20,26,27]
private noncomputable def box578 : List (Fin 29) := [2,10,13,17,18,22,25]
private noncomputable def box579 : List (Fin 29) := [2,6,12,16,18,25,26]
private noncomputable def box580 : List (Fin 29) := [1,6,11,18,22,24,27]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(203,box25),(232,box572),(87,box573),(58,box574),(29,box575),(29,box576),(29,box577),(29,box578),(29,box579),(116,box580)] [] 203
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box581 : List (Fin 29) := [1,2,9,12,16,25,27]
private noncomputable def pos96 := box581 :: pos94
private noncomputable def neg96 := box581 :: neg7
private noncomputable def mask96 := fullMask 1 box581 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box581 ||| a) eq94
private noncomputable def box582 : List (Fin 29) := [6,10,13,17,19,21,22]
private noncomputable def box583 : List (Fin 29) := [5,10,13,14,17,20,24]
private noncomputable def box584 : List (Fin 29) := [5,7,15,17,18,20,24]
private noncomputable def box585 : List (Fin 29) := [3,7,13,15,17,21,26]
private noncomputable def box586 : List (Fin 29) := [5,7,14,16,17,21,24]
private noncomputable def box587 : List (Fin 29) := [5,7,12,14,20,21,24]
private noncomputable def box588 : List (Fin 29) := [3,6,11,15,18,22,26]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box25),(203,box581),(29,box582),(29,box583),(29,box584),(29,box585),(29,box586),(116,box587),(174,box588)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box589 : List (Fin 29) := [1,3,12,15,17,21,26]
private noncomputable def pos98 := box589 :: pos96
private noncomputable def neg98 := box589 :: neg7
private noncomputable def mask98 := fullMask 1 box589 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box589 ||| a) eq96
private noncomputable def box590 : List (Fin 29) := [2,7,10,15,18,22,27]
private noncomputable def box591 : List (Fin 29) := [6,7,9,14,18,22,25]
private noncomputable def box592 : List (Fin 29) := [6,7,9,13,20,22,25]
private noncomputable def box593 : List (Fin 29) := [2,6,11,14,19,22,27]
private noncomputable def box594 : List (Fin 29) := [2,7,13,14,16,24,27]
private noncomputable def box595 : List (Fin 29) := [5,7,10,14,16,24,25]
private noncomputable def box596 : List (Fin 29) := [2,5,9,16,20,24,27]
private noncomputable def box597 : List (Fin 29) := [5,6,11,13,18,23,25]
private noncomputable def box598 : List (Fin 29) := [6,9,11,13,17,20,25]
private noncomputable def box599 : List (Fin 29) := [5,7,11,13,20,22,24]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(29,box590),(812,box25),(986,box589),(290,box591),(29,box592),(174,box593),(174,box594),(174,box595),(261,box596),(87,box597),(232,box598),(116,box599)] [] 812
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box600 : List (Fin 29) := [1,7,11,13,17,20,24]
private noncomputable def pos100 := box600 :: pos98
private noncomputable def neg100 := box600 :: neg7
private noncomputable def mask100 := fullMask 1 box600 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box600 ||| a) eq98
private noncomputable def box601 : List (Fin 29) := [3,7,9,16,18,22,26]
private noncomputable def box602 : List (Fin 29) := [3,6,13,16,18,22,25]
private noncomputable def box603 : List (Fin 29) := [3,6,12,15,18,21,26]
private noncomputable def box604 : List (Fin 29) := [3,5,12,14,16,25,27]
private noncomputable def box605 : List (Fin 29) := [2,5,9,16,22,23,27]
private noncomputable def box606 : List (Fin 29) := [2,5,12,16,20,22,27]
private noncomputable def box607 : List (Fin 29) := [2,6,9,15,22,25,26]
private noncomputable def box608 : List (Fin 29) := [2,5,8,14,22,26,27]
private noncomputable def box609 : List (Fin 29) := [2,5,13,16,19,25,26]
private noncomputable def box610 : List (Fin 29) := [2,6,13,15,16,25,27]
private noncomputable def box611 : List (Fin 29) := [4,6,9,15,16,22,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(609,box25),(29,box601),(87,box602),(348,box603),(754,box600),(145,box604),(116,box605),(87,box606),(58,box607),(145,box608),(29,box609),(29,box610),(87,box611)] [] 609
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box612 : List (Fin 29) := [2,5,7,15,17,21,24]
private noncomputable def pos102 := box612 :: pos100
private noncomputable def neg102 := box612 :: neg7
private noncomputable def mask102 := fullMask 1 box612 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box612 ||| a) eq100
private noncomputable def box613 : List (Fin 29) := [1,9,13,14,19,24,27]
private noncomputable def box614 : List (Fin 29) := [1,10,13,14,18,25,27]
private noncomputable def box615 : List (Fin 29) := [3,9,11,13,16,22,26]
private noncomputable def box616 : List (Fin 29) := [3,6,11,14,18,22,26]
private noncomputable def box617 : List (Fin 29) := [1,9,12,16,20,22,27]
private noncomputable def box618 : List (Fin 29) := [5,9,12,13,18,20,24]
private noncomputable def box619 : List (Fin 29) := [3,9,11,14,18,20,26]
private noncomputable def box620 : List (Fin 29) := [1,6,12,16,20,25,27]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(203,box25),(203,box612),(29,box613),(58,box614),(87,box615),(87,box616),(29,box617),(29,box618),(29,box619),(87,box620)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box621 : List (Fin 29) := [1,5,9,12,17,21,27]
private noncomputable def pos104 := box621 :: pos102
private noncomputable def neg104 := box621 :: neg7
private noncomputable def mask104 := fullMask 1 box621 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box621 ||| a) eq102
private noncomputable def box622 : List (Fin 29) := [2,6,10,14,20,25,26]
private noncomputable def box623 : List (Fin 29) := [3,10,12,14,16,22,25]
private noncomputable def box624 : List (Fin 29) := [3,6,10,15,18,22,26]
private noncomputable def box625 : List (Fin 29) := [3,7,14,16,17,20,26]
private noncomputable def box626 : List (Fin 29) := [2,12,14,15,18,20,26]
private noncomputable def box627 : List (Fin 29) := [2,7,13,16,20,21,26]
private noncomputable def box628 : List (Fin 29) := [2,6,13,15,20,22,26]
private noncomputable def box629 : List (Fin 29) := [3,7,10,14,16,24,26]
private noncomputable def box630 : List (Fin 29) := [2,6,14,16,20,23,25]
private noncomputable def box631 : List (Fin 29) := [2,7,13,15,19,24,25]
private noncomputable def box632 : List (Fin 29) := [2,6,13,16,18,23,26]
private noncomputable def box633 : List (Fin 29) := [3,9,11,14,19,22,24]
private noncomputable def box634 : List (Fin 29) := [6,7,13,14,18,20,24]
private noncomputable def box635 : List (Fin 29) := [6,9,11,14,16,20,24]
private noncomputable def box636 : List (Fin 29) := [3,7,11,15,18,22,25]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(29,box622),(3654,box25),(3654,box621),(609,box623),(406,box624),(174,box625),(348,box626),(145,box627),(928,box628),(899,box629),(1044,box630),(435,box631),(725,box632),(29,box633),(464,box634),(58,box635),(1537,box636)] [] 3654
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box637 : List (Fin 29) := [3,6,9,13,14,17,25]
private noncomputable def pos106 := box637 :: pos104
private noncomputable def neg106 := box637 :: neg7
private noncomputable def mask106 : Nat := unionDigits% 29 1 1 mask16 [3,5,7,11,13,18,25] [3,7,9,12,14,16,21] [1,2,9,12,16,25,27] [1,3,12,15,17,21,26] [1,7,11,13,17,20,24] [2,5,7,15,17,21,24] [1,5,9,12,17,21,27] [3,6,9,13,14,17,25]
private theorem cached106 : fullMask 1 box637 ||| mask104 = mask106 := by decide +kernel
private theorem eq106 : fullUnion 1 pos106 = mask106 := (congrArg (fun a => fullMask 1 box637 ||| a) eq104).trans cached106
private noncomputable def box638 : List (Fin 29) := [2,5,11,16,20,22,27]
private noncomputable def box639 : List (Fin 29) := [1,5,14,17,21,24,27]
private noncomputable def box640 : List (Fin 29) := [2,7,11,16,18,22,26]
private noncomputable def box641 : List (Fin 29) := [2,7,12,16,19,21,26]
private noncomputable def box642 : List (Fin 29) := [2,5,12,16,19,24,26]
private noncomputable def box643 : List (Fin 29) := [1,10,12,17,21,22,26]
private noncomputable def box644 : List (Fin 29) := [1,12,14,15,21,22,26]
private noncomputable def box645 : List (Fin 29) := [5,7,12,14,17,21,24]
private noncomputable def box646 : List (Fin 29) := [1,7,12,18,21,22,27]
private noncomputable def box647 : List (Fin 29) := [1,7,11,15,20,24,27]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(203,box637),(203,box25),(58,box638),(58,box639),(58,box640),(29,box641),(58,box642),(29,box643),(29,box644),(29,box645),(29,box646),(58,box647)] [] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box648 : List (Fin 29) := [2,5,7,12,17,18,27]
private noncomputable def pos108 := box648 :: pos106
private noncomputable def neg108 := box648 :: neg7
private noncomputable def mask108 := fullMask 1 box648 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box648 ||| a) eq106
private noncomputable def box649 : List (Fin 29) := [1,9,13,16,21,22,26]
private noncomputable def box650 : List (Fin 29) := [1,10,14,16,19,24,25]
private noncomputable def box651 : List (Fin 29) := [3,9,11,13,16,24,25]
private noncomputable def box652 : List (Fin 29) := [6,9,12,14,15,20,24]
private noncomputable def box653 : List (Fin 29) := [3,6,8,13,20,24,26]
private noncomputable def box654 : List (Fin 29) := [3,6,11,14,19,21,26]
private noncomputable def box655 : List (Fin 29) := [1,10,13,15,22,24,25]
private noncomputable def box656 : List (Fin 29) := [3,6,13,15,19,21,25]
private noncomputable def box657 : List (Fin 29) := [3,6,11,15,19,22,25]
private noncomputable def box658 : List (Fin 29) := [3,6,10,15,16,24,26]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(203,box25),(203,box648),(116,box649),(29,box650),(29,box651),(29,box652),(29,box653),(29,box654),(58,box655),(58,box656),(29,box657),(29,box658)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box659 : List (Fin 29) := [2,6,9,13,16,21,25]
private noncomputable def pos110 := box659 :: pos108
private noncomputable def neg110 := box659 :: neg7
private noncomputable def mask110 := fullMask 1 box659 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box659 ||| a) eq108
private noncomputable def box660 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box661 : List (Fin 29) := [1,7,12,16,20,24,26]
private noncomputable def box662 : List (Fin 29) := [1,7,11,15,19,24,27]
private noncomputable def box663 : List (Fin 29) := [1,9,12,16,18,24,26]
private noncomputable def box664 : List (Fin 29) := [1,11,14,17,18,24,25]
private noncomputable def box665 : List (Fin 29) := [1,10,12,15,18,22,27]
private noncomputable def box666 : List (Fin 29) := [1,10,14,17,18,22,26]
private noncomputable def box667 : List (Fin 29) := [3,7,12,16,18,20,25]
private noncomputable def box668 : List (Fin 29) := [3,7,12,15,17,20,26]
private noncomputable def box669 : List (Fin 29) := [5,7,11,14,18,20,24]
private noncomputable def box670 : List (Fin 29) := [3,5,11,15,17,24,26]
private noncomputable def box671 : List (Fin 29) := [1,5,14,15,22,24,27]
private noncomputable def box672 : List (Fin 29) := [1,5,11,18,21,24,27]
private noncomputable def box673 : List (Fin 29) := [3,5,11,13,18,22,27]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(1015,box25),(957,box659),(58,box660),(319,box661),(29,box662),(58,box663),(29,box664),(116,box665),(87,box666),(29,box667),(493,box668),(145,box669),(58,box670),(319,box671),(58,box672),(435,box673)] [] 1015
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box674 : List (Fin 29) := [5,7,9,12,14,17,22]
private noncomputable def pos112 := box674 :: pos110
private noncomputable def neg112 := box674 :: neg7
private noncomputable def mask112 := fullMask 1 box674 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box674 ||| a) eq110
private noncomputable def box675 : List (Fin 29) := [1,5,13,19,21,24,26]
private noncomputable def box676 : List (Fin 29) := [1,6,12,16,18,24,27]
private noncomputable def box677 : List (Fin 29) := [2,3,12,17,21,24,27]
private noncomputable def box678 : List (Fin 29) := [2,3,11,16,21,25,27]
private noncomputable def box679 : List (Fin 29) := [3,9,12,14,18,20,24]
private noncomputable def box680 : List (Fin 29) := [2,6,11,16,19,22,26]
private noncomputable def box681 : List (Fin 29) := [2,6,13,14,18,23,26]
private noncomputable def box682 : List (Fin 29) := [2,6,11,15,20,24,25]
private noncomputable def box683 : List (Fin 29) := [2,6,10,13,20,24,26]
private noncomputable def box684 : List (Fin 29) := [3,7,10,15,18,20,26]
private noncomputable def box685 : List (Fin 29) := [2,3,11,15,21,26,27]
private noncomputable def box686 : List (Fin 29) := [1,3,13,19,21,26,27]
private noncomputable def box687 : List (Fin 29) := [1,3,16,18,21,25,27]
private noncomputable def box688 : List (Fin 29) := [1,10,14,16,19,21,26]
private noncomputable def box689 : List (Fin 29) := [1,6,13,15,20,25,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(29,box675),(609,box25),(116,box676),(580,box674),(29,box677),(145,box678),(87,box679),(29,box680),(145,box681),(116,box682),(87,box683),(29,box684),(58,box685),(29,box686),(232,box687),(87,box688),(116,box689)] [] 609
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box690 : List (Fin 29) := [3,7,9,12,16,21,24]
private noncomputable def pos114 := box690 :: pos112
private noncomputable def neg114 := box690 :: neg7
private noncomputable def mask114 := fullMask 1 box690 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box690 ||| a) eq112
private noncomputable def box691 : List (Fin 29) := [2,5,15,16,20,22,25]
private noncomputable def box692 : List (Fin 29) := [2,5,13,14,18,22,27]
private noncomputable def box693 : List (Fin 29) := [5,7,11,14,17,18,26]
private noncomputable def box694 : List (Fin 29) := [2,9,12,15,17,20,26]
private noncomputable def box695 : List (Fin 29) := [1,6,13,15,20,22,27]
private noncomputable def box696 : List (Fin 29) := [2,6,11,17,19,21,26]
private noncomputable def box697 : List (Fin 29) := [2,5,12,14,18,24,26]
private noncomputable def box698 : List (Fin 29) := [1,5,14,17,19,25,26]
private noncomputable def box699 : List (Fin 29) := [2,5,11,13,17,25,27]
private noncomputable def box700 : List (Fin 29) := [3,6,11,13,17,22,26]
private noncomputable def box701 : List (Fin 29) := [1,10,14,16,18,22,25]
private noncomputable def box702 : List (Fin 29) := [1,6,11,15,18,24,27]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(203,box25),(174,box690),(29,box691),(29,box692),(29,box693),(29,box694),(87,box695),(29,box696),(58,box697),(29,box698),(29,box699),(29,box700),(29,box701),(58,box702)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box703 : List (Fin 29) := [1,9,12,14,20,22,25]
private noncomputable def box704 : List (Fin 29) := [3,6,9,12,17,24,26]
private noncomputable def box705 : List (Fin 29) := [3,7,9,14,15,22,27]
private noncomputable def box706 : List (Fin 29) := [2,7,12,16,20,21,24]
private noncomputable def box707 : List (Fin 29) := [2,7,13,15,18,21,25]
private noncomputable def box708 : List (Fin 29) := [2,7,12,14,17,20,27]
private noncomputable def box709 : List (Fin 29) := [2,5,11,15,17,22,27]
private noncomputable def box710 : List (Fin 29) := [3,6,12,13,18,22,25]
private noncomputable def box711 : List (Fin 29) := [3,7,11,13,16,20,27]
private noncomputable def box712 : List (Fin 29) := [5,9,11,13,16,18,25]
private noncomputable def box713 : List (Fin 29) := [1,6,9,13,20,24,27]
private noncomputable def box714 : List (Fin 29) := [1,9,12,15,18,21,26]
private noncomputable def box715 : List (Fin 29) := [1,5,11,16,18,24,27]
private noncomputable def box716 : List (Fin 29) := [3,6,9,13,18,22,26]
private noncomputable def box717 : List (Fin 29) := [3,5,12,14,18,21,26]
private noncomputable def box718 : List (Fin 29) := [1,7,13,16,18,22,26]
private noncomputable def box719 : List (Fin 29) := [1,6,9,16,20,24,26]
private noncomputable def box720 : List (Fin 29) := [3,6,12,14,17,22,25]
private noncomputable def box721 : List (Fin 29) := [2,6,11,14,16,24,26]
private noncomputable def box722 : List (Fin 29) := [3,7,11,14,20,21,24]
private noncomputable def box723 : List (Fin 29) := [1,5,9,15,20,24,27]
private noncomputable def box724 : List (Fin 29) := [3,7,12,14,17,21,25]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(4669,box25),(203,box703),(58,box704),(29,box705),(319,box706),(1276,box707),(87,box708),(2262,box709),(261,box710),(580,box711),(667,box712),(986,box713),(464,box714),(87,box715),(116,box716),(1015,box717),(783,box718),(1508,box719),(1015,box720),(725,box721),(348,box722),(638,box723),(1247,box724)] [] 4669
private theorem checked116 : leaf116.checkCount tally 6 376740 mask114 pos114 neg7 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq114 checked116
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 neg7 := SignCertificate.splitExcludes box690 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 neg7 := SignCertificate.splitExcludes box674 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 neg7 := SignCertificate.splitExcludes box659 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 neg7 := SignCertificate.splitExcludes box648 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 neg7 := SignCertificate.splitExcludes box637 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 neg7 := SignCertificate.splitExcludes box621 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 neg7 := SignCertificate.splitExcludes box612 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg7 := SignCertificate.splitExcludes box600 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg7 := SignCertificate.splitExcludes box589 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg7 := SignCertificate.splitExcludes box581 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg7 := SignCertificate.splitExcludes box572 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos16 neg7 := SignCertificate.splitExcludes box561 (by decide) ok94 ok93
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box58 (by decide) ok92 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box45 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box37 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box34 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box26 (by decide) ok10 ok9
private noncomputable def box725 : List (Fin 29) := [1,4,12,15,17,19,23]
private noncomputable def pos117 := box725 :: pos7
private noncomputable def neg117 := box725 :: neg0
private noncomputable def mask117 := fullMask 1 box725 ||| mask7
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box725 ||| a) eq7
private noncomputable def box726 : List (Fin 29) := [2,9,10,13,18,24,27]
private noncomputable def box727 : List (Fin 29) := [3,7,11,14,16,22,27]
private noncomputable def box728 : List (Fin 29) := [3,8,9,13,16,25,27]
private noncomputable def box729 : List (Fin 29) := [3,7,9,15,16,24,27]
private noncomputable def box730 : List (Fin 29) := [2,7,9,16,22,25,26]
private noncomputable def box731 : List (Fin 29) := [3,7,9,13,19,25,26]
private noncomputable def box732 : List (Fin 29) := [6,7,9,13,18,22,26]
private noncomputable def box733 : List (Fin 29) := [2,6,10,14,20,24,27]
private noncomputable def box734 : List (Fin 29) := [3,7,9,14,18,22,27]
private noncomputable def box735 : List (Fin 29) := [2,7,9,14,18,26,27]
private noncomputable def box736 : List (Fin 29) := [3,6,11,14,20,22,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(203,box726),(812,box8),(1131,box725),(261,box727),(29,box728),(58,box729),(87,box730),(116,box731),(116,box732),(87,box733),(58,box734),(116,box735),(290,box736)] [] 812
private theorem checked118 : leaf118.checkCount tally 6 376740 mask7 pos7 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos7 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq7 checked118
private noncomputable def box737 : List (Fin 29) := [1,4,7,12,15,22,26]
private noncomputable def pos119 := box737 :: pos117
private noncomputable def neg119 := box737 :: neg0
private noncomputable def mask119 := fullMask 1 box737 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box737 ||| a) eq117
private noncomputable def box738 : List (Fin 29) := [6,9,13,16,18,21,23]
private noncomputable def box739 : List (Fin 29) := [2,10,13,15,17,21,27]
private noncomputable def box740 : List (Fin 29) := [2,15,17,18,19,21,25]
private noncomputable def box741 : List (Fin 29) := [3,9,13,14,19,21,25]
private noncomputable def box742 : List (Fin 29) := [3,11,13,14,18,21,25]
private noncomputable def box743 : List (Fin 29) := [3,6,14,17,18,23,25]
private noncomputable def box744 : List (Fin 29) := [3,10,11,17,18,19,27]
private noncomputable def box745 : List (Fin 29) := [3,9,11,15,19,21,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(609,box8),(87,box738),(1015,box737),(29,box739),(174,box740),(232,box741),(58,box742),(116,box743),(174,box744),(29,box745)] [] 609
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg0 := SignCertificate.splitExcludes box737 (by decide) region45 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box725 (by decide) ok119 ok118
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box25 (by decide) ok117 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box21 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box15 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box9 (by decide) ok3 ok2
private noncomputable def box746 : List (Fin 29) := [0,6,12,16,20,24,27]
private noncomputable def pos122 := box746 :: pos0
private noncomputable def neg122 := box746 :: seedNeg
private noncomputable def mask122 := fullMask 1 box746 ||| mask0
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box746 ||| a) eq0
private noncomputable def box747 : List (Fin 29) := [1,5,10,12,14,20,24]
private noncomputable def pos123 := box747 :: pos0
private noncomputable def neg123 := box747 :: neg122
private noncomputable def mask123 := fullMask 1 box747 ||| mask0
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box747 ||| a) eq0
private noncomputable def box748 : List (Fin 29) := [3,7,8,11,17,19,23]
private noncomputable def pos124 := box748 :: pos0
private noncomputable def neg124 := box748 :: neg123
private noncomputable def mask124 := fullMask 1 box748 ||| mask0
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box748 ||| a) eq0
private noncomputable def box749 : List (Fin 29) := [3,4,10,15,18,25,28]
private noncomputable def box750 : List (Fin 29) := [2,4,9,16,21,25,28]
private noncomputable def box751 : List (Fin 29) := [2,8,9,14,18,22,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(203,box746),(203,box748),(232,box747),(29,box749),(145,box750),(29,box751)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask0 pos0 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos0 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq0 checked125
private noncomputable def box752 : List (Fin 29) := [2,3,8,15,17,22,26]
private noncomputable def pos126 := box752 :: pos124
private noncomputable def neg126 := box752 :: neg123
private noncomputable def mask126 := fullMask 1 box752 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box752 ||| a) eq124
private noncomputable def box753 : List (Fin 29) := [4,6,9,11,18,23,28]
private noncomputable def box754 : List (Fin 29) := [4,10,11,15,17,18,28]
private noncomputable def box755 : List (Fin 29) := [4,9,15,18,19,22,23]
private noncomputable def box756 : List (Fin 29) := [6,7,9,15,18,19,28]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(203,box746),(203,box752),(203,box747),(145,box753),(29,box754),(29,box755),(29,box756)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box757 : List (Fin 29) := [0,7,8,16,19,26,27]
private noncomputable def pos128 := box757 :: pos126
private noncomputable def neg128 := box757 :: neg123
private noncomputable def mask128 := fullMask 1 box757 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box757 ||| a) eq126
private noncomputable def box758 : List (Fin 29) := [4,9,14,16,18,21,23]
private noncomputable def box759 : List (Fin 29) := [2,4,9,17,21,23,28]
private noncomputable def box760 : List (Fin 29) := [3,11,13,15,16,18,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(406,box747),(203,box757),(29,box758),(174,box759),(29,box760)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box761 : List (Fin 29) := [0,4,8,18,22,27,28]
private noncomputable def pos130 := box761 :: pos128
private noncomputable def neg130 := box761 :: neg123
private noncomputable def mask130 := fullMask 1 box761 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box761 ||| a) eq128
private noncomputable def box762 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box763 : List (Fin 29) := [3,9,12,15,17,19,26]
private noncomputable def box764 : List (Fin 29) := [7,9,14,16,17,19,23]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(203,box761),(435,box747),(145,box762),(29,box763),(29,box764)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box765 : List (Fin 29) := [0,8,13,17,22,25,26]
private noncomputable def pos132 := box765 :: pos130
private noncomputable def neg132 := box765 :: neg123
private noncomputable def mask132 := fullMask 1 box765 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box765 ||| a) eq130
private noncomputable def box766 : List (Fin 29) := [2,5,9,16,19,23,26]
private noncomputable def box767 : List (Fin 29) := [3,7,11,16,19,22,23]
private noncomputable def box768 : List (Fin 29) := [2,4,8,15,19,23,28]
private noncomputable def box769 : List (Fin 29) := [4,6,9,11,18,23,26]
private noncomputable def box770 : List (Fin 29) := [3,7,11,14,17,19,26]
private noncomputable def box771 : List (Fin 29) := [3,6,8,16,18,22,26]
private noncomputable def box772 : List (Fin 29) := [3,7,9,13,16,22,26]
private noncomputable def box773 : List (Fin 29) := [2,4,9,16,18,22,28]
private noncomputable def box774 : List (Fin 29) := [3,7,9,11,18,21,27]
private noncomputable def box775 : List (Fin 29) := [2,5,7,15,18,23,28]
private noncomputable def box776 : List (Fin 29) := [3,5,8,11,17,23,28]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(29,box766),(377,box746),(609,box747),(87,box767),(319,box768),(87,box769),(174,box770),(29,box771),(58,box772),(203,box773),(232,box774),(232,box765),(58,box775),(29,box776)] [] 609
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box777 : List (Fin 29) := [3,4,8,10,17,23,28]
private noncomputable def box778 : List (Fin 29) := [3,6,7,8,19,25,28]
private noncomputable def box779 : List (Fin 29) := [3,6,7,9,18,22,28]
private noncomputable def box780 : List (Fin 29) := [1,6,7,17,20,23,27]
private noncomputable def box781 : List (Fin 29) := [0,11,14,18,20,23,28]
private noncomputable def box782 : List (Fin 29) := [4,5,8,11,15,22,27]
private noncomputable def box783 : List (Fin 29) := [2,4,9,16,18,23,26]
private noncomputable def box784 : List (Fin 29) := [2,4,13,17,18,19,27]
private noncomputable def box785 : List (Fin 29) := [2,4,8,16,19,25,26]
private noncomputable def box786 : List (Fin 29) := [2,8,9,15,18,19,26]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(116,box777),(58,box778),(232,box779),(29,box780),(203,box781),(87,box782),(870,box747),(261,box783),(87,box784),(58,box785),(116,box786),(406,box746)] [] 609
private theorem checked134 : leaf134.checkCount tally 6 376740 mask132 pos132 neg123 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq132 checked134
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 neg123 := SignCertificate.splitExcludes box765 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 neg123 := SignCertificate.splitExcludes box761 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 neg123 := SignCertificate.splitExcludes box757 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 neg123 := SignCertificate.splitExcludes box752 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos0 neg123 := SignCertificate.splitExcludes box748 (by decide) ok126 ok125
private noncomputable def box787 : List (Fin 29) := [2,5,8,11,14,18,22]
private noncomputable def pos135 := box787 :: pos123
private noncomputable def neg135 := box787 :: neg122
private noncomputable def mask135 := fullMask 1 box787 ||| mask123
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box787 ||| a) eq123
private noncomputable def box788 : List (Fin 29) := [4,8,12,13,18,20,26]
private noncomputable def box789 : List (Fin 29) := [1,4,11,17,25,26,28]
private noncomputable def box790 : List (Fin 29) := [1,4,10,19,25,26,28]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(464,box746),(29,box788),(841,box787),(87,box789),(261,box790)] [] 406
private theorem checked136 : leaf136.checkCount tally 6 376740 mask123 pos123 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos123 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq123 checked136
private noncomputable def box791 : List (Fin 29) := [1,3,5,9,11,19,28]
private noncomputable def pos137 := box791 :: pos135
private noncomputable def neg137 := box791 :: neg122
private noncomputable def mask137 := fullMask 1 box791 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box791 ||| a) eq135
private noncomputable def box792 : List (Fin 29) := [2,8,14,15,22,23,25]
private noncomputable def box793 : List (Fin 29) := [7,10,13,15,18,21,23]
private noncomputable def box794 : List (Fin 29) := [4,8,10,16,18,21,25]
private noncomputable def box795 : List (Fin 29) := [4,7,10,14,16,23,26]
private noncomputable def box796 : List (Fin 29) := [4,8,10,14,17,21,26]
private noncomputable def box797 : List (Fin 29) := [2,7,12,16,20,22,26]
private noncomputable def box798 : List (Fin 29) := [4,7,13,14,17,22,25]
private noncomputable def box799 : List (Fin 29) := [2,7,13,16,18,23,26]
private noncomputable def box800 : List (Fin 29) := [2,8,10,15,20,23,26]
private noncomputable def box801 : List (Fin 29) := [2,9,13,15,20,21,26]
private noncomputable def box802 : List (Fin 29) := [2,9,12,15,18,22,26]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(174,box792),(406,box746),(406,box791),(58,box793),(87,box794),(58,box795),(116,box796),(58,box797),(145,box798),(87,box799),(29,box800),(29,box801),(29,box802)] [] 406
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg122 := SignCertificate.splitExcludes box791 (by decide) region49 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos123 neg122 := SignCertificate.splitExcludes box787 (by decide) ok137 ok136
private theorem ok123 : SignCertificate.Excludes 28 6 pos0 neg122 := SignCertificate.splitExcludes box747 (by decide) ok135 ok124
private noncomputable def box803 : List (Fin 29) := [0,4,11,16,20,24,28]
private noncomputable def pos140 := box803 :: pos122
private noncomputable def neg140 := box803 :: seedNeg
private noncomputable def mask140 := fullMask 1 box803 ||| mask122
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box803 ||| a) eq122
private noncomputable def box804 : List (Fin 29) := [1,5,8,13,17,21,23]
private noncomputable def pos141 := box804 :: pos122
private noncomputable def neg141 := box804 :: neg140
private noncomputable def mask141 := fullMask 1 box804 ||| mask122
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box804 ||| a) eq122
private noncomputable def box805 : List (Fin 29) := [3,8,12,15,18,19,27]
private noncomputable def box806 : List (Fin 29) := [3,7,11,13,15,24,27]
private noncomputable def box807 : List (Fin 29) := [3,8,10,14,15,23,27]
private noncomputable def box808 : List (Fin 29) := [3,7,10,12,18,24,26]
private noncomputable def box809 : List (Fin 29) := [5,7,10,15,17,19,27]
private noncomputable def box810 : List (Fin 29) := [3,6,10,12,19,22,27]
private noncomputable def box811 : List (Fin 29) := [2,7,10,12,19,25,27]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(203,box803),(377,box804),(29,box805),(58,box806),(29,box807),(58,box808),(29,box809),(29,box810),(29,box811)] [] 203
private theorem checked142 : leaf142.checkCount tally 6 376740 mask122 pos122 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos122 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq122 checked142
private noncomputable def box812 : List (Fin 29) := [3,5,6,10,14,17,19]
private noncomputable def pos143 := box812 :: pos141
private noncomputable def neg143 := box812 :: neg140
private noncomputable def mask143 := fullMask 1 box812 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box812 ||| a) eq141
private noncomputable def box813 : List (Fin 29) := [1,7,13,19,22,23,27]
private noncomputable def box814 : List (Fin 29) := [1,9,13,16,22,25,26]
private noncomputable def box815 : List (Fin 29) := [2,8,11,15,22,23,25]
private noncomputable def box816 : List (Fin 29) := [1,7,12,15,21,26,27]
private noncomputable def box817 : List (Fin 29) := [1,9,14,15,22,23,27]
private noncomputable def box818 : List (Fin 29) := [1,8,12,18,21,23,27]
private noncomputable def box819 : List (Fin 29) := [2,8,9,13,18,25,27]
private noncomputable def box820 : List (Fin 29) := [2,8,11,13,20,23,26]
private noncomputable def box821 : List (Fin 29) := [2,7,9,15,20,25,26]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(232,box812),(203,box803),(29,box813),(58,box814),(29,box815),(29,box816),(29,box817),(58,box818),(58,box819),(58,box820),(58,box821)] [] 203
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box822 : List (Fin 29) := [3,5,7,10,13,17,21]
private noncomputable def pos145 := box822 :: pos143
private noncomputable def neg145 := box822 :: neg140
private noncomputable def mask145 := fullMask 1 box822 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box822 ||| a) eq143
private noncomputable def box823 : List (Fin 29) := [2,6,12,14,22,23,26]
private noncomputable def box824 : List (Fin 29) := [1,8,14,15,19,25,27]
private noncomputable def box825 : List (Fin 29) := [1,9,12,15,19,25,27]
private noncomputable def box826 : List (Fin 29) := [2,6,9,14,19,25,27]
private noncomputable def box827 : List (Fin 29) := [1,6,12,18,21,25,27]
private noncomputable def box828 : List (Fin 29) := [1,9,15,18,21,23,26]
private noncomputable def box829 : List (Fin 29) := [1,8,15,19,22,23,26]
private noncomputable def box830 : List (Fin 29) := [2,7,9,14,19,23,27]
private noncomputable def box831 : List (Fin 29) := [2,7,11,15,18,23,26]
private noncomputable def box832 : List (Fin 29) := [1,8,12,18,22,25,26]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(203,box803),(232,box822),(29,box823),(29,box824),(29,box825),(87,box826),(29,box827),(58,box828),(29,box829),(29,box830),(58,box831),(29,box832)] [] 203
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box833 : List (Fin 29) := [1,5,6,10,13,19,27]
private noncomputable def pos147 := box833 :: pos145
private noncomputable def neg147 := box833 :: neg140
private noncomputable def mask147 := fullMask 1 box833 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box833 ||| a) eq145
private noncomputable def box834 : List (Fin 29) := [2,8,9,15,21,23,26]
private noncomputable def box835 : List (Fin 29) := [3,8,12,16,17,21,25]
private noncomputable def box836 : List (Fin 29) := [2,8,13,14,17,23,26]
private noncomputable def box837 : List (Fin 29) := [7,9,12,14,18,22,23]
private noncomputable def box838 : List (Fin 29) := [3,9,11,14,18,21,25]
private noncomputable def box839 : List (Fin 29) := [2,9,11,14,18,22,26]
private noncomputable def box840 : List (Fin 29) := [2,7,14,16,21,22,25]
private noncomputable def box841 : List (Fin 29) := [3,8,9,16,18,21,26]
private noncomputable def box842 : List (Fin 29) := [3,8,9,14,17,23,26]
private noncomputable def box843 : List (Fin 29) := [3,7,9,15,17,23,26]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(319,box834),(609,box833),(377,box636),(609,box803),(58,box835),(145,box836),(87,box837),(58,box838),(29,box839),(116,box840),(58,box841),(29,box842),(29,box843)] [] 609
private theorem checked148 : leaf148.checkCount tally 6 376740 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box844 : List (Fin 29) := [1,5,6,9,18,22,25]
private noncomputable def pos149 := box844 :: pos147
private noncomputable def neg149 := box844 :: neg140
private noncomputable def mask149 := fullMask 1 box844 ||| mask147
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box844 ||| a) eq147
private noncomputable def box845 : List (Fin 29) := [3,7,11,13,15,23,27]
private noncomputable def box846 : List (Fin 29) := [8,11,12,15,17,20,23]
private noncomputable def box847 : List (Fin 29) := [3,8,13,14,17,19,27]
private noncomputable def box848 : List (Fin 29) := [2,8,12,15,17,21,27]
private noncomputable def box849 : List (Fin 29) := [2,9,11,13,19,21,27]
private noncomputable def box850 : List (Fin 29) := [2,8,13,14,17,21,27]
private noncomputable def box851 : List (Fin 29) := [3,8,11,13,17,21,26]
private noncomputable def box852 : List (Fin 29) := [3,8,10,14,17,21,26]
private noncomputable def box853 : List (Fin 29) := [2,8,13,15,17,22,26]
private noncomputable def box854 : List (Fin 29) := [2,10,14,15,17,21,26]
private noncomputable def leaf150 : SignCertificate.Tree 29 := .leaf [(1073,box844),(812,box803),(348,box845),(116,box846),(232,box847),(29,box848),(145,box849),(58,box850),(58,box851),(174,box852),(87,box853),(232,box854)] [] 812
private theorem checked150 : leaf150.checkCount tally 6 376740 mask147 pos147 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 28 6 pos147 neg149 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf150 thresholdOK eq147 checked150
private theorem ok149 : SignCertificate.Excludes 28 6 pos147 neg140 := SignCertificate.splitExcludes box844 (by decide) region50 ok150
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg140 := SignCertificate.splitExcludes box833 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg140 := SignCertificate.splitExcludes box822 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg140 := SignCertificate.splitExcludes box812 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos122 neg140 := SignCertificate.splitExcludes box804 (by decide) ok143 ok142
private theorem ok140 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box803 (by decide) region52 ok141
private theorem ok122 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box746 (by decide) ok140 ok123
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box8 (by decide) ok122 ok1

theorem region53 : SignCertificate.Excludes 28 6 [[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [] := ok0

end MMSConjecture.N29K7
