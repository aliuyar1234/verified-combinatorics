import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00001
import MMSConjecture.Certificates.N29K7.Part00005
import MMSConjecture.Certificates.N29K7.Part00006
import MMSConjecture.Certificates.N29K7.Part00007
import MMSConjecture.Certificates.N29K7.Part00008
import MMSConjecture.Certificates.N29K7.Part00015
import MMSConjecture.Certificates.N29K7.Part00054

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def seedPos : List (List (Fin 29)) := []
private noncomputable def seedNeg : List (List (Fin 29)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box0 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def pos0 := box0 :: seedPos
private noncomputable def neg0 := box0 :: seedNeg
private noncomputable def mask0 := fullMask 1 box0 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box0 ||| a) seedEq
private noncomputable def box1 : List (Fin 29) := [3,7,13,18,19,20,28]
private noncomputable def box2 : List (Fin 29) := [7,10,12,17,20,23,24]
private noncomputable def box3 : List (Fin 29) := [3,7,11,12,18,24,28]
private noncomputable def box4 : List (Fin 29) := [3,10,11,16,19,20,28]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(609,box0),(29,box1),(29,box2),(145,box3),(29,box4)] [] 203
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box5 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def pos2 := box5 :: pos0
private noncomputable def neg2 := box5 :: seedNeg
private noncomputable def mask2 := fullMask 1 box5 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box5 ||| a) eq0
private noncomputable def box6 : List (Fin 29) := [0,23,24,25,26,27,28]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(203,box6),(638,box5)] [] 203
private theorem checked3 : leaf3.checkCount tally 6 376740 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box7 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def pos4 := box7 :: pos2
private noncomputable def neg4 := box7 :: seedNeg
private noncomputable def mask4 := fullMask 1 box7 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box7 ||| a) eq2
private noncomputable def box8 : List (Fin 29) := [8,11,16,17,19,20,25]
private noncomputable def box9 : List (Fin 29) := [3,7,14,16,19,22,26]
private noncomputable def box10 : List (Fin 29) := [6,9,12,16,18,22,25]
private noncomputable def box11 : List (Fin 29) := [6,8,13,17,18,22,25]
private noncomputable def box12 : List (Fin 29) := [1,10,14,18,20,22,28]
private noncomputable def box13 : List (Fin 29) := [1,9,16,19,20,22,28]
private noncomputable def box14 : List (Fin 29) := [7,12,15,17,20,21,24]
private noncomputable def box15 : List (Fin 29) := [4,8,11,16,18,22,26]
private noncomputable def box16 : List (Fin 29) := [4,9,12,17,18,21,26]
private noncomputable def box17 : List (Fin 29) := [8,9,15,17,19,22,24]
private noncomputable def box18 : List (Fin 29) := [6,7,12,17,20,22,25]
private noncomputable def box19 : List (Fin 29) := [4,8,14,17,19,22,25]
private noncomputable def box20 : List (Fin 29) := [6,8,15,16,20,21,25]
private noncomputable def box21 : List (Fin 29) := [7,9,12,16,19,20,26]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(2639,box7),(58,box8),(203,box9),(29,box10),(58,box11),(58,box12),(145,box13),(87,box14),(87,box15),(783,box16),(116,box17),(174,box18),(551,box19),(551,box20),(348,box21)] [] 1421
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box22 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def pos6 := box22 :: pos4
private noncomputable def neg6 := box22 :: seedNeg
private noncomputable def mask6 := fullMask 1 box22 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box22 ||| a) eq4
private noncomputable def box23 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def pos7 := box23 :: pos4
private noncomputable def neg7 := box23 :: neg6
private noncomputable def mask7 := fullMask 1 box23 ||| mask4
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box23 ||| a) eq4
private noncomputable def box24 : List (Fin 29) := [1,8,12,14,21,25,28]
private noncomputable def box25 : List (Fin 29) := [1,6,12,14,23,27,28]
private noncomputable def box26 : List (Fin 29) := [4,5,9,14,22,23,28]
private noncomputable def box27 : List (Fin 29) := [3,5,9,14,19,26,28]
private noncomputable def box28 : List (Fin 29) := [1,5,11,16,24,27,28]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(290,box22),(377,box23),(29,box24),(58,box25),(29,box26),(29,box27),(29,box28)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask4 pos4 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos4 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq4 checked8
private noncomputable def box29 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def pos9 := box29 :: pos7
private noncomputable def neg9 := box29 :: neg6
private noncomputable def mask9 := fullMask 1 box29 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box29 ||| a) eq7
private noncomputable def box30 : List (Fin 29) := [6,10,13,14,18,19,28]
private noncomputable def box31 : List (Fin 29) := [3,9,11,15,19,21,27]
private noncomputable def box32 : List (Fin 29) := [5,8,12,14,15,23,28]
private noncomputable def box33 : List (Fin 29) := [7,12,13,15,19,23,24]
private noncomputable def box34 : List (Fin 29) := [5,8,12,13,19,21,27]
private noncomputable def box35 : List (Fin 29) := [4,7,12,13,18,21,28]
private noncomputable def box36 : List (Fin 29) := [5,6,13,15,19,21,27]
private noncomputable def box37 : List (Fin 29) := [5,8,12,14,17,21,27]
private noncomputable def box38 : List (Fin 29) := [3,9,12,14,17,21,28]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(203,box22),(261,box29),(58,box30),(58,box31),(87,box32),(29,box33),(29,box34),(29,box35),(29,box36),(29,box37),(29,box38)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box39 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def pos11 := box39 :: pos9
private noncomputable def neg11 := box39 :: neg6
private noncomputable def mask11 := fullMask 1 box39 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box39 ||| a) eq9
private noncomputable def box40 : List (Fin 29) := [3,10,11,16,21,24,25]
private noncomputable def box41 : List (Fin 29) := [3,9,11,18,21,23,25]
private noncomputable def box42 : List (Fin 29) := [7,11,14,16,18,23,24]
private noncomputable def box43 : List (Fin 29) := [3,10,15,17,18,24,25]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(203,box22),(406,box39),(87,box40),(58,box41),(29,box42),(58,box43)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box44 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def pos13 := box44 :: pos11
private noncomputable def neg13 := box44 :: neg6
private noncomputable def mask13 := fullMask 1 box44 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box44 ||| a) eq11
private noncomputable def box45 : List (Fin 29) := [1,3,7,12,18,23,24]
private noncomputable def pos14 := box45 :: pos11
private noncomputable def neg14 := box45 :: neg13
private noncomputable def mask14 := fullMask 1 box45 ||| mask11
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box45 ||| a) eq11
private noncomputable def box46 : List (Fin 29) := [6,9,10,15,16,21,28]
private noncomputable def box47 : List (Fin 29) := [4,10,12,14,17,21,27]
private noncomputable def box48 : List (Fin 29) := [2,6,11,16,17,25,28]
private noncomputable def box49 : List (Fin 29) := [5,8,11,15,17,21,27]
private noncomputable def box50 : List (Fin 29) := [6,10,11,16,17,20,27]
private noncomputable def box51 : List (Fin 29) := [4,7,11,14,17,21,28]
private noncomputable def box52 : List (Fin 29) := [5,9,13,15,16,20,28]
private noncomputable def box53 : List (Fin 29) := [2,11,13,16,20,21,27]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(319,box45),(58,box46),(203,box44),(29,box47),(58,box48),(29,box49),(29,box50),(58,box51),(29,box52),(29,box53)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask11 pos11 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos11 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq11 checked15
private noncomputable def box54 : List (Fin 29) := [2,6,11,13,15,18,25]
private noncomputable def pos16 := box54 :: pos14
private noncomputable def neg16 := box54 :: neg13
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [1,3,7,12,18,23,24] [2,6,11,13,15,18,25]
private theorem cached16 : fullMask 1 box54 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box54 ||| a) eq14).trans cached16
private noncomputable def box55 : List (Fin 29) := [3,8,10,14,16,24,28]
private noncomputable def box56 : List (Fin 29) := [3,7,10,12,19,24,28]
private noncomputable def box57 : List (Fin 29) := [4,10,12,17,21,23,24]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(174,box22),(261,box54),(232,box44),(29,box55),(116,box56),(29,box57)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box58 : List (Fin 29) := [1,4,7,15,17,20,24]
private noncomputable def pos18 := box58 :: pos16
private noncomputable def neg18 := box58 :: neg13
private noncomputable def mask18 := fullMask 1 box58 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box58 ||| a) eq16
private noncomputable def box59 : List (Fin 29) := [6,8,10,13,16,25,27]
private noncomputable def box60 : List (Fin 29) := [3,6,10,12,19,25,28]
private noncomputable def box61 : List (Fin 29) := [2,8,11,12,19,25,28]
private noncomputable def box62 : List (Fin 29) := [2,6,10,13,21,24,28]
private noncomputable def box63 : List (Fin 29) := [2,7,11,12,22,24,28]
private noncomputable def box64 : List (Fin 29) := [3,8,12,15,16,25,27]
private noncomputable def box65 : List (Fin 29) := [3,9,11,13,18,23,27]
private noncomputable def box66 : List (Fin 29) := [3,10,12,13,16,23,28]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(1247,box58),(116,box59),(812,box44),(174,box60),(87,box61),(87,box62),(203,box63),(29,box64),(406,box65),(203,box66)] [] 812
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box67 : List (Fin 29) := [1,3,7,12,16,21,27]
private noncomputable def pos20 := box67 :: pos18
private noncomputable def neg20 := box67 :: neg13
private noncomputable def mask20 := fullMask 1 box67 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box67 ||| a) eq18
private noncomputable def box68 : List (Fin 29) := [6,10,13,17,19,20,25]
private noncomputable def box69 : List (Fin 29) := [9,13,16,18,19,20,24]
private noncomputable def box70 : List (Fin 29) := [4,9,11,15,19,23,25]
private noncomputable def box71 : List (Fin 29) := [6,10,11,15,17,24,25]
private noncomputable def box72 : List (Fin 29) := [5,8,11,14,19,24,25]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(87,box22),(1073,box67),(87,box68),(87,box69),(58,box70),(406,box71),(58,box72),(667,box44)] [] 609
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box73 : List (Fin 29) := [1,2,6,10,15,21,28]
private noncomputable def pos22 := box73 :: pos20
private noncomputable def neg22 := box73 :: neg13
private noncomputable def mask22 := fullMask 1 box73 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box73 ||| a) eq20
private noncomputable def box74 : List (Fin 29) := [3,7,9,14,19,24,27]
private noncomputable def box75 : List (Fin 29) := [4,8,12,16,18,23,25]
private noncomputable def box76 : List (Fin 29) := [5,7,12,16,18,23,25]
private noncomputable def box77 : List (Fin 29) := [4,7,13,16,18,24,25]
private noncomputable def box78 : List (Fin 29) := [7,10,12,16,18,22,24]
private noncomputable def box79 : List (Fin 29) := [7,8,11,13,20,24,25]
private noncomputable def box80 : List (Fin 29) := [3,9,12,13,17,24,27]
private noncomputable def box81 : List (Fin 29) := [7,11,13,16,18,20,25]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(29,box74),(116,box22),(203,box73),(174,box44),(58,box75),(29,box76),(29,box77),(29,box78),(29,box79),(87,box80),(58,box81)] [] 203
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box82 : List (Fin 29) := [1,7,10,11,15,21,23]
private noncomputable def pos24 := box82 :: pos22
private noncomputable def neg24 := box82 :: neg13
private noncomputable def mask24 := fullMask 1 box82 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box82 ||| a) eq22
private noncomputable def box83 : List (Fin 29) := [3,6,13,14,17,25,27]
private noncomputable def box84 : List (Fin 29) := [4,6,12,16,19,20,28]
private noncomputable def box85 : List (Fin 29) := [3,6,11,13,18,23,28]
private noncomputable def box86 : List (Fin 29) := [3,6,9,13,18,25,28]
private noncomputable def box87 : List (Fin 29) := [3,5,11,13,18,25,28]
private noncomputable def box88 : List (Fin 29) := [3,4,11,16,19,24,28]
private noncomputable def box89 : List (Fin 29) := [3,4,14,15,18,25,28]
private noncomputable def box90 : List (Fin 29) := [2,6,12,16,18,25,27]
private noncomputable def box91 : List (Fin 29) := [2,6,13,16,17,24,28]
private noncomputable def box92 : List (Fin 29) := [3,8,12,15,18,20,28]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(290,box22),(464,box82),(87,box83),(319,box44),(58,box84),(29,box85),(87,box86),(87,box87),(29,box88),(29,box89),(116,box90),(29,box91),(58,box92)] [] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box93 : List (Fin 29) := [3,7,10,12,15,18,24]
private noncomputable def pos26 := box93 :: pos24
private noncomputable def neg26 := box93 :: neg13
private noncomputable def mask26 := fullMask 1 box93 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box93 ||| a) eq24
private noncomputable def box94 : List (Fin 29) := [2,6,13,15,17,24,28]
private noncomputable def box95 : List (Fin 29) := [2,5,11,13,21,25,28]
private noncomputable def box96 : List (Fin 29) := [2,7,13,16,19,21,28]
private noncomputable def box97 : List (Fin 29) := [2,4,10,16,21,25,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(145,box22),(232,box93),(261,box44),(58,box94),(87,box95),(29,box96),(29,box97)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box98 : List (Fin 29) := [2,7,11,13,16,18,24]
private noncomputable def pos28 := box98 :: pos26
private noncomputable def neg28 := box98 :: neg13
private noncomputable def mask28 := fullMask 1 box98 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box98 ||| a) eq26
private noncomputable def box99 : List (Fin 29) := [2,4,10,15,20,25,28]
private noncomputable def box100 : List (Fin 29) := [3,6,10,12,19,24,28]
private noncomputable def box101 : List (Fin 29) := [4,6,12,14,15,27,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(261,box98),(145,box22),(261,box44),(29,box99),(116,box100),(29,box101)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box102 : List (Fin 29) := [0,2,9,14,18,24,27]
private noncomputable def pos30 := box102 :: pos28
private noncomputable def neg30 := box102 :: neg13
private noncomputable def mask30 := fullMask 1 box102 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box102 ||| a) eq28
private noncomputable def box103 : List (Fin 29) := [4,6,10,12,15,21,24]
private noncomputable def pos31 := box103 :: pos28
private noncomputable def neg31 := box103 :: neg30
private noncomputable def mask31 := fullMask 1 box103 ||| mask28
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box103 ||| a) eq28
private noncomputable def box104 : List (Fin 29) := [2,8,11,13,18,23,28]
private noncomputable def box105 : List (Fin 29) := [3,7,13,16,18,20,28]
private noncomputable def box106 : List (Fin 29) := [3,7,11,13,17,23,28]
private noncomputable def box107 : List (Fin 29) := [3,6,8,15,19,23,28]
private noncomputable def box108 : List (Fin 29) := [3,7,13,16,20,23,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(29,box104),(174,box102),(203,box103),(116,box44),(116,box22),(58,box105),(87,box106),(29,box107),(29,box108)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask28 pos28 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos28 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq28 checked32
private noncomputable def box109 : List (Fin 29) := [1,4,8,12,17,23,25]
private noncomputable def pos33 := box109 :: pos31
private noncomputable def neg33 := box109 :: neg30
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask16 [1,4,7,15,17,20,24] [1,3,7,12,16,21,27] [1,2,6,10,15,21,28] [1,7,10,11,15,21,23] [3,7,10,12,15,18,24] [2,7,11,13,16,18,24] [4,6,10,12,15,21,24] [1,4,8,12,17,23,25]
private theorem cached33 : fullMask 1 box109 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box109 ||| a) eq31).trans cached33
private noncomputable def box110 : List (Fin 29) := [3,7,9,16,19,21,28]
private noncomputable def box111 : List (Fin 29) := [4,6,11,14,18,21,28]
private noncomputable def box112 : List (Fin 29) := [6,7,11,15,16,21,28]
private noncomputable def box113 : List (Fin 29) := [5,10,13,16,20,21,24]
private noncomputable def box114 : List (Fin 29) := [3,7,11,16,19,20,28]
private noncomputable def box115 : List (Fin 29) := [3,7,12,14,20,21,27]
private noncomputable def box116 : List (Fin 29) := [2,7,13,16,20,21,27]
private noncomputable def box117 : List (Fin 29) := [6,7,11,13,20,21,27]
private noncomputable def box118 : List (Fin 29) := [6,7,11,13,16,22,28]
private noncomputable def box119 : List (Fin 29) := [5,10,11,13,16,21,28]
private noncomputable def box120 : List (Fin 29) := [3,7,11,13,16,24,28]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(261,box102),(348,box44),(464,box109),(29,box110),(87,box111),(29,box112),(58,box113),(116,box114),(87,box115),(29,box116),(29,box117),(58,box118),(58,box119),(29,box120)] [] 406
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box121 : List (Fin 29) := [3,6,8,11,13,17,28]
private noncomputable def pos35 := box121 :: pos33
private noncomputable def neg35 := box121 :: neg30
private noncomputable def mask35 := fullMask 1 box121 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box121 ||| a) eq33
private noncomputable def box122 : List (Fin 29) := [5,12,14,16,21,22,23]
private noncomputable def box123 : List (Fin 29) := [6,7,12,17,19,21,25]
private noncomputable def box124 : List (Fin 29) := [4,7,15,17,20,21,25]
private noncomputable def box125 : List (Fin 29) := [3,7,11,16,22,23,25]
private noncomputable def box126 : List (Fin 29) := [4,7,12,15,21,22,25]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(203,box102),(203,box121),(174,box44),(29,box22),(29,box122),(29,box123),(58,box124),(29,box125),(87,box126)] [] 203
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box127 : List (Fin 29) := [6,8,11,12,13,17,23]
private noncomputable def pos37 := box127 :: pos35
private noncomputable def neg37 := box127 :: neg30
private noncomputable def mask37 := fullMask 1 box127 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box127 ||| a) eq35
private noncomputable def box128 : List (Fin 29) := [2,6,13,16,20,22,26]
private noncomputable def box129 : List (Fin 29) := [3,4,7,16,21,25,28]
private noncomputable def box130 : List (Fin 29) := [4,7,13,16,20,21,25]
private noncomputable def box131 : List (Fin 29) := [3,5,13,14,20,21,28]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(29,box128),(203,box127),(232,box102),(145,box129),(174,box44),(29,box130),(29,box131)] [] 203
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box132 : List (Fin 29) := [5,7,11,13,16,20,23]
private noncomputable def pos39 := box132 :: pos37
private noncomputable def neg39 := box132 :: neg30
private noncomputable def mask39 := fullMask 1 box132 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box132 ||| a) eq37
private noncomputable def box133 : List (Fin 29) := [3,5,8,12,20,25,28]
private noncomputable def box134 : List (Fin 29) := [4,6,9,12,17,25,28]
private noncomputable def box135 : List (Fin 29) := [4,8,11,12,19,21,28]
private noncomputable def box136 : List (Fin 29) := [3,6,12,15,19,22,26]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(290,box102),(29,box133),(116,box22),(232,box132),(58,box134),(29,box135),(29,box136),(58,box44)] [] 203
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box137 : List (Fin 29) := [3,7,11,13,16,21,25]
private noncomputable def pos41 := box137 :: pos39
private noncomputable def neg41 := box137 :: neg30
private noncomputable def mask41 := fullMask 1 box137 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box137 ||| a) eq39
private noncomputable def box138 : List (Fin 29) := [5,7,8,12,18,23,28]
private noncomputable def box139 : List (Fin 29) := [5,6,12,15,17,20,28]
private noncomputable def box140 : List (Fin 29) := [4,6,10,12,17,23,28]
private noncomputable def box141 : List (Fin 29) := [5,8,12,15,20,22,24]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(174,box102),(29,box138),(203,box137),(116,box22),(145,box44),(58,box139),(87,box140),(29,box141)] [] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box142 : List (Fin 29) := [2,6,7,11,12,23,28]
private noncomputable def pos43 := box142 :: pos41
private noncomputable def neg43 := box142 :: neg30
private noncomputable def mask43 := fullMask 1 box142 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box142 ||| a) eq41
private noncomputable def box143 : List (Fin 29) := [3,7,14,16,20,21,25]
private noncomputable def box144 : List (Fin 29) := [4,10,13,16,18,20,25]
private noncomputable def box145 : List (Fin 29) := [4,8,13,17,19,20,25]
private noncomputable def box146 : List (Fin 29) := [4,8,14,16,19,21,24]
private noncomputable def box147 : List (Fin 29) := [5,9,13,16,17,21,25]
private noncomputable def box148 : List (Fin 29) := [1,10,12,15,19,21,27]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(174,box102),(203,box142),(116,box44),(87,box22),(58,box143),(29,box144),(29,box145),(29,box146),(87,box147),(29,box148)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box149 : List (Fin 29) := [3,6,10,13,17,20,25]
private noncomputable def pos45 := box149 :: pos43
private noncomputable def neg45 := box149 :: neg30
private noncomputable def mask45 := fullMask 1 box149 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box149 ||| a) eq43
private noncomputable def box150 : List (Fin 29) := [1,6,8,16,19,23,28]
private noncomputable def box151 : List (Fin 29) := [4,6,7,12,21,23,28]
private noncomputable def box152 : List (Fin 29) := [3,5,8,12,20,23,28]
private noncomputable def box153 : List (Fin 29) := [3,7,10,12,16,24,28]
private noncomputable def box154 : List (Fin 29) := [4,8,12,13,16,21,28]
private noncomputable def box155 : List (Fin 29) := [7,8,11,16,20,22,23]
private noncomputable def box156 : List (Fin 29) := [2,8,12,15,16,23,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(174,box102),(203,box149),(174,box44),(29,box150),(58,box151),(29,box152),(29,box22),(29,box153),(58,box154),(29,box155),(29,box156)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box157 : List (Fin 29) := [1,4,10,12,16,20,28]
private noncomputable def pos47 := box157 :: pos45
private noncomputable def neg47 := box157 :: neg30
private noncomputable def mask47 := fullMask 1 box157 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box157 ||| a) eq45
private noncomputable def box158 : List (Fin 29) := [3,6,8,13,20,23,27]
private noncomputable def box159 : List (Fin 29) := [3,7,8,14,21,23,26]
private noncomputable def box160 : List (Fin 29) := [2,6,11,16,20,23,25]
private noncomputable def box161 : List (Fin 29) := [3,7,11,17,18,23,25]
private noncomputable def box162 : List (Fin 29) := [6,8,11,15,18,21,25]
private noncomputable def box163 : List (Fin 29) := [3,7,13,15,21,22,24]
private noncomputable def box164 : List (Fin 29) := [6,8,13,15,17,21,25]
private noncomputable def box165 : List (Fin 29) := [5,7,8,13,17,24,27]
private noncomputable def box166 : List (Fin 29) := [2,6,12,15,19,24,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(87,box102),(203,box157),(174,box44),(58,box158),(29,box159),(29,box160),(87,box161),(29,box162),(29,box163),(29,box164),(58,box165),(29,box166)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box167 : List (Fin 29) := [1,3,6,10,17,25,28]
private noncomputable def pos49 := box167 :: pos47
private noncomputable def neg49 := box167 :: neg30
private noncomputable def mask49 : Nat := unionDigits% 29 1 1 mask33 [3,6,8,11,13,17,28] [6,8,11,12,13,17,23] [5,7,11,13,16,20,23] [3,7,11,13,16,21,25] [2,6,7,11,12,23,28] [3,6,10,13,17,20,25] [1,4,10,12,16,20,28] [1,3,6,10,17,25,28]
private theorem cached49 : fullMask 1 box167 ||| mask47 = mask49 := by decide +kernel
private theorem eq49 : fullUnion 1 pos49 = mask49 := (congrArg (fun a => fullMask 1 box167 ||| a) eq47).trans cached49
private noncomputable def box168 : List (Fin 29) := [6,10,11,16,18,19,25]
private noncomputable def box169 : List (Fin 29) := [6,10,11,14,18,20,25]
private noncomputable def box170 : List (Fin 29) := [1,6,12,15,20,22,26]
private noncomputable def box171 : List (Fin 29) := [7,8,11,13,16,21,27]
private noncomputable def box172 : List (Fin 29) := [3,8,12,16,19,21,24]
private noncomputable def box173 : List (Fin 29) := [2,8,13,16,20,21,24]
private noncomputable def box174 : List (Fin 29) := [4,7,12,15,18,23,24]
private noncomputable def box175 : List (Fin 29) := [7,11,12,14,18,21,23]
private noncomputable def box176 : List (Fin 29) := [4,11,12,15,18,22,23]
private noncomputable def box177 : List (Fin 29) := [7,9,13,15,18,20,23]
private noncomputable def box178 : List (Fin 29) := [5,8,12,15,16,19,27]
private noncomputable def box179 : List (Fin 29) := [2,7,11,16,19,20,27]
private noncomputable def box180 : List (Fin 29) := [2,5,11,15,20,21,27]
private noncomputable def box181 : List (Fin 29) := [2,4,11,15,20,21,28]
private noncomputable def box182 : List (Fin 29) := [2,8,11,13,20,21,27]
private noncomputable def box183 : List (Fin 29) := [4,6,12,16,18,20,26]
private noncomputable def box184 : List (Fin 29) := [4,7,11,13,16,23,27]
private noncomputable def box185 : List (Fin 29) := [4,8,11,14,16,21,27]
private noncomputable def box186 : List (Fin 29) := [2,7,12,15,16,23,27]
private noncomputable def box187 : List (Fin 29) := [4,8,11,15,17,21,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(203,box168),(29,box169),(1421,box102),(232,box170),(8526,box44),(9918,box167),(1218,box171),(232,box172),(3799,box173),(4698,box174),(319,box175),(2001,box176),(319,box177),(986,box178),(203,box179),(638,box180),(232,box181),(203,box22),(3335,box182),(1160,box183),(1479,box184),(348,box185),(522,box186),(29,box187)] [] 10150
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box188 : List (Fin 29) := [4,7,12,15,17,20,23]
private noncomputable def pos51 := box188 :: pos49
private noncomputable def neg51 := box188 :: neg30
private noncomputable def mask51 := fullMask 1 box188 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box188 ||| a) eq49
private noncomputable def box189 : List (Fin 29) := [1,6,10,11,19,25,28]
private noncomputable def box190 : List (Fin 29) := [3,8,11,13,16,25,26]
private noncomputable def box191 : List (Fin 29) := [3,7,10,13,16,22,28]
private noncomputable def box192 : List (Fin 29) := [3,6,11,16,19,21,25]
private noncomputable def box193 : List (Fin 29) := [1,8,11,13,19,21,28]
private noncomputable def box194 : List (Fin 29) := [1,6,8,12,20,24,28]
private noncomputable def box195 : List (Fin 29) := [1,5,8,13,21,23,28]
private noncomputable def box196 : List (Fin 29) := [2,6,11,13,18,22,27]
private noncomputable def box197 : List (Fin 29) := [5,8,10,12,16,21,28]
private noncomputable def box198 : List (Fin 29) := [2,8,11,13,17,21,28]
private noncomputable def box199 : List (Fin 29) := [5,8,11,13,16,21,27]
private noncomputable def box200 : List (Fin 29) := [2,6,8,11,21,24,27]
private noncomputable def box201 : List (Fin 29) := [1,6,9,13,21,25,26]
private noncomputable def box202 : List (Fin 29) := [3,5,10,12,16,25,28]
private noncomputable def box203 : List (Fin 29) := [2,6,10,13,18,25,26]
private noncomputable def box204 : List (Fin 29) := [4,6,8,12,16,25,28]
private noncomputable def box205 : List (Fin 29) := [3,5,8,11,18,25,28]
private noncomputable def box206 : List (Fin 29) := [3,6,8,11,18,24,28]
private noncomputable def box207 : List (Fin 29) := [5,8,11,13,18,22,25]
private noncomputable def box208 : List (Fin 29) := [4,8,11,13,16,23,26]
private noncomputable def box209 : List (Fin 29) := [3,6,10,13,16,24,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(232,box189),(435,box22),(1682,box102),(1102,box44),(1711,box188),(232,box190),(522,box191),(812,box192),(87,box193),(87,box194),(493,box195),(145,box196),(116,box197),(87,box198),(58,box199),(232,box200),(348,box201),(261,box202),(87,box203),(58,box204),(174,box205),(116,box206),(29,box207),(29,box208),(116,box209)] [] 2233
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box210 : List (Fin 29) := [1,7,14,17,18,21,25]
private noncomputable def box211 : List (Fin 29) := [1,7,13,15,18,22,25]
private noncomputable def box212 : List (Fin 29) := [2,8,11,13,16,23,26]
private noncomputable def box213 : List (Fin 29) := [3,4,5,12,20,25,28]
private noncomputable def box214 : List (Fin 29) := [8,9,10,12,17,19,26]
private noncomputable def box215 : List (Fin 29) := [4,6,11,12,18,19,28]
private noncomputable def box216 : List (Fin 29) := [5,8,10,12,17,18,28]
private noncomputable def box217 : List (Fin 29) := [5,10,11,12,17,18,27]
private noncomputable def box218 : List (Fin 29) := [0,5,12,16,20,24,25]
private noncomputable def box219 : List (Fin 29) := [3,5,10,16,19,22,24]
private noncomputable def box220 : List (Fin 29) := [3,10,11,12,20,21,25]
private noncomputable def box221 : List (Fin 29) := [3,7,10,14,20,21,25]
private noncomputable def box222 : List (Fin 29) := [3,8,9,12,20,22,25]
private noncomputable def box223 : List (Fin 29) := [4,7,9,12,17,20,28]
private noncomputable def box224 : List (Fin 29) := [4,6,10,12,17,23,26]
private noncomputable def box225 : List (Fin 29) := [1,4,10,16,20,23,25]
private noncomputable def box226 : List (Fin 29) := [1,6,7,15,20,23,26]
private noncomputable def box227 : List (Fin 29) := [1,6,8,16,19,21,27]
private noncomputable def box228 : List (Fin 29) := [1,6,12,13,17,23,27]
private noncomputable def box229 : List (Fin 29) := [3,6,12,13,15,21,28]
private noncomputable def box230 : List (Fin 29) := [3,5,8,13,19,21,27]
private noncomputable def box231 : List (Fin 29) := [5,6,9,11,15,22,28]
private noncomputable def box232 : List (Fin 29) := [3,5,10,11,15,24,28]
private noncomputable def box233 : List (Fin 29) := [5,6,7,11,15,25,28]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(143318,box210),(51127,box211),(152685,box212),(21199,box213),(9802,box214),(64206,box215),(21895,box216),(19575,box217),(8613,box218),(298787,box102),(124439,box219),(35815,box220),(12818,box221),(10527,box222),(14500,box223),(74240,box224),(133255,box225),(70673,box226),(147523,box22),(35931,box227),(24070,box228),(150481,box229),(76560,box230),(121307,box231),(23084,box232),(38251,box233)] [] 454923
private theorem checked53 : leaf53.checkCount tally 6 376740 mask51 pos51 neg30 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq51 checked53
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg30 := SignCertificate.splitExcludes box188 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg30 := SignCertificate.splitExcludes box167 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg30 := SignCertificate.splitExcludes box157 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg30 := SignCertificate.splitExcludes box149 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg30 := SignCertificate.splitExcludes box142 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg30 := SignCertificate.splitExcludes box137 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg30 := SignCertificate.splitExcludes box132 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg30 := SignCertificate.splitExcludes box127 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg30 := SignCertificate.splitExcludes box121 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg30 := SignCertificate.splitExcludes box109 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.splitExcludes box103 (by decide) ok33 ok32
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg13 := SignCertificate.splitExcludes box102 (by decide) region1 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg13 := SignCertificate.splitExcludes box98 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg13 := SignCertificate.splitExcludes box93 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg13 := SignCertificate.splitExcludes box82 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg13 := SignCertificate.splitExcludes box73 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg13 := SignCertificate.splitExcludes box67 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg13 := SignCertificate.splitExcludes box58 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg13 := SignCertificate.splitExcludes box54 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.splitExcludes box45 (by decide) ok16 ok15
private noncomputable def box234 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def pos55 := box234 :: pos13
private noncomputable def neg55 := box234 :: neg6
private noncomputable def mask55 : Nat := unionDigits% 29 1 1 seedMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23]
private theorem cached55 : fullMask 1 box234 ||| mask13 = mask55 := by decide +kernel
private theorem eq55 : fullUnion 1 pos55 = mask55 := (congrArg (fun a => fullMask 1 box234 ||| a) eq13).trans cached55
private noncomputable def box235 : List (Fin 29) := [3,7,12,14,15,26,28]
private noncomputable def box236 : List (Fin 29) := [4,9,11,12,15,26,28]
private noncomputable def box237 : List (Fin 29) := [3,5,11,12,22,24,28]
private noncomputable def box238 : List (Fin 29) := [2,5,11,15,22,26,27]
private noncomputable def box239 : List (Fin 29) := [3,5,11,14,21,24,27]
private noncomputable def box240 : List (Fin 29) := [3,5,10,14,17,26,28]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(203,box22),(377,box234),(58,box235),(29,box236),(87,box237),(29,box238),(29,box239),(29,box240)] [] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask13 pos13 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos13 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq13 checked56
private noncomputable def box241 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def pos57 := box241 :: pos55
private noncomputable def neg57 := box241 :: neg6
private noncomputable def mask57 := fullMask 1 box241 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box241 ||| a) eq55
private noncomputable def box242 : List (Fin 29) := [3,6,10,13,14,19,23]
private noncomputable def pos58 := box242 :: pos55
private noncomputable def neg58 := box242 :: neg57
private noncomputable def mask58 := fullMask 1 box242 ||| mask55
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box242 ||| a) eq55
private noncomputable def box243 : List (Fin 29) := [2,8,10,12,21,24,28]
private noncomputable def box244 : List (Fin 29) := [2,9,12,15,16,24,28]
private noncomputable def box245 : List (Fin 29) := [2,8,12,16,18,21,28]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(203,box22),(232,box242),(116,box243),(58,box244),(203,box241),(29,box245)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask55 pos55 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos55 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq55 checked59
private noncomputable def box246 : List (Fin 29) := [2,3,10,11,13,16,28]
private noncomputable def pos60 := box246 :: pos58
private noncomputable def neg60 := box246 :: neg57
private noncomputable def mask60 := fullMask 1 box246 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box246 ||| a) eq58
private noncomputable def box247 : List (Fin 29) := [5,7,12,14,19,24,25]
private noncomputable def box248 : List (Fin 29) := [5,10,12,15,19,23,24]
private noncomputable def box249 : List (Fin 29) := [6,9,13,15,19,22,24]
private noncomputable def box250 : List (Fin 29) := [6,9,13,17,19,21,24]
private noncomputable def box251 : List (Fin 29) := [7,9,12,14,21,23,24]
private noncomputable def box252 : List (Fin 29) := [6,9,12,14,20,21,25]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(290,box22),(203,box246),(58,box247),(58,box248),(116,box241),(29,box249),(29,box250),(29,box251),(29,box252)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box253 : List (Fin 29) := [1,4,9,12,17,21,24]
private noncomputable def pos62 := box253 :: pos60
private noncomputable def neg62 := box253 :: neg57
private noncomputable def mask62 := fullMask 1 box253 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box253 ||| a) eq60
private noncomputable def box254 : List (Fin 29) := [8,11,13,14,16,19,28]
private noncomputable def box255 : List (Fin 29) := [3,8,11,15,16,22,28]
private noncomputable def box256 : List (Fin 29) := [3,7,12,16,18,20,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(29,box22),(29,box254),(493,box253),(87,box255),(29,box256),(174,box241)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box257 : List (Fin 29) := [1,9,11,12,14,19,24]
private noncomputable def pos64 := box257 :: pos62
private noncomputable def neg64 := box257 :: neg57
private noncomputable def mask64 := fullMask 1 box257 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box257 ||| a) eq62
private noncomputable def box258 : List (Fin 29) := [3,6,14,15,16,23,28]
private noncomputable def box259 : List (Fin 29) := [3,6,9,13,20,23,28]
private noncomputable def box260 : List (Fin 29) := [5,7,10,15,18,21,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(203,box22),(58,box258),(232,box257),(174,box241),(145,box259),(29,box260)] [] 203
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg57 := SignCertificate.splitExcludes box257 (by decide) region5 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg57 := SignCertificate.splitExcludes box253 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg57 := SignCertificate.splitExcludes box246 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.splitExcludes box242 (by decide) ok60 ok59
private noncomputable def box261 : List (Fin 29) := [1,3,6,10,14,19,28]
private noncomputable def pos67 := box261 :: pos57
private noncomputable def neg67 := box261 :: neg6
private noncomputable def mask67 := fullMask 1 box261 ||| mask57
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box261 ||| a) eq57
private noncomputable def box262 : List (Fin 29) := [5,7,11,13,16,24,27]
private noncomputable def box263 : List (Fin 29) := [7,9,13,15,16,22,25]
private noncomputable def box264 : List (Fin 29) := [2,8,11,15,18,24,27]
private noncomputable def box265 : List (Fin 29) := [5,9,13,14,18,21,25]
private noncomputable def box266 : List (Fin 29) := [5,7,11,13,21,24,25]
private noncomputable def box267 : List (Fin 29) := [2,7,12,16,18,23,27]
private noncomputable def box268 : List (Fin 29) := [2,7,12,13,20,25,27]
private noncomputable def box269 : List (Fin 29) := [2,10,12,16,21,24,25]
private noncomputable def box270 : List (Fin 29) := [5,9,12,15,18,23,24]
private noncomputable def box271 : List (Fin 29) := [5,8,11,13,16,22,27]
private noncomputable def box272 : List (Fin 29) := [2,7,11,15,20,23,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(203,box22),(203,box261),(29,box262),(29,box263),(29,box264),(58,box265),(29,box266),(58,box267),(29,box268),(58,box269),(58,box270),(29,box271),(29,box272)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask57 pos57 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos57 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq57 checked68
private noncomputable def box273 : List (Fin 29) := [0,7,10,16,18,19,27]
private noncomputable def pos69 := box273 :: pos67
private noncomputable def neg69 := box273 :: neg6
private noncomputable def mask69 := fullMask 1 box273 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box273 ||| a) eq67
private noncomputable def box274 : List (Fin 29) := [3,5,6,11,13,14,28]
private noncomputable def pos70 := box274 :: pos67
private noncomputable def neg70 := box274 :: neg69
private noncomputable def mask70 := fullMask 1 box274 ||| mask67
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box274 ||| a) eq67
private noncomputable def box275 : List (Fin 29) := [2,10,13,15,21,24,25]
private noncomputable def box276 : List (Fin 29) := [2,10,12,16,22,23,25]
private noncomputable def box277 : List (Fin 29) := [2,7,15,18,20,24,25]
private noncomputable def box278 : List (Fin 29) := [2,8,15,16,20,24,25]
private noncomputable def box279 : List (Fin 29) := [2,8,12,19,20,24,25]
private noncomputable def box280 : List (Fin 29) := [2,9,12,17,20,24,25]
private noncomputable def box281 : List (Fin 29) := [5,9,12,15,19,22,24]
private noncomputable def box282 : List (Fin 29) := [5,9,12,14,20,22,24]
private noncomputable def box283 : List (Fin 29) := [1,9,12,15,22,24,27]
private noncomputable def box284 : List (Fin 29) := [2,12,14,15,21,23,25]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(145,box275),(203,box276),(1189,box22),(1015,box274),(667,box273),(29,box277),(145,box278),(232,box279),(145,box280),(116,box281),(29,box282),(174,box283),(116,box284)] [] 1015
private theorem checked71 : leaf71.checkCount tally 6 376740 mask67 pos67 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos67 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq67 checked71
private noncomputable def box285 : List (Fin 29) := [2,5,9,12,15,23,24]
private noncomputable def pos72 := box285 :: pos70
private noncomputable def neg72 := box285 :: neg69
private noncomputable def mask72 := fullMask 1 box285 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box285 ||| a) eq70
private noncomputable def box286 : List (Fin 29) := [1,7,11,14,20,25,28]
private noncomputable def box287 : List (Fin 29) := [1,6,12,14,20,26,28]
private noncomputable def box288 : List (Fin 29) := [4,6,12,14,19,21,27]
private noncomputable def box289 : List (Fin 29) := [3,7,11,14,17,21,28]
private noncomputable def box290 : List (Fin 29) := [3,6,10,13,20,22,28]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(174,box22),(145,box273),(290,box285),(29,box286),(58,box287),(29,box288),(87,box289),(29,box290)] [] 203
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box291 : List (Fin 29) := [1,3,6,12,13,24,28]
private noncomputable def pos74 := box291 :: pos72
private noncomputable def neg74 := box291 :: neg69
private noncomputable def mask74 := fullMask 1 box291 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box291 ||| a) eq72
private noncomputable def box292 : List (Fin 29) := [5,9,11,14,18,21,25]
private noncomputable def box293 : List (Fin 29) := [5,9,12,15,16,23,25]
private noncomputable def box294 : List (Fin 29) := [2,7,11,15,19,23,27]
private noncomputable def box295 : List (Fin 29) := [2,7,10,15,20,23,27]
private noncomputable def box296 : List (Fin 29) := [4,9,11,15,19,21,25]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(203,box22),(203,box291),(116,box273),(116,box292),(87,box293),(58,box294),(58,box295),(29,box296)] [(29,box241)] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box297 : List (Fin 29) := [2,7,10,13,14,15,25]
private noncomputable def pos76 := box297 :: pos74
private noncomputable def neg76 := box297 :: neg69
private noncomputable def mask76 := fullMask 1 box297 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box297 ||| a) eq74
private noncomputable def box298 : List (Fin 29) := [4,5,10,12,20,24,28]
private noncomputable def box299 : List (Fin 29) := [3,6,11,12,19,23,28]
private noncomputable def box300 : List (Fin 29) := [1,6,13,18,19,23,28]
private noncomputable def box301 : List (Fin 29) := [5,6,13,16,18,19,28]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(29,box298),(290,box299),(812,box22),(522,box297),(58,box300),(29,box301)] [(58,box241)] 406
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg69 := SignCertificate.splitExcludes box297 (by decide) region6 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg69 := SignCertificate.splitExcludes box291 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg69 := SignCertificate.splitExcludes box285 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.splitExcludes box274 (by decide) ok72 ok71
private noncomputable def box302 : List (Fin 29) := [3,7,10,12,13,16,24]
private noncomputable def pos79 := box302 :: pos69
private noncomputable def neg79 := box302 :: neg6
private noncomputable def mask79 := fullMask 1 box302 ||| mask69
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box302 ||| a) eq69
private noncomputable def box303 : List (Fin 29) := [2,5,10,14,19,25,28]
private noncomputable def box304 : List (Fin 29) := [1,6,14,15,19,25,28]
private noncomputable def box305 : List (Fin 29) := [2,6,12,14,19,25,27]
private noncomputable def box306 : List (Fin 29) := [2,6,11,15,18,23,28]
private noncomputable def box307 : List (Fin 29) := [2,8,11,15,19,21,28]
private noncomputable def box308 : List (Fin 29) := [1,6,11,15,20,25,28]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(348,box22),(232,box302),(29,box303),(29,box304),(58,box305),(87,box306),(29,box307),(29,box308)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask69 pos69 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos69 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq69 checked80
private noncomputable def box309 : List (Fin 29) := [0,5,11,14,19,25,26]
private noncomputable def pos81 := box309 :: pos79
private noncomputable def neg81 := box309 :: neg6
private noncomputable def mask81 := fullMask 1 box309 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box309 ||| a) eq79
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg6 := SignCertificate.splitExcludes box309 (by decide) region8 region7
private theorem ok79 : SignCertificate.Excludes 28 6 pos69 neg6 := SignCertificate.splitExcludes box302 (by decide) ok81 ok80
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg6 := SignCertificate.splitExcludes box273 (by decide) ok79 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos57 neg6 := SignCertificate.splitExcludes box261 (by decide) ok69 ok68
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg6 := SignCertificate.splitExcludes box241 (by decide) ok67 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos13 neg6 := SignCertificate.splitExcludes box234 (by decide) ok57 ok56
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg6 := SignCertificate.splitExcludes box44 (by decide) ok55 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg6 := SignCertificate.splitExcludes box39 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg6 := SignCertificate.splitExcludes box29 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.splitExcludes box23 (by decide) ok9 ok8
private noncomputable def box310 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def pos84 := box310 :: pos6
private noncomputable def neg84 := box310 :: seedNeg
private noncomputable def mask84 := fullMask 1 box310 ||| mask6
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box310 ||| a) eq6
private noncomputable def box311 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def pos85 := box311 :: pos6
private noncomputable def neg85 := box311 :: neg84
private noncomputable def mask85 := fullMask 1 box311 ||| mask6
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box311 ||| a) eq6
private noncomputable def box312 : List (Fin 29) := [2,4,9,19,23,27,28]
private noncomputable def box313 : List (Fin 29) := [2,4,10,16,23,26,28]
private noncomputable def box314 : List (Fin 29) := [2,9,10,13,19,23,28]
private noncomputable def box315 : List (Fin 29) := [2,4,12,14,23,27,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(406,box310),(232,box311),(116,box312),(29,box313),(29,box314),(29,box315)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask6 pos6 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos6 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq6 checked86
private noncomputable def box316 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def pos87 := box316 :: pos85
private noncomputable def neg87 := box316 :: neg84
private noncomputable def mask87 := fullMask 1 box316 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box316 ||| a) eq85
private noncomputable def box317 : List (Fin 29) := [6,9,14,17,18,23,24]
private noncomputable def box318 : List (Fin 29) := [3,8,12,14,19,20,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(406,box310),(348,box316),(29,box317),(58,box318)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box319 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def pos89 := box319 :: pos87
private noncomputable def neg89 := box319 :: neg84
private noncomputable def mask89 := fullMask 1 box319 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box319 ||| a) eq87
private noncomputable def box320 : List (Fin 29) := [1,9,13,14,22,23,28]
private noncomputable def box321 : List (Fin 29) := [1,10,11,14,20,24,28]
private noncomputable def box322 : List (Fin 29) := [8,9,13,14,21,22,24]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(406,box319),(319,box310),(58,box320),(29,box321),(29,box322)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box323 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def pos91 := box323 :: pos89
private noncomputable def neg91 := box323 :: neg84
private noncomputable def mask91 : Nat := unionDigits% 29 1 1 seedMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23]
private theorem cached91 : fullMask 1 box323 ||| mask89 = mask91 := by decide +kernel
private theorem eq91 : fullUnion 1 pos91 = mask91 := (congrArg (fun a => fullMask 1 box323 ||| a) eq89).trans cached91
private noncomputable def box324 : List (Fin 29) := [3,6,8,13,20,26,28]
private noncomputable def box325 : List (Fin 29) := [4,6,9,14,19,24,27]
private noncomputable def box326 : List (Fin 29) := [5,7,8,13,17,26,28]
private noncomputable def box327 : List (Fin 29) := [3,6,8,14,19,25,28]
private noncomputable def box328 : List (Fin 29) := [2,6,8,18,19,27,28]
private noncomputable def box329 : List (Fin 29) := [2,5,9,17,21,24,28]
private noncomputable def box330 : List (Fin 29) := [2,5,8,16,23,26,28]
private noncomputable def box331 : List (Fin 29) := [2,5,9,13,24,27,28]
private noncomputable def box332 : List (Fin 29) := [2,6,9,16,22,26,27]
private noncomputable def box333 : List (Fin 29) := [3,6,9,14,21,24,27]
private noncomputable def box334 : List (Fin 29) := [3,7,9,14,18,26,27]
private noncomputable def box335 : List (Fin 29) := [3,5,8,16,19,27,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(1218,box310),(29,box324),(1740,box323),(116,box325),(58,box326),(551,box327),(58,box328),(203,box329),(29,box330),(145,box331),(261,box332),(203,box333),(290,box334),(145,box335)] [] 1218
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box336 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def pos93 := box336 :: pos91
private noncomputable def neg93 := box336 :: neg84
private noncomputable def mask93 := fullMask 1 box336 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box336 ||| a) eq91
private noncomputable def box337 : List (Fin 29) := [3,4,11,14,20,27,28]
private noncomputable def box338 : List (Fin 29) := [3,4,10,18,19,26,28]
private noncomputable def box339 : List (Fin 29) := [4,10,14,15,18,20,26]
private noncomputable def box340 : List (Fin 29) := [3,11,15,18,19,20,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(203,box310),(406,box336),(145,box337),(29,box338),(29,box339),(29,box340)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg84 := SignCertificate.splitExcludes box336 (by decide) region15 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg84 := SignCertificate.splitExcludes box323 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg84 := SignCertificate.splitExcludes box319 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg84 := SignCertificate.splitExcludes box316 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos6 neg84 := SignCertificate.splitExcludes box311 (by decide) ok87 ok86
private theorem ok84 : SignCertificate.Excludes 28 6 pos6 seedNeg := SignCertificate.splitExcludes box310 (by decide) region54 ok85
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 seedNeg := SignCertificate.splitExcludes box22 (by decide) ok84 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box7 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box5 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box0 (by decide) ok2 ok1

theorem region55 : SignCertificate.Excludes 28 6 [] [] := ok0

end MMSConjecture.N29K7
